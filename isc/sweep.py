"""Binary classification thresholds. A declined optimization returns None.

Requires NumPy only. See isc/Sweep.lean for the integer count model.
"""
from typing import NamedTuple


class Rows(NamedTuple):
    tn: object
    fp: object
    fn: object
    tp: object
    thresholds: object


def threshold_rows(y, scores):
    """One row per observed score, ascending. Predict positive at score >= t.

    The input arrays must be ordinary, aligned by position, with binary integer
    or boolean labels and finite float32/64 scores. Preserve the caller's
    behavior on ambiguous signed zeros by declining negative zero.
    """
    import numpy as np
    if (type(y) is not np.ndarray or type(scores) is not np.ndarray or
            y.ndim != 1 or y.shape != scores.shape or not 0 < y.size <= 2**53 or
            y.dtype.kind not in 'biu' or scores.dtype not in (np.float32, np.float64)
            or not y.dtype.isnative):
        return None
    if y.min() < 0 or y.max() > 1 or not np.isfinite(scores).all():
        return None
    if (np.signbit(scores) & (scores == 0)).any():
        return None

    order = scores.argsort()
    sorted_scores = scores[order]
    first = np.empty(y.size, dtype=bool)
    first[0] = True
    first[1:] = sorted_scores[1:] != sorted_scores[:-1]
    starts = np.flatnonzero(first)
    # The count at index i excludes item i and the rest of its tie block.
    prefix = np.empty(y.size + 1, dtype=np.int64)
    prefix[0] = 0
    np.cumsum(y[order], dtype=np.int64, out=prefix[1:])
    fn = prefix[starts]
    tn = starts - fn
    positives = prefix[-1]
    return Rows(tn, y.size - positives - tn, fn, positives - fn, sorted_scores[starts])


def select_maximin(rows):
    """Maximize the worse rate, then balanced accuracy, then prefer lower t."""
    import numpy as np
    tn, fp, fn, tp, thresholds = rows
    recall = tp / np.maximum(1, tp + fn)
    specificity = tn / np.maximum(1, tn + fp)
    primary = np.minimum(recall, specificity)
    tied = np.flatnonzero(primary == primary.max())
    secondary = (recall[tied] + specificity[tied]) / 2
    return float(thresholds[tied[secondary.argmax()]])


def maximin_threshold(y, scores):
    """Return a Python float, or None to request the original implementation."""
    rows = threshold_rows(y, scores)
    return None if rows is None else select_maximin(rows)


def _buckets(scores, grid, predict):
    """Number of cutoffs <= each score. grid is nonempty and nondecreasing."""
    import numpy as np
    if predict and grid.size > 1:
        # Treat near-uniform spacing as a hint only. Clamp the proposal before
        # conversion. Check the *original* adjacent cutoffs, including ties.
        with np.errstate(all='ignore'):
            width = grid[-1] - grid[0]
            if np.isfinite(width) and width > 0:
                q = (scores-grid[0]) * ((grid.size-1)/width) + 1
                np.clip(q, 0, grid.size, out=q)
                if np.isfinite(q).all():
                    # float32 may round an integer clip limit upward.
                    i = q.astype(np.intp)
                    np.minimum(i, grid.size, out=i)
                    valid = (((i == 0) | (grid[i-1] <= scores)) &
                             ((i == grid.size) | (scores < grid[np.minimum(i,grid.size-1)])))
                    if valid.all():
                        return i, 0
                    # Nonuniform grid, cancellation and duplicate runs can all
                    # defeat the estimator. Only repair the failing positions.
                    bad = ~valid
                    i[bad] = np.searchsorted(grid, scores[bad], side='right')
                    return i, int(bad.sum())
    return np.searchsorted(grid, scores, side='right'), scores.size


def grid_rows(y, scores, thresholds, *, method='auto', report=None):
    """Counts for arbitrary binary cutoffs, inclusive on ties, in input order.

    Return None on an unsupported shape or dtype. A threshold and a score
    must have the same floating dtype to avoid mixed-scalar promotion rules.
    """
    import numpy as np
    if method not in ('auto', 'bucket', 'predict', 'sort', 'matrix'):
        raise ValueError('unknown grid method')
    if report is not None:
        report.clear()
    if (type(y) is not np.ndarray or type(scores) is not np.ndarray
            or type(thresholds) is not np.ndarray or scores.ndim != 1
            or thresholds.ndim != 1 or y.shape != scores.shape or not thresholds.size
            or not 0 < y.size <= 2**52 or y.dtype.kind not in 'biu'
            or not y.dtype.isnative or scores.dtype not in (np.float32,np.float64)
            or thresholds.dtype != scores.dtype or y.min() < 0 or y.max() > 1
            or not np.isfinite(scores).all() or not np.isfinite(thresholds).all()):
        return None
    m, n = thresholds.size, scores.size
    if method == 'auto':
        # Cheap default for the common case of linspace cutoffs. A measured
        # plan can also choose the matrix or override this heuristic.
        method = 'sort' if n < 512 or m >= n else 'bucket'
        if n >= 4096 and 16 <= m < n and thresholds[-1] > thresholds[0]:
            mid = m // 2
            with np.errstate(all='ignore'):
                span = float(thresholds[-1]) - float(thresholds[0])
                offset = float(thresholds[mid]) - float(thresholds[0])
                if np.isfinite(span) and abs(offset / span * (m-1) - mid) < 0.01:
                    method = 'predict'
    if report is not None:
        report.update(method=method)
    positive = y.astype(bool,copy=False)
    if method == 'sort':
        # Sort by label once. Strictly smaller scores predict the negative class.
        fn = np.searchsorted(np.sort(scores[positive]), thresholds)
        tn = np.searchsorted(np.sort(scores[~positive]), thresholds)
    elif method == 'matrix':
        if n*m > 2_000_000:
            return None
        negatives = scores[None,:] < thresholds[:,None]
        fn = np.count_nonzero(negatives & positive, axis=1)
        tn = np.count_nonzero(negatives, axis=1) - fn
    else:
        perm = None
        if (thresholds[1:] < thresholds[:-1]).any():
            perm = thresholds.argsort()
        grid = thresholds if perm is None else thresholds[perm]
        slots, searches = _buckets(scores, grid, method == 'predict')
        if report is not None:
            report['binary_searches'] = searches
        packed = 2*slots + positive
        counts = np.bincount(packed,minlength=2*(m+1)).reshape(m+1,2)
        cumulative = np.cumsum(counts,axis=0,dtype=np.int64)
        neg, pos = cumulative[-1]
        prefix = cumulative[:-1]
        if perm is not None:
            restored = np.empty_like(prefix)
            restored[perm] = prefix
            prefix = restored
        tn,fn = prefix.T
        return Rows(tn,neg-tn,fn,pos-fn,thresholds)
    pos = np.count_nonzero(positive)
    return Rows(tn,n-pos-tn,fn,pos-fn,thresholds)


def grid_scores(rows, metric):
    """Unweighted binary metrics with both classes represented."""
    if rows is None:
        return None
    tn,fp,fn,tp,_ = rows
    if tn[0]+fp[0] == 0 or tp[0]+fn[0] == 0:
        return None
    if metric == 'balanced_accuracy':
        return (tn / (tn+fp) + tp / (tp+fn)) / 2
    if metric == 'accuracy':
        return (tn+tp) / (tn+fp+fn+tp)
    if metric == 'f1':
        return (2.0*tp) / ((tp+fn)+(tp+fp))
    return None

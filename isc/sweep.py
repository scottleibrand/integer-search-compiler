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

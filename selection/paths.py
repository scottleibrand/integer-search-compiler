"""Re-use the compiler's integer path guards for affine top-k and cutoffs."""
from parametric import partition
from . import integer


def rank_intervals(lines, k, start, stop, *, threshold=None, record=False):
    """(slope, intercept) per item. Stable input-order ties. Threshold inclusive."""
    lines = tuple(lines)
    integer(k, 1, len(lines))
    if any(type(a) is not int or type(b) is not int for a,b in lines):
        raise ValueError('integer lines required')
    if threshold is not None and type(threshold) is not int:
        raise ValueError('integer threshold required')

    def rank(path):
        scores = [a*path.x+b for a,b in lines]
        order = sorted(range(len(lines)), key=lambda i:-scores[i])
        count = k
        if threshold is not None:
            count = min(k, sum(v >= threshold for v in scores))
        # Only top neighbors and the boundary can affect the answer.
        for j in range(1,len(order)):
            if j >= count and count < k:
                break
            i0, i1 = order[min(j,count)-1], order[j]
            a,b = lines[i0]
            c,d = lines[i1]
            path.require(a-c,b-d,strict=i0 > i1)
        if threshold is not None:
            if count:
                a,b = lines[order[count-1]]
                path.require(a,b-threshold)
            if count < k:
                for i in order[count:]:
                    a,b = lines[i]
                    path.require(-a,threshold-b,strict=True)
        return order[:count]
    return partition(rank,start,stop,record=record)


def tune(days, k, start, stop, metric, *, threshold=None):
    """Each day supplies lines. metric(day_index, ordered_indices) must be constant
    inside ranking intervals and additive across days. Earliest maximizer wins."""
    if start >= stop:
        raise ValueError('empty search')
    delta = {start:0}
    evaluations = 0
    for i,lines in enumerate(days):
        previous = 0
        for segment in rank_intervals(lines,k,start,stop,threshold=threshold):
            score = metric(i,segment.output)
            delta[segment.lo] = delta.get(segment.lo,0)+score-previous
            previous = score
            evaluations += 1
    running = 0
    best = None
    for x in sorted(delta):
        running += delta[x]
        if best is None or running > best[1]:
            best = x,running
    return (*best,evaluations)

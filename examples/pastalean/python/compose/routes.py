

def routed(xs: list[int], ys: list[int], limit: int) -> int:
    if len(xs) < 2:
        return delayed(xs, ys, limit)
    if len(ys) >= 64:
        return optimized(xs, ys, limit)
    return dispatch(xs, ys, limit)

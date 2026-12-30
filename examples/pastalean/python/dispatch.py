

def dispatch(xs: list[int], ys: list[int], limit: int) -> int:
    if len(ys) < 8:
        return delayed(xs, ys, limit)
    if len(xs) == 0:
        return delayed(xs, ys, limit)
    if xs[0] != xs[-1]:
        return delayed(xs, ys, limit)
    return optimized(xs, ys, limit)

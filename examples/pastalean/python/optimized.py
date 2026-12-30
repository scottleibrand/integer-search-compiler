def optimized(xs: list[int], ys: list[int], limit: int) -> int:
    if len(xs) == 0:
        return 0
    first = xs[0]
    uniform = True
    for x in xs:
        if x != first:
            uniform = False
    if uniform:
        count = 0
        for y in ys:
            if limit - 7 >= y + first:
                count += 1
        return count * len(xs)
    return delayed(xs, ys, limit)

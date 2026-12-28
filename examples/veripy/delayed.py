#@ ensures result >= 0
def delayed(xs: list[int], ys: list[int], limit: int) -> int:
    count = 0
    for x in xs:
        #@ invariant count >= 0
        for y in ys:
            #@ invariant count >= 0
            if limit - 7 >= y + x:
                count += 1
    return count

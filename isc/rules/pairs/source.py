def nested(xs: list, ys: list, k: int):
    total = 0
    for x in xs:
        for y in ys:
            if x + y <= k:
                total += 1
    return total


def aggregate(xs: list, ys: list, k: int):
    return sum(1 for x in xs for y in ys if x + y <= k)

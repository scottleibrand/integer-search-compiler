"""Pure integer functions, with no compiler dependencies."""


def within(xs, ys, limit):
    return sum(x < y + limit for x in xs for y in ys)


def delayed(xs, ys, limit):
    count = 0
    for x in xs:
        for y in ys:
            if limit - 7 >= y + x:
                count += 1
    return count


def unsupported(xs, ys, limit):
    return sum(1 for x in xs for y in ys if x*y <= limit)

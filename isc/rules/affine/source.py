def loop(n: int, a: int, b: int):
    total = 0
    for i in range(n):
        total += a * i + b
    return total


def aggregate(n: int, a: int, b: int):
    return sum(a * i + b for i in range(n))

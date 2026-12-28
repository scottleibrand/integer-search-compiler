def first(n: int, a: int, b: int, k: int):
    for i in range(n):
        if a * i + b >= k:
            return i
    return n

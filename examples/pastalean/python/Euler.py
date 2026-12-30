def loop(n: int) -> int:
    sum_of_squares = 0
    sum_of_ints = 0
    for i in range(1, n + 1):
        sum_of_squares += i ** 2
        sum_of_ints += i
    return sum_of_ints ** 2 - sum_of_squares
def formula(n: int) -> int:
    sum_cubes = (n * (n + 1) // 2) ** 2
    sum_squares = n * (n + 1) * (2 * n + 1) // 6
    return sum_cubes - sum_squares

def repaired(n: int) -> int:
    if n < 0:
        return 0
    return formula(n)


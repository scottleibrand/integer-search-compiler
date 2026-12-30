

def numeric(n: int) -> int:
    if n >= 100:
        return formula(n)
    if n < 0:
        return repaired(n)
    return loop(n)

"""Reference input for the loop compiler. Ordinary Python on nonnegative indices."""

def scan(candidates, primes):
    for x, valid in candidates:
        mask = 0
        for p in primes:
            for j in range(16):
                if (2*x + 1 - 2**(j+1)) % (p**2) == 0:
                    mask |= 1 << j
        if (mask & valid).bit_count() >= 6:
            yield x, mask

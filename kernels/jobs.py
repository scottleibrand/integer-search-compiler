"""Executable Python job descriptions. i identifies an independent case."""

def codes(i, a):
    # Two bits per label, with a shared code on both attempts.
    common = [2147483647] * 16
    for j in range(a[0]):
        pos = 1 + 4*j
        if a[pos]:
            for k in range(16):
                common[k] = 2147483647
        x = (i >> a[pos+1]) & 3
        y = (i >> a[pos+2]) & 3
        cell = 4*x + y
        common[cell] = common[cell] & a[pos+3]
        if common[cell] == 0:
            return j + 1
    return 0

def triangle(i, a):
    # Mixed-radix product of valid rows on the specified diagonal.
    row = [0] * 5
    r = i
    for j in range(5):
        k = 4 - j
        radix = a[k]
        row[k] = a[5 + 32*k + r%radix]
        r = r // radix
    score = 0
    offset = 165
    for x in range(5):
        for y in range(x+1, 5):
            score = score + a[offset + 32*row[y] + row[x]]
            offset = offset + 1024
    return score

def shifts(i, a):
    # Low bits record legal transfers. High bits record window survivors.
    s = [0] * 8
    r = i
    for j in range(8):
        s[7-j] = r % 5
        r = r // 5
    paper = 1
    for j in range(3):
        offset = 1 + 27*j
        wait = a[offset + 2 + 5*s[a[offset]] + s[a[offset+1]]]
        if wait > 15:
            return 0
        if wait < 5:
            paper = 0
    cap = 1
    for j in range(8):
        if a[82 + 5*j + s[j]] == 0:
            cap = 0
    flag = paper + 2*cap
    if flag == 0:
        return 0
    for w in range(a[0]):
        offset = 122 + 41*w
        price = 0
        for j in range(8):
            price = price + a[offset + 1 + 5*j + s[j]]
        if price > a[offset]:
            return flag
    return flag + 4*flag

def charge(i, a, t, c, prior):
    # t indexes suffix length, c available charge. Only earlier stages are readable.
    if t == 0:
        return 0
    base = i * a[0] + 1
    if t > a[base]:
        return prior(t-1, c)
    pos = base + 1 + 5*(t-1)
    skip = prior(t-1, min(1260, c+a[pos]))
    cost = a[pos+1]
    if c < cost:
        return skip
    take = a[pos+2] + prior(a[pos+3], min(1260, c-cost+a[pos+4]))
    return max(skip, take)

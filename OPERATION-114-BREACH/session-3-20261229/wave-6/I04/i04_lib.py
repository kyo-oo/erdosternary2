# I04 lib -- exact oracles (python3 -I).  LSB-indexed ternary digits.
def digits(x):
    """little-endian list of ternary digits of x >= 0 (divmod chain)."""
    if x == 0:
        return [0]
    out = []
    while x:
        x, r = divmod(x, 3)
        out.append(r)
    return out

def digits_fast(x):
    """divide-and-conquer base-3 expansion (for numbers with > 2000 digits)."""
    if x < 3 ** 2000:
        return digits(x)
    n = x.bit_length()  # upper bound ~ n*log3(2)+1 digits
    # find number of digits
    lo, hi = 1, 1
    while 3 ** hi <= x:
        hi *= 2
    # binary search for exact digit count
    while lo < hi:
        mid = (lo + hi) // 2
        if 3 ** mid <= x:
            lo = mid + 1
        else:
            hi = mid
    n = lo
    half = n // 2
    p = 3 ** half
    hi_part, lo_part = divmod(x, p)
    dl = digits_fast(lo_part)
    dh = digits_fast(hi_part)
    return dl + [0] * (half - len(dl)) + dh

def quiet(x):
    if x == 0:
        return True
    while x:
        x, r = divmod(x, 3)
        if r == 2:
            return False
    return True

def d_p(x, p):
    return (x // 3 ** p) % 3

def first2(x):
    p = 0
    while x:
        x, r = divmod(x, 3)
        if r == 2:
            return p
        p += 1
    return None

def twos(x):
    out = []
    p = 0
    while x:
        x, r = divmod(x, 3)
        if r == 2:
            out.append(p)
        p += 1
    return out

def span(x):
    """number of ternary digits (corpus convention)."""
    s = 0
    while x:
        x //= 3
        s += 1
    return s

def top(x):
    return span(x) - 1

def s3(x):
    return ''.join(str(d) for d in reversed(digits(x)))

def inF(n, eps):
    return quiet((4 ** eps) * n ** 3)

def pow2(w):
    return 1 << w

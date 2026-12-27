# V6COMMON.py — Squad V6 shared engine (M2-carry language). Exact big-int only.
def d(p, x): return (x // 3**p) % 3

def digits_lsb(x, n=None):
    ds = []
    while x:
        ds.append(x % 3); x //= 3
    if n: ds += [0] * (n - len(ds))
    return ds

def quiet(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True

def first2(x):
    p = 0
    while x:
        r = x % 3
        if r == 2: return p
        x //= 3; p += 1
    return None  # fully quiet

def span(x):  # trit count: x occupies columns 0..span-1
    s = 0
    while x: s += 1; x //= 3
    return s

def face_decompose(v, eps):
    """4^v = n0 + 3^p*w, p=first2(4^v); face X=4^{3v+eps}=A+B3^{p+1}+C3^{2p+1}+D3^{3p}."""
    N = 4**v
    p = first2(N)
    n0 = N % 3**p
    w = (N - n0) // 3**p
    q4 = 4**eps
    A = q4 * n0**3
    B = q4 * n0**2 * w
    C = q4 * n0 * w**2
    D = q4 * w**3
    return p, n0, w, A, B, C, D

def ripple_digits(A, B, C, D, p, ncols):
    """All-order ripple law: block-digit sums + carry cascade -> digits of X (LSB-first)."""
    blocks = [(0, A), (p + 1, B), (2 * p + 1, C), (3 * p, D)]
    bd = [(off, digits_lsb(x)) for off, x in blocks]
    out = []
    c = 0
    for k in range(ncols):
        s = 0
        for off, dgs in bd:
            i = k - off
            if 0 <= i < len(dgs): s += dgs[i]
        t = s + c
        out.append(t % 3)
        c = t // 3
    return out, c

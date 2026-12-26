# KB-10 shared library: the self-referential window machine on powers of 4.
# Convention: d_i(X) = (X // 3^i) % 3, i = 0 is units.  quiet(X): all digits in {0,1}.
# Two independent digit extractors everywhere (acceptance law).

def digA(X, i):            # extractor 1: divmod chain precomputed powers
    return (X // (3 ** i)) % 3

def digB(X, i):            # extractor 2: repeated divmod
    for _ in range(i):
        X //= 3
    return X % 3

def tern(X):               # little-endian digit list
    ds = []
    while X:
        ds.append(X % 3)
        X //= 3
    return ds

def quietA(X):
    return all(t <= 1 for t in tern(X))

def quietB(X):             # second method: direct scan
    while X:
        if X % 3 == 2:
            return False
        X //= 3
    return True

def first2(X):
    i = 0
    while X:
        if X % 3 == 2:
            return i
        X //= 3
        i += 1
    return None            # fully quiet

def powdig(b, e, i):       # digit i of b^e  (i >= 0)
    m = 3 ** (i + 1)
    return (pow(b, e, m) // (3 ** i)) % 3

def first2_pow(b, e, cap=400):
    """first 2 position of b^e, scanning digits; None if quiet through cap."""
    for i in range(cap):
        if powdig(b, e, i) == 2:
            return i
    return None

def ground_g(v, p, mult=4):
    """g = d_{p+1}( mult * (4^v mod 3^p)^3 )  -- the seed ground for n = 4^v,
    first2(4^v) = p.  Depends only on v mod 3^(p-1)."""
    n0 = pow(4, v, 3 ** p)
    return digA(mult * n0 ** 3, p + 1)

def master_parts(v, t, mult=4):
    """P = d_{t+1}( mult*(4^v mod 3^t)^3 ),  D = d_t(4^v).
    Identity: digit t+1 of mult*4^{3v(+1... for mult=4)} = (P + D) mod 3."""
    n0 = pow(4, v, 3 ** t)
    P = digA(mult * n0 ** 3, t + 1)
    D = powdig(4, v, t)
    return P, D

def window_terms(n, p, mult=4):
    """4-term window machine: n = n0 + 3^p w.
    Returns (A, B, C, D) with  mult*n^3 = A + B*3^(p+1) + C*3^(2p+1) + D*3^(3p)."""
    n0 = n % (3 ** p)
    w = (n - n0) // (3 ** p)
    A = mult * n0 ** 3
    B = mult * n0 * n0 * w
    C = mult * n0 * w * w
    D = mult * w ** 3
    return A, B, C, D

def ripple(n, p, mult=4, col_hi=None):
    """Full ripple table of the corrected window machine (KC-04 model:
    b-digits DO enter the window; carries in N).
    Returns list of rows (col, a, b, c, d, cin, sum, dig, cout) for cols 0..col_hi."""
    A, B, C, D = window_terms(n, p, mult)
    if col_hi is None:
        col_hi = 3 * p + 60
    rows = []
    carry = 0
    for col in range(col_hi + 1):
        a = digA(A, col)
        b = digA(B, col - (p + 1)) if col >= p + 1 else 0
        c = digA(C, col - (2 * p + 1)) if col >= 2 * p + 1 else 0
        d = digA(D, col - 3 * p) if col >= 3 * p else 0
        s = a + b + c + d + carry
        dig = s % 3
        carry = s // 3
        rows.append((col, a, b, c, d, s - a - b - c - d, s, dig, carry))
    return rows

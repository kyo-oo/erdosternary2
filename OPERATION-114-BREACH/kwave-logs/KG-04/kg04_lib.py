# kg04_lib.py — KG-04 shared exact-ternary utilities (Seat KG-04, K-WAVE / Operation 114).
# Adversarial audit of the KC-04 absorption signature (A)-(G): necessity of (B), the
# refined (D), the ground experiment, and the power-of-4 failure-mode histogram.
# Big-int exact arithmetic only; no floats in any load-bearing claim.

P3 = [3 ** t for t in range(0, 200)]


def digs(x):
    """Ternary digits of x, little-endian. digs(0) = []."""
    d = []
    while x:
        d.append(x % 3)
        x //= 3
    return d


def tdig(x, q):
    """Digit q of x (little-endian), 0 if q >= span."""
    return (x // P3[q]) % 3 if q < len(P3) else (x // 3 ** q) % 3


def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def first2(x):
    """Least column with digit 2; None if x quiet."""
    q = 0
    while x:
        if x % 3 == 2:
            return q
        x //= 3
        q += 1
    return None


def span(x):
    return len(digs(x))


def v3(x):
    v = 0
    while x % 3 == 0:
        v += 1
        x //= 3
    return v


def tri(x):
    if x == 0:
        return "0"
    return "".join(str(t) for t in reversed(digs(x)))


def supp2(x):
    """All columns of x holding a 2."""
    out = []
    q = 0
    while x:
        if x % 3 == 2:
            out.append(q)
        x //= 3
        q += 1
    return out


# ---------------- window machine (brief §4 / KC-04 §3.2) ----------------
# n with first2(n)=p, mult in {1,4}:  mult*n^3 = A + B*3^(p+1) + C*3^(2p+1) + D*3^(3p)
#   A = mult*n0^3, B = mult*n0^2*w, C = mult*n0*w^2, D = mult*w^3, n = n0 + 3^p*w.

def split(n, p):
    """n = n0 + 3^p*w with 0 <= n0 < 3^p."""
    n0 = n % P3[p] if p < len(P3) else n % 3 ** p
    w = (n - n0) // P3[p] if p < len(P3) else (n - n0) // 3 ** p
    return n0, w


def terms(n, p, mult):
    n0, w = split(n, p)
    A = mult * n0 ** 3
    B = mult * n0 * n0 * w
    C = mult * n0 * w * w
    D = mult * w ** 3
    return n0, w, A, B, C, D


def seed(n, p, mult):
    """forced seed digit at column p+1 = (mult*n0^2*w) mod 3 (needs n0=1 mod 3, w=2 mod 3)."""
    n0, w = split(n, p)
    return (mult * n0 * n0 * w) % 3


def ground(n, p, mult):
    """a_{p+1} = digit p+1 of A = mult*n0^3 (the GROUND the seed lands on)."""
    n0, w = split(n, p)
    A = mult * n0 ** 3
    return tdig(A, p + 1), A, n0, w


def seed_identity(n, mult):
    """(B) machine test on any n with first2(n)=p, n=1 mod 3 (member or not):
    exact digit law at the seed column + zero-carry-in (digits 0..p of the cube
    equal digits 0..p of A).  Returns dict or None if n quiet / wrong unit class."""
    p = first2(n)
    if p is None or p == 0 or n % 3 != 1:
        return None
    n0, w, A, B, C, D = terms(n, p, mult)
    cube = mult * n ** 3
    low_ok = all(tdig(cube, i) == tdig(A, i) for i in range(0, p + 1))
    s = (mult * n0 * n0 * w) % 3
    aP1 = tdig(A, p + 1)
    dP1 = tdig(cube, p + 1)
    return dict(p=p, n0=n0, A=A, B=B, s=s, a_p1=aP1, d_p1=dP1,
                law_ok=(dP1 == (aP1 + s) % 3), low_ok=low_ok)


def ripple(n, mult, upto=None):
    """Full ripple of the four-term window machine, column -> row.
    Row: (a, b, c, d, cin, sum, dig, cout).  Verified against the real cube digits."""
    p = first2(n)
    assert p is not None and p >= 1 and n % 3 == 1
    n0, w, A, B, C, D = terms(n, p, mult)
    cube = mult * n ** 3
    top = upto if upto is not None else span(cube)
    rows = {}
    carry = 0
    for i in range(0, top + 2):
        a = tdig(A, i)
        b = tdig(B, i - (p + 1)) if i >= p + 1 else 0
        c = tdig(C, i - (2 * p + 1)) if i >= 2 * p + 1 else 0
        d = tdig(D, i - 3 * p) if i >= 3 * p else 0
        s = a + b + c + d + carry
        rows[i] = (a, b, c, d, carry, s, s % 3, s // 3)
        carry = s // 3
    ok = all(rows[i][6] == tdig(cube, i) for i in range(top + 2))
    return rows, ok, cube


# ---------------- power-of-4 digit machinery ----------------

def d_pow4(K, col):
    """d_col(4^K) by modular exponentiation (second method: direct big-int)."""
    return (pow(4, K, P3[col + 1]) // P3[col]) % 3 if col + 1 < len(P3) \
        else (pow(4, K, 3 ** (col + 1)) // 3 ** col) % 3


def d_pow4_direct(K, col):
    X = 4 ** K
    return (X // P3[col]) % 3


def first2_pow4(K, cap=None):
    """First 2-column of 4^K; None if quiet through span (cap = max columns to scan)."""
    X = 4 ** K
    q = 0
    while X:
        if X % 3 == 2:
            return q
        X //= 3
        q += 1
        if cap is not None and q > cap:
            return None
    return None

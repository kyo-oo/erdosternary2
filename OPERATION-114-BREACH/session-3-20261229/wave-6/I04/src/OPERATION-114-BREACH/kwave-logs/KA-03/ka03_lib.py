# ka03_lib.py — KA-03 shared ternary utilities (exact integer arithmetic only, no floats)
import numpy as np

P3 = [3**t for t in range(0, 420)]  # exact python ints (falsifier family needs ~3^340)

def digs(x):
    """Ternary digits of x, low -> high."""
    d = []
    while x:
        d.append(x % 3)
        x //= 3
    return d

def tdigit(x, q):
    return (x // P3[q]) % 3

def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def span(x):
    """Top digit position; span(0) = -1."""
    return len(digs(x)) - 1

def first2(x):
    q = 0
    while x:
        if x % 3 == 2:
            return q
        x //= 3
        q += 1
    return None

def tri(x):
    if x == 0:
        return "0"
    return "".join(str(t) for t in reversed(digs(x)))

def emod4r3_ref(r, m):
    """Bigint reference: (4 r^3) mod 3^m."""
    return (4 * r * r * r) % P3[m]

def emod4r3(R, m):
    """(4*R^3) mod 3^m for int64 array R with all entries in [0, 3^27), m <= 37.
    Pure int64 modular limb arithmetic; every intermediate is proven < 2^63.
    Bounds (worst case R < 3^27):
      m<=14: x<3^14, x*x<3^28, (4x)%M<3^14, product<3^28.
      m<=28 (base 3^14): x0,x1,u0,u1,v0,v1<3^14 -> products < 3^28;
             (2x0x1)%(3^(m-14)) * 3^14 < 3^m <= 3^28; sums < 3*3^28 < 2^46.
      m<=37 (base 3^19): x=R<3^27: x0<3^19, x1<3^8; u=4R<4*3^27<3^29.1:
             u0<3^19,u1<4*3^8; v0<3^19, v1<3^18.
             x0*x0 < 3^38; (2x0x1)%(3^(m-19))*3^19 < 3^m <= 3^37; sum < 3^38+3^37 < 2^63.
             u0*v0 < 3^38; u0*v1 < 3^37; u1*v0 < 4*3^8*3^19 = 4*3^27;
             (u0v1+u1v0)%(3^(m-19))*3^19 < 3^m <= 3^37; total < 3^38+3^37 < 2^63.
      (x1*x1*3^38 = 0 mod 3^m for m<=38; u1*v1*3^28 = 0 mod 3^m for m<=28.)
    """
    assert 1 <= m <= 37
    M = np.int64(P3[m])
    x = R % M
    if m <= 14:
        v = (x * x) % M
        u = (4 * x) % M
        return (u * v) % M
    if m <= 28:
        kk = np.int64(P3[14]); km = np.int64(P3[m - 14])
        x0 = x % kk; x1 = x // kk
        t2 = (2 * x0 * x1) % km
        v = (x0 * x0 + t2 * kk) % M
        u = (4 * x) % M
        u0 = u % kk; u1 = u // kk
        v0 = v % kk; v1 = v // kk
        s = (u0 * v1 + u1 * v0) % km
        return (u0 * v0 + s * kk) % M
    kk = np.int64(P3[19]); km = np.int64(P3[m - 19])
    x0 = x % kk; x1 = x // kk
    t2 = (2 * x0 * x1) % km
    v = (x0 * x0 + t2 * kk) % M
    u = (4 * x) % M
    u0 = u % kk; u1 = u // kk
    v0 = v % kk; v1 = v // kk
    s = (u0 * v1 + u1 * v0) % km
    return (u0 * v0 + s * kk) % M

def quiet_trit_scan(x):
    """quiet() but returns first bad position or -1 (bigint)."""
    q = 0
    while x:
        if x % 3 == 2:
            return q
        x //= 3
        q += 1
    return -1

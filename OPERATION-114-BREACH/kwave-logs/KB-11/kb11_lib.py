"""KB-11 shared library — K-WAVE OPERATION-114, seat KB-11.
Direct primitive-exclusion census at scale.

Frozen conventions (K-WAVE brief section 1):
  d_p(Y) = (Y // 3**p) % 3          (p = 0 units; little-endian ternary)
  quiet(X) := all ternary digits of X in {0,1}
  first2(X) := min{p : d_p(X) = 2}, None if X quiet.
"""
import math


def trits_le(x):
    """Little-endian ternary digit list of x >= 0."""
    out = []
    if x == 0:
        return [0]
    while x:
        x, r = divmod(x, 3)
        out.append(r)
    return out


def trits_str(x):
    """Big-endian ternary string."""
    return ''.join(str(t) for t in reversed(trits_le(x)))


def quiet(X):
    return all(t <= 1 for t in trits_le(X))


def first2_int(X):
    """First 2-trit of an explicit integer; None if X quiet (full expansion scanned)."""
    p = 0
    while X:
        X, r = divmod(X, 3)
        if r == 2:
            return p
        p += 1
    return None


def first2_pow4(m, T0=48):
    """first2(4^m); None iff 4^m is quiet (then the FULL expansion was checked).

    Method A: one modular power  X = 4^m mod 3^T gives the low T trits exactly;
    T is extended until a 2 is found or the whole number has been scanned."""
    if m == 0:
        return None                       # 4^0 = 1 is quiet
    T = T0
    full = None
    while True:
        M = 3 ** T
        X = pow(4, m, M)
        p = 0
        y = X
        while y:
            y, r = divmod(y, 3)
            if r == 2:
                return p
            p += 1
        # no 2 in the low T trits
        if full is None:
            full = 4 ** m
        if full < M:                      # X was the entire number
            return None                   # quiet
        T += T // 2 + 16


def digit_pow4(m, p):
    """d_p(4^m) by the brief's independent formula (weapons list, section 5)."""
    return pow(4, m, 3 ** (p + 1)) // 3 ** p % 3


def quiet_prefix_pow4(m, t):
    """Is 4^m quiet mod 3^t (first t trits all in {0,1})?"""
    X = pow(4, m, 3 ** t)
    while X:
        X, r = divmod(X, 3)
        if r == 2:
            return False
    return True


def gen_quiet_units(p):
    """All q with q < 3^p, q quiet, q = 1 (mod 3): exactly 2^(p-1) values (p >= 1).

    These are precisely the possible quiet prefixes n0 = 4^v mod 3^p
    of v's with first2(4^v) >= p (digit 0 of 4^v is forced to 1)."""
    qs = [1]
    for i in range(1, p):
        qs = qs + [q + 3 ** i for q in qs]
    return qs

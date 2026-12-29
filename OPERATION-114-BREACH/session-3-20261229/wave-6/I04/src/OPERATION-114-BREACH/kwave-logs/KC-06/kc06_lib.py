# kc06_lib.py — KC-06 (K-WAVE, OPERATION 114): F0 quiet-core census utilities.
# F0 := {n >= 1 : n^3 quiet}  (quiet(X) := all ternary digits of X in {0,1}).
# Conventions: little-endian ternary digits; span(X) = #trits of X (span(0)=0).

def tri(X):
    """Little-endian ternary digit list of X >= 0."""
    d = []
    if X == 0:
        return [0]
    while X:
        d.append(X % 3)
        X //= 3
    return d

def from_tri(ds):
    v = 0
    for t in reversed(ds):
        v = 3 * v + t
    return v

def tstr(X):
    """Big-endian ternary string."""
    return "".join(map(str, reversed(tri(X))))

def quiet(X):
    while X:
        if X % 3 == 2:
            return False
        X //= 3
    return True

def quiet_digits(ds):
    return all(t <= 1 for t in ds)

def span(X):
    n = 0
    while X:
        n += 1
        X //= 3
    return n

def first2(X):
    p = 0
    while X:
        if X % 3 == 2:
            return p
        X //= 3
        p += 1
    return -1

def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v

def strip3(n):
    return n // (3 ** v3(n))

def is_member_F0(n):
    """n in F0  <=>  n^3 fully quiet (exact big-int check)."""
    return quiet(n * n * n)

def J_F0(m):
    """Clean shift threshold of a 3-FREE F0 member m:
    J = span(m^3) + 1; every j >= J gives a member m*(3^j+1) (threshold law);
    at j = J-1 exactly one 2 at column 3*(J-1). For non-3-free members use
    the 3-free part (3^j+1 = 1 mod 3 preserves 3-freeness)."""
    m0 = strip3(m)
    return span(m0 ** 3) + 1

def rep(t):
    """Ternary repunit 1^t = (3^t-1)/2."""
    return (3 ** t - 1) // 2

def one01(t):
    """Ternary 10^t 1 = 3^(t+1)+1."""
    return 3 ** (t + 1) + 1

# KC-05 common library — Operation 114, K-WAVE. Exact integer arithmetic only.
# Quiet(X) := all ternary digits of X in {0,1}.  F1 := {n >= 1 : 4n^3 quiet}.

def quiet_div3(x):
    """Primary quietness arbiter: repeated divmod by 3 (little-endian digit walk)."""
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def quiet_base9(x):
    """SECOND arbiter: read base-9 digits. quiet(X) iff every base-9 digit in {0,1,3,4}
    (each base-9 digit b = d_{2i} + 3*d_{2i+1}; b<=4 and b!=2,5 <=> both ternary digits <=1)."""
    while x:
        if x % 9 > 4:
            return False
        x //= 9
    return True

def tern(x):
    """Little-endian ternary digit list."""
    ds = []
    while x:
        ds.append(x % 3)
        x //= 3
    return ds

def span(x):
    """Number of ternary digits of x (span(0)=0)."""
    s = 0
    while x:
        s += 1
        x //= 3
    return s

def supp(x):
    """Positions i with ternary digit 1."""
    ds = tern(x)
    return [i for i, d in enumerate(ds) if d == 1]

def is_member_f1(n):
    return quiet_div3(4 * n * n * n)

def is_member_f1_2x(n):
    """Doubly-checked membership (both arbiters)."""
    v = 4 * n * n * n
    a = quiet_div3(v)
    b = quiet_base9(v)
    assert a == b, (n, a, b)
    return a

def Tclean_f1(c):
    """Exact clean threshold T(c) = span(4c^3)+1 (KA-02/KA-06 C3, M = span of the cube block)."""
    return span(4 * c * c * c) + 1

def r_t(t):
    """ALL-ONES repunit r_t = (3^t - 1)/2, ternary digits 1^t."""
    return (3 ** t - 1) // 2

def p_t(t):
    """ONE-PLUS p_t = 3^t + 1, ternary digits 1 0^{t-1} 1."""
    return 3 ** t + 1

def r_family_tag(m):
    """Return t if m == r_t else None (2m+1 a power of 3)."""
    x = 2 * m + 1
    if x <= 1:
        return None
    t = 0
    while x % 3 == 0:
        x //= 3
        t += 1
    return t if x == 1 else None

def p_family_tag(m):
    """Return t if m == p_t = 3^t+1 else None (m-1 a power of 3)."""
    x = m - 1
    if x <= 0:
        return None
    t = 0
    while x % 3 == 0:
        x //= 3
        t += 1
    return t if x == 1 else None

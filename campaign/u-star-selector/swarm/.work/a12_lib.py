# A12 AUDIT LIB — exact big-int / modular arithmetic, monolith-faithful.
# Monolith defs (ErdosTernary2.lean @5dba1ba):
#   c 0 = 7; c 1 = 7; c (j+2) = c(j+1) + 3^(j+2)*c(j+1)^2 + 3^(2(j+1)+1)*c(j+1)^3   (ET2:255)
#   gstNavigationConstant s b = 4^(3^s * b) / 3^(s+1)                              (ET2:5102)
#   gstDigit R p = R/3^p % 3 ; gstCarry R p = (4*(R%3^p))/3^p                       (ET2:4766/4769)
#   GSTBadPair C d := not (d=2 and (C=0 or C=3))                                   (ET2:4996)
#   GSTOriginClosed / GSTResidualBoundary                                          (ET2:5964/5974)
_P3 = [3**i for i in range(400)]
P3 = _P3  # exported alias (import * skips underscore names)


def c_mod(s, t):
    """c_s mod 3^t via the exact recurrence (all ops +,* so mod-safe)."""
    M = _P3[t] if t > 0 else 1
    if s <= 1:
        return 7 % M
    cur = 7 % M
    for j in range(s - 1):            # produces c(2)..c(s)
        cur = (cur + _P3[j + 2] * cur * cur + _P3[2 * (j + 1) + 1] * cur**3) % M
    return cur

def c_exact(s):
    assert s <= 7
    cur = 7
    for j in range(s - 1):
        cur = cur + _P3[j + 2] * cur * cur + _P3[2 * (j + 1) + 1] * cur**3
    return cur

def tail_mod(s, b, J):
    """Q_s(b) = 4^(3^s*b)/3^(s+1) reduced mod 3^J (rows 0..J-1 exact)."""
    m = _P3[s + 1 + J]
    v = pow(4, _P3[s] * b, m)
    assert (v - 1) % _P3[s + 1] == 0, "LTE divisibility failed"
    return ((v - 1) // _P3[s + 1]) % _P3[J]

def digit3(X, p):
    return (X // _P3[p]) % 3

def carry4(X, p):
    return 4 * (X % _P3[p]) // _P3[p]

def happy(C, d):
    return d == 2 and C in (0, 3)

def first_witness(Xmod, J):
    for p in range(J):
        if happy(carry4(Xmod, p), digit3(Xmod, p)):
            return p
    return None

def v3n(x):
    v = 0
    while x and x % 3 == 0:
        v += 1; x //= 3
    return v

# ---- banked decision surface (verbatim from ET2:5893/5964/5974) ----
def large_prefix_closed(s, k):
    return (s == 3 and k >= 8) or (2 <= s and s != 3 and k >= 5)

def origin_closed(s, k, r):
    return (large_prefix_closed(s, k)
            or (s == 1 and k == 2 and r == 2)
            or (1 <= s and 4 <= s and k >= 4 and r == 2 and s == 1)  # s=1, 4<=k, r=2
            or (s == 1 and k >= 4 and r == 2)
            or (2 <= s and k == 2 and r == 1)
            or (s == 3 and k == 4 and r == 1)
            or (s == 3 and k == 6 and r == 2))

def residual_boundary(s, k, r):
    return ((s == 1 and (r == 1 or (r == 2 and (k == 1 or k == 3))))
            or (s == 3 and k <= 7 and not (k == 2 and r == 1)
                and not (k == 4 and r == 1) and not (k == 6 and r == 2))
            or (2 <= s and s != 3 and k <= 4 and not (k == 2 and r == 1)))

def sheet_class(s):
    return s if s <= 3 else 'S'

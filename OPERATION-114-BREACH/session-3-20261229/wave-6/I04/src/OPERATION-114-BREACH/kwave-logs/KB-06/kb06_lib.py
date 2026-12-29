# KB-06: F0-primitive window exhaustion, p = 9..12 (deep regime)
# Seat KB-06 of K-WAVE, OPERATION 114.
# Target system (frozen):
#   n = 4^v, first2(4^v) = p  (v >= 1, v not in {0,1,4} -> p finite)
#   (A) 4^v quiet mod 3^p  AND d_p(4^v) = 2
#   (B) 4^(3v) = (4^v)^3 quiet mod 3^(3p+3)
# VERDICT per p: joint tree on v mod 3^t empty by level 3p+1  <=>  KILL.

import sys
from fractions import Fraction

def digit(x, i):
    """ternary digit d_i(x) of a non-negative integer x (little-endian)."""
    return (x // (3 ** i)) % 3

def first_bad(x, t):
    """first i in [0,t) with ternary digit 2; None if quiet mod 3^t."""
    for i in range(t):
        if x % 3 == 2:
            return i
        x //= 3
    return None

def quiet_mod(x, t):
    """all ternary digits of x mod 3^t in {0,1}."""
    return first_bad(x, t) is None

def is_quiet_full(x):
    if x == 0:
        return True
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def first2(x):
    i = 0
    while True:
        if x % 3 == 2:
            return i
        x //= 3
        i += 1

def psi(y):
    """psi(y) = y + 3y^2 + 3y^3;  (1+3y)^3 = 1 + 9*psi(y)."""
    return y + 3 * y * y + 3 * y * y * y

def build_prefix_vals(p):
    """All Y with ternary digits y_0..y_{p-2} in {0,1} (as integer values).
    Count = 2^(p-1)."""
    vals = [0]
    for i in range(p - 1):
        step = 3 ** i
        vals = vals + [v + step for v in vals]
    return vals

def ap_a(p, Y):
    """a = 1 + 3*(Y + 2*3^(p-1)): a = 1 mod 3, digits 1..p-1 of a (= digits 0..p-2 of y)
    in {0,1}, digit p of a (= digit p-1 of y) = 2.  a in AP(p)."""
    return 1 + 3 * (Y + 2 * 3 ** (p - 1))

def ap_pattern(x, p):
    """x's ternary digits: d_1..d_{p-1} in {0,1} and d_p == 2 (x taken mod 3^(p+1))."""
    x %= 3 ** (p + 1)
    for i in range(1, p):
        if digit(x, i) == 2:
            return False
    return digit(x, p) == 2

# ---------------- Method M3: direct a-census ----------------
def G_census_m3(p):
    """Enumerate all a in AP(p) (2^(p-1) classes mod 3^(p+1)); check a^3 quiet mod 3^(p+2).
    Returns (G_list, death_histogram: first bad digit of a^3 -> count, max first bad)."""
    M = 3 ** (p + 2)
    G = []
    hist = {}
    mx = -1
    for Y in build_prefix_vals(p):
        a = ap_a(p, Y)
        z = pow(a, 3, M)
        fb = first_bad(z, p + 2)
        if fb is None:
            G.append(a)
        else:
            hist[fb] = hist.get(fb, 0) + 1
            if fb > mx:
                mx = fb
    return G, hist, mx

# ---------------- Method M4: psi prefix machine ----------------
def P_machine(L):
    """P_l = {y with digits 0..l-1 in {0,1} and psi(y) quiet mod 3^l}.
    Returns list Ps with Ps[l] = sorted list of such y-values."""
    Ps = [[0]]
    cur = [0]
    for l in range(1, L + 1):
        nxt = []
        step = 3 ** (l - 1)
        for yv in cur:
            for b in (0, 1):
                y2 = yv + b * step
                if quiet_mod(psi(y2), l):
                    nxt.append(y2)
        nxt.sort()
        Ps.append(nxt)
        cur = nxt
    return Ps

def G_census_m4(p, Ps):
    """G(p) via prefix machine + overflow-digit top-test.
    Uses PROVED identity: psi(y + 2*3^(p-1)) = psi(y) + 2*3^(p-1)  (mod 3^p),
    so the top digit of psi(ytop) = (overflow digit d_{p-1}(psi(y)) + 2) mod 3,
    and a = 1+3*ytop survives iff that is in {0,1} iff d_{p-1}(psi(y)) != 0."""
    G = []
    ov_hist = {}
    for yv in Ps[p - 1]:
        d = digit(psi(yv), p - 1)
        ov_hist[d] = ov_hist.get(d, 0) + 1
        if d != 0:
            G.append(1 + 3 * (yv + 2 * 3 ** (p - 1)))
    return sorted(G), ov_hist

# ---------------- Method M1: joint v-tree ----------------
def v_tree(p, Tmax, keep_classes=False, verbose=False):
    """Level-by-level digit filter on v mod 3^t.
    At transition t -> t+1 (class r' = r + j*3^t) impose:
      (A) digit t+1 of 4^v:  in {0,1} if t+1<p, ==2 if t+1==p, none if t+1>p
      (B) digit t+2 of 4^(3v): in {0,1} if t+2 <= 3p+2, none beyond
    (v mod 3^t determines 4^v mod 3^(t+1) and 4^(3v) mod 3^(t+2).)
    Returns counts[1..Tmax] and optionally the class lists."""
    S = [0]  # level 0: v mod 1
    counts = []
    classes = {}
    for t in range(0, Tmax):
        m1 = 3 ** (t + 2)
        m2 = 3 ** (t + 3)
        newS = []
        for r in S:
            base = 3 ** t
            for j in range(3):
                rp = r + j * base
                # (A)
                if t + 1 <= p:
                    dA = (pow(4, rp, 3 ** (t + 2)) // 3 ** (t + 1)) % 3
                    if t + 1 < p:
                        if dA == 2:
                            continue
                    else:
                        if dA != 2:
                            continue
                # (B)
                if t + 2 <= 3 * p + 2:
                    dB = (pow(4, 3 * rp, 3 ** (t + 3)) // 3 ** (t + 2)) % 3
                    if dB == 2:
                        continue
                newS.append(rp)
        S = newS
        counts.append(len(S))
        if keep_classes:
            classes[t + 1] = sorted(S)
        if verbose:
            print(f"    level {t+1}: {len(S)} survivors")
    return (counts, classes) if keep_classes else (counts, None)

# ---------------- Method M2: (3v)-survivor residue intersection ----------------
def w_intersect(p):
    """(3v)-survivor enumeration, direct form:
       A = {v mod 3^p : 4^v mod 3^(p+1) has AP(p) pattern}   (|A| = 2^(p-1))
       V = {v mod 3^p : 4^(3v) = 64^v quiet mod 3^(p+2)}      (|V| = 2^p)
       joint level-p survivors = A & V  (bijection with G(p))."""
    M = 3 ** p
    M1 = 3 ** (p + 1)
    M2 = 3 ** (p + 2)
    A = set()
    V = set()
    x = 1  # 4^v mod M1
    z = 1  # 64^v mod M2
    for v in range(M):
        if ap_pattern(x, p):
            A.add(v)
        if quiet_mod(z, p + 2):
            V.add(v)
        x = (x * 4) % M1
        z = (z * 64) % M2
    return sorted(A), sorted(V), sorted(A & V)

# ---------------- Method M5: z-frame cube-root enumeration ----------------
def cbrt_lift(z, p):
    """a mod 3^(p+1), a = 1 mod 3, with a^3 = z mod 3^(p+2) (z = 1 mod 9).
    Digit-by-digit lift (ramified Hensel, step exact for i >= 1)."""
    a = 1
    for i in range(1, p + 1):
        cur = pow(a, 3, 3 ** (i + 2))
        d = (digit(z, i + 1) - digit(cur, i + 1)) % 3
        a = a + d * 3 ** i
    assert pow(a, 3, 3 ** (p + 2)) == z % 3 ** (p + 2)
    return a

def zframe(p):
    """Enumerate z = 1 + 9u, u digits 0..p-1 in {0,1} (z quiet mod 3^(p+2), z=1 mod 9),
    lift cube root a, test a's pattern. Independent path to G(p)."""
    wit = []
    us = [0]
    for i in range(p):
        s = 3 ** i
        us = us + [u + s for u in us]
    for u in us:
        z = 1 + 9 * u
        a = cbrt_lift(z, p)
        if ap_pattern(a, p):
            wit.append((z, a))
    return wit

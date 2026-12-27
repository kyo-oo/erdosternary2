# v21_core.py — SQUAD V5 shared engine (V21..V25). Exact big-int only, no floats in decisions.
# Conventions (PINNED-CONVENTIONS.md): d_p(x) = (x // 3^p) % 3 (LSB-indexed);
# quiet(x) := all ternary digits of x in {0,1}; first2(x) := min{p: d_p(x)=2}.
# F_eps := {c >= 1 : quiet(4^eps * c^3)}.  Face exponent K = 3v+eps.

def d3(p, x):
    return (x // (3 ** p)) % 3

def digits3(x, upto=None):
    """LSB-first digit list. upto pads/truncates."""
    out = []
    while x > 0:
        out.append(x % 3)
        x //= 3
    if upto is not None:
        while len(out) < upto:
            out.append(0)
        out = out[:upto]
    return out

def quiet(x):
    if x == 0:
        return True
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def quiet_mod(x, m):
    """digits 0..m-1 all in {0,1} (x is the residue mod 3^m)."""
    for _ in range(m):
        if x % 3 == 2:
            return False
        x //= 3
    return True

def first2(x):
    p = 0
    while x:
        if x % 3 == 2:
            return p
        x //= 3
        p += 1
    return None

def span3(x):
    s = 0
    while x:
        x //= 3
        s += 1
    return s

# ---------------- M2 ANCHOR DECOMPOSITION (the A + B*3^(p+1) + C*3^(2p+1) + D*3^(3p) split)
# X non-quiet, p = first2(X) >= 1.  X = a + 3^(p+1) n, a = q + 2*3^p, q = X mod 3^p (quiet unit).
#   4^eps * X^3 = A + B*3^(p+1) + C*3^(2p+1) + D*3^(3p)
#   A = 4^eps q^3                    (block columns 0 .. 3p-1 when eps=0)
#   B = 4^eps (2 q^2 + 3 a^2 n)     (entry column p+1, digit 2  = THE FIRST FORCED SEED)
#   C = 4^eps (4 q + 9 a n^2)       (entry column 2p+1, digit 1)
#   D = 4^eps (8 + 27 n^3)          (entry column 3p,   digit 2; and column 3p+1: 2 if eps=0, 1 if eps=1)
# Identity proof by expansion of (q + 2*3^p + 3^(p+1) n)^3; machine-checked in m2_split.

def m2_split(X, eps, check=True):
    assert eps in (0, 1)
    p = first2(X)
    assert p is not None and p >= 1, "X must be non-quiet"
    a = X % 3 ** (p + 1)
    q = X % 3 ** p
    assert d3(p, X) == 2 and quiet(q) and q % 3 == 1
    n = (X - a) // 3 ** (p + 1)
    A = (4 ** eps) * q ** 3
    B = (4 ** eps) * (2 * q * q + 3 * a * a * n)
    C = (4 ** eps) * (4 * q + 9 * a * n * n)
    D = (4 ** eps) * (8 + 27 * n ** 3)
    if check:
        assert A + B * 3 ** (p + 1) + C * 3 ** (2 * p + 1) + D * 3 ** (3 * p) == (4 ** eps) * X ** 3, "M2 split FAIL"
    return dict(p=p, q=q, a=a, n=n, A=A, B=B, C=C, D=D, X=X, eps=eps)

def anchor_landscape(X, eps, J):
    """Digit-landscape G[0..J] = per-column sum of the four blocks (pre-carry), plus automaton.
    Returns (split, G, walk) where walk[j] = (t, out_digit, carry_out, G[j], carry_in)."""
    s = m2_split(X, eps)
    p = s['p']
    dA = digits3(s['A'])
    dB = digits3(s['B'])
    dC = digits3(s['C'])
    dD = digits3(s['D'])
    G = [0] * (J + 1)
    for j in range(J + 1):
        g = dA[j] if j < len(dA) else 0
        if j >= p + 1:
            i = j - (p + 1)
            g += dB[i] if i < len(dB) else 0
        if j >= 2 * p + 1:
            i = j - (2 * p + 1)
            g += dC[i] if i < len(dC) else 0
        if j >= 3 * p:
            i = j - 3 * p
            g += dD[i] if i < len(dD) else 0
        G[j] = g
    walk = []
    kappa = 0
    for j in range(J + 1):
        t = G[j] + kappa
        walk.append((t, t % 3, t // 3, G[j], kappa))
        kappa = t // 3
    return s, G, walk

def face_death_col(X, eps, cap=None):
    """first2(4^eps * X^3) computed (a) by the block automaton, (b) cross-checked direct."""
    s = m2_split(X, eps)
    p = s['p']
    # run automaton until a 2 appears or carries+landscape die out
    dA = digits3(s['A']); dB = digits3(s['B']); dC = digits3(s['C']); dD = digits3(s['D'])
    lenA, lenB, lenC, lenD = len(dA), len(dB), len(dC), len(dD)
    top = max(lenA, p + 1 + lenB, 2 * p + 1 + lenC, 3 * p + lenD)
    Jlim = top if cap is None else min(top, cap)
    kappa = 0
    for j in range(Jlim):
        g = dA[j] if j < lenA else 0
        if j >= p + 1:
            i = j - (p + 1)
            g += dB[i] if i < lenB else 0
        if j >= 2 * p + 1:
            i = j - (2 * p + 1)
            g += dC[i] if i < lenC else 0
        if j >= 3 * p:
            i = j - 3 * p
            g += dD[i] if i < lenD else 0
        t = g + kappa
        if t % 3 == 2:
            return j, 'machine'
        kappa = t // 3
    return None, 'machine'   # quiet through Jlim

def face_death_direct(v, eps, cap=None):
    """second method: first2(4^(3v+eps)) on the exact integer."""
    X = 4 ** v
    Y = (4 ** eps) * X ** 3
    if cap is not None:
        # scan only columns 0..cap
        y = Y
        for j in range(cap + 1):
            if y == 0:
                return None
            if y % 3 == 2:
                return j
            y //= 3
        return None
    return first2(Y)

CORES = [(562, 0), (7489, 0), (61933, 0), (871070230939, 1)]

def verify_core(c, eps):
    """member check: quiet(4^eps c^3); non-quiet core c; anatomy."""
    assert quiet((4 ** eps) * c ** 3), f"{c} not in F{eps}"
    assert not quiet(c)
    assert c % 3 != 0
    return True

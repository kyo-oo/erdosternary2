# ka04_lib.py — KA-04 (K-WAVE) library: window machine, trees, signatures.
# Conventions (fixed):
#   d_p(X)  = (X // 3^p) % 3            little-endian ternary digit
#   digits(X) -> list, little-endian
#   quiet(X) = all ternary digits in {0,1}
#   first2(X) = min p with d_p(X)=2, else None
#   F_kappa(n): n in F_kappa  <=>  quiet(kappa * n^3)     (kappa=4: F1, kappa=1: F0)
#   p = first2(n); n = n0 + 3^p * w ;  n0 quiet, w = 2 (mod 3), 3-|w when 3-|n.
#   WINDOW IDENTITY (exact binomial):
#     kappa*n^3 = A + B*3^{p+1} + C*3^{2p+1} + D*3^{3p}
#     A = kappa*n0^3, B = kappa*n0^2*w, C = kappa*n0*w^2, D = kappa*w^3
#     seeds mod 3: B = 2, C = 1, D = 2   (n0 = 1 mod 3 when 3-|n)
# Tree (KA-01 conventions, re-derived here):
#   U_t = {r mod 3^t : 3-|r, quiet(kappa*r^3 mod 3^{t+1})}   fertile unit nodes
#   fertile node r at level t: children r+j*3^t; all 3 are quiet mod 3^{t+1} (node property),
#   exactly one child j* is doomed at level t+2:  j*(r) = (2 - D_t) mod 3,
#   D_t = d_{t+1}(kappa*r^3)  (r the canonical rep in [0,3^t)).
#   A unit survivor path of n: level-t digit e_t must satisfy e_t != j*(r_t)
#   for all t >= 1 at which the node is fertile... plus fertility of every node on the path.

def digits(X):
    """little-endian ternary digit list"""
    if X == 0:
        return []
    ds = []
    while X:
        ds.append(X % 3)
        X //= 3
    return ds

def digit(X, p):
    return (X // 3**p) % 3

def quiet(X):
    while X:
        if X % 3 == 2:
            return False
        X //= 3
    return True

def first2(X):
    p = 0
    while X:
        if X % 3 == 2:
            return p
        X //= 3
        p += 1
    return None

def span(X):
    return len(digits(X))

def tri_str(X):
    ds = digits(X)
    return ''.join(str(d) for d in reversed(ds)) if ds else '0'

# ---------- second methods (independent code paths) ----------
def quiet2(X):
    """second method: reconstruct from string"""
    s = ''
    Y = X
    while Y:
        s = str(Y % 3) + s
        Y //= 3
    return '2' not in s

def first2_str(X):
    s = ''
    Y = X
    while Y:
        s = str(Y % 3) + s
        Y //= 3
    i = s.rfind('2')   # RIGHTMOST '2' = lowest position (first2 is the LOWEST 2-digit)
    return None if i < 0 else len(s) - 1 - i

# ---------- window machine ----------
def window_parts(n, kappa, p):
    n0 = n % 3**p
    w = (n - n0) // 3**p
    A = kappa * n0**3
    B = kappa * n0 * n0 * w
    C = kappa * n0 * w * w
    D = kappa * w**3
    return n0, w, A, B, C, D

def window_check(n, kappa, p):
    """verify exact binomial identity"""
    n0, w, A, B, C, D = window_parts(n, kappa, p)
    return A + B * 3**(p + 1) + C * 3**(2 * p + 1) + D * 3**(3 * p) == kappa * n**3

def carry_tree(n, kappa, p):
    """digit-wise addition of A + B*3^{p+1} + C*3^{2p+1} + D*3^{3p} with running carry.
    Returns (sumdigits, carries, a_digits, columns) — sumdigits must equal digits(kappa*n^3)."""
    n0, w, A, B, C, D = window_parts(n, kappa, p)
    N = span(kappa * n**3) + 1
    aD, bD, cD, dD = digits(A), digits(B), digits(C), digits(D)
    def get(ds, i):
        return ds[i] if i < len(ds) else 0
    out = []
    car = []
    carry = 0
    for i in range(N):
        tot = get(aD, i) + carry
        if i >= p + 1:
            tot += get(bD, i - (p + 1))
        if i >= 2 * p + 1:
            tot += get(cD, i - (2 * p + 1))
        if i >= 3 * p:
            tot += get(dD, i - 3 * p)
        out.append(tot % 3)
        carry = tot // 3
        car.append(carry)
    assert sum(out[i] * 3**i for i in range(N)) == kappa * n**3, "carry tree mismatch"
    return out, car, aD

# ---------- kill signature (Route 2) ----------
def kill_signature(n, kappa, tmax):
    """j*(r_t) along the path of n: (2 - d_{t+1}(kappa*(n mod 3^t)^3)) mod 3, t = 0..tmax-1.
    r_0 = 0 by convention (n mod 1); signature meaningful for t >= 1."""
    sig = []
    for t in range(tmax):
        r = n % 3**t
        Dt = digit(kappa * r**3, t + 1)
        sig.append((2 - Dt) % 3)
    return sig

# ---------- unit fertile tree ----------
def unit_tree(kappa, tmax):
    """list of levels: level t = list of r mod 3^t, 3-|r, quiet(kappa r^3 mod 3^{t+1})"""
    levels = [[1]]  # level 1: r = 1 mod 3 (3-|r, quiet mod 9 iff kappa=4: 4; kappa=1: 1)
    # note for kappa=1: 4*? no: level1 = {1} both trees since 1^3=1, 4*1=4 quiet mod 9
    for t in range(1, tmax):
        p3 = 3**t
        new = []
        for r in levels[-1]:
            if digit(kappa * r**3, t) <= 1:      # fertile: all 3 children quiet mod 3^{t+1}
                for j in range(3):
                    new.append(r + j * p3)
        levels.append(new)
    return levels

# ---------- power-4 digit tools ----------
P3 = [3**i for i in range(200)]

def pow4_digits(K, M):
    """digits 0..M-1 of 4^K (as list), via single modular pow."""
    R = pow(4, K, 3**M)
    return digits(R) + [0] * (M - len(digits(R)))

def first2_pow4(K, M=96):
    """first 2-digit position of 4^K searching columns 0..M-1; None if none found."""
    R = pow(4, K, 3**M)
    p = 0
    while R:
        if R % 3 == 2:
            return p
        R //= 3
        p += 1
    return None

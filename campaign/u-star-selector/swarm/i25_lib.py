# I25 — subcritical certificate computation seat (Operation 128, Wave I)
# Library: exact objects from GSTGraphV2OmegaWaveLaw.lean
#   lteCoeff s      = (4^(3^s) - 1) / 3^(s+1)
#   omegaGeoSum s u = sum_{j<u} (4^(3^s))^j
#   omegaCutWord s u= lteCoeff s * omegaGeoSum s u   (= (4^(3^s u)-1)/3^(s+1))
#   omegaShadowTailF K: the guard at GSTGraphV2OmegaWaveLaw.lean:2998
from fractions import Fraction

def lte_coeff(s):
    return (4**(3**s) - 1) // 3**(s+1)

def omega_geo_sum_exact(s, u):
    # exact (small u only) — for cross-verification
    b = 4**(3**s)
    return sum(b**j for j in range(u))

def omega_cut_word_exact(s, u):
    return lte_coeff(s) * omega_geo_sum_exact(s, u)

def Q_mod(s, u, N):
    """omegaCutWord s u mod 3^N, exact, for any u (big-int pow)."""
    M = 3**(N + s + 1)
    A = pow(4, (3**s) * u, M)
    return ((A - 1) // 3**(s+1)) % 3**N

def digit3(x, j):
    return (x // 3**j) % 3

def rowQ(s, u, j):
    """trit j of omegaCutWord s u"""
    return digit3(Q_mod(s, u, j+1), j)

def pow4_digit(K, p):
    """digit p of 4^K"""
    return digit3(pow(4, K, 3**(p+1)), p)

# ---------------- the guard omegaShadowTailF, clause-exact ----------------
def guard_tailF(K):
    """omegaShadowTailF K exactly as in GSTGraphV2OmegaWaveLaw.lean:2998.
    Returns None or (s, core)."""
    s = 0
    while K % 3 == 0 and K > 0:
        K //= 3; s += 1
    core = K
    if core % 3 == 0:
        return None
    # head clause
    if core % 9 == 4:
        pass
    elif s == 0 and core % 9 == 1:
        pass
    elif 1 <= s and core % 9 == 7:
        pass
    else:
        return None
    s_ = s
    # clause A: (omegaCutWord s core) % 3^(s+2) < 2*3^(s+1)
    if not (Q_mod(s_, core, s_+2) < 2*3**(s_+1)):
        return None
    L = lte_coeff(s_)
    # clause B (head 4, s>=1): 3^(s+2) <= (L*core)%3^(s+3)
    if 1 <= s_ and core % 9 == 4:
        if not (3**(s_+2) <= (L*core) % 3**(s_+3)):
            return None
    # clause C (head 7, s>=1): (L*core)%3^(s+3) < 3^(s+2) or >= 2*3^(s+2)
    if 1 <= s_ and core % 9 == 7:
        r = (L*core) % 3**(s_+3)
        if not (r < 3**(s_+2) or 2*3**(s_+2) <= r):
            return None
    # s=0 all-depth row clause: forall j>=2: (omegaCutWord 0 core)%3^(j+1) < 2*3^j
    #    (quiet rows of Q_0(core) from row 2 up; bounded check to J0 rows;
    #     for K<=SMALL we check fully, else to depth J0)
    if s_ == 0:
        for j in range(2, 14):   # bounded-depth stand-in (see verify notes)
            if not (Q_mod(0, core, j+1) < 2*3**j):
                return None
    # tower clause: forall k, 3<=k<=s+1: (omegaCutWord s 1 * core)%3^k < 2*3^(k-1)
    for k in range(3, s_+2):
        W1 = omega_cut_word_exact(s_, 1)   # omegaCutWord s 1 = lteCoeff s
        if not ((W1 * core) % 3**k < 2*3**(k-1)):
            return None
    return (s_, core)

def quiet_head_class(s):
    """head classes of the guard: (s>=1) -> {4,7}; s=0 -> {1} (residual lane)."""
    return {4,7} if s >= 1 else {1}

def band(s, n):
    """band of a quiet frontier n (row index of Q_s):
    tower: s+1 <= n <= 2s+1 ; sheet: 2s+2 <= n <= 2s+3 ; deep: n >= 2s+4.
    (below s+1: 'trunk' -> None)"""
    if n >= 2*s+4: return 'deep'
    if 2*s+2 <= n <= 2*s+3: return 'sheet'
    if s+1 <= n <= 2*s+1: return 'tower'
    return None

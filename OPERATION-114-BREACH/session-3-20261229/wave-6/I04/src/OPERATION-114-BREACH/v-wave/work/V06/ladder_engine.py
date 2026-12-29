# ladder_engine.py — SQUAD V2 shared engine (V06..V10)
# Conventions (PINNED-CONVENTIONS.md):
#   d_p(x) = (x // 3^p) % 3  (LSB-indexed ternary digits)
#   u* = 3-adic (log 4)/3 in Z_3, computed by ustar_mod v2 (FIXED, PINNED §2)
#   master decomposition: 4^K = 4^a + 3^{s+1} T, T = 4^a j u* E_s(j), K = a + 3^s j
#   T_{a,s,j} := (4^K - 4^a) / 3^{s+1}  (exact positive integer; chart: s>=1, 3|j allowed
#       in the EXTENDED sense used by the ladder: the digit-block split stays exact;
#       the canonical chart convention 3-fre-e j is used where Theorems I/II need it)
import sys

PY = "/home/z/.venv/bin/python3"

def v3(k):
    if k == 0:
        return 1 << 30  # v3(0) = infinity sentinel; callers use k >= 1
    k = abs(k)
    v = 0
    while k % 3 == 0:
        v += 1; k //= 3
    return v

def ustar_mod(D):
    """u* mod 3^D — PINNED-CONVENTIONS §2 v2 (FIXED). Never break on valuation."""
    total = 0
    for k in range(1, 2 * D + 6):
        val = k - 1 - v3(k)
        if val >= D:
            continue
        kp = k // 3 ** v3(k)
        term = pow(3, val, 3**D) * pow(kp, -1, 3**D) % 3**D
        total = (total + (-term if k % 2 == 0 else term)) % 3**D
    return total

U_CACHE = {}
def U(D):
    """u* mod 3^D (cached)."""
    if D not in U_CACHE:
        # coherence: build once at max needed? keep simple: direct + coherence check externally
        U_CACHE[D] = ustar_mod(D)
    return U_CACHE[D]

def digs(x, N):
    """LSB-first ternary digits of the integer/3-adic rep x (0 <= x < 3^N not required for ints)."""
    out = []
    for _ in range(N):
        out.append(x % 3)
        x //= 3
    return out

def d_p(x, p):
    return (x // 3**p) % 3

def dpow4(K, p):
    """d_p(4^K) — fast oracle."""
    m = 3**(p+1)
    return (pow(4, K, m) // 3**p) % 3

def face_rows(K, P):
    """rows 0..P of 4^K as a list."""
    m = 3**(P+1)
    x = pow(4, K, m)
    return [(x // 3**p) % 3 for p in range(P+1)]

def is_clean_digits(ds):
    return all(d in (0, 1) for d in ds)

def is_quiet(x):
    """all ternary digits of the nonneg integer x in {0,1}."""
    if x == 0:
        return True
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def T_mod(a, s, j, N):
    """T_{a,s,j} mod 3^N, exact (K = a + 3^s j)."""
    K = a + 3**s * j
    M = 3**(s+1+N)
    num = (pow(4, K, M) - pow(4, a, M)) % M
    return num // 3**(s+1)

def T_exact(a, s, j):
    """exact big-int T_{a,s,j} (K = a + 3^s j)."""
    K = a + 3**s * j
    return (4**K - 4**a) // 3**(s+1)

def lin_mod(m_coef, j, N):
    """digits of (m_coef * j * u*) mod 3^N — the linear stream L."""
    return (m_coef % 3**N) * (j % 3**N) % 3**N * U(N) % 3**N

def Lstream(m_coef, j, N):
    """LSB digit list of m_coef*j*u* mod 3^N."""
    return digs(lin_mod(m_coef, j, N), N)

def exp3(x, N):
    """3-adic exp of x mod 3^N. x must satisfy x % 3 == 0 and be given modulo 3^{N+1}
    (callers: x = 3*u* mod 3^{N+1} via 3*U(N)). term_k = 3^{vx*k - v3(k!)} * y^k * inv(k!/3^{v3(k!)})
    with y = x/3^{vx} a unit — the 3-power is DIVIDED OUT, never inverted (k! is not a unit).
    Skips, never breaks, on valuation."""
    assert x % 3 == 0
    M = 3**N
    vx = v3(x)
    if vx >= (1 << 29):
        return 1  # x = 0
    y = x // 3**vx      # unit, known mod 3^N (from x mod 3^{N+1})
    total = 1 % M
    fact = 1
    for k in range(1, 2*N + 8):
        v3f = v3(fact)                       # v3(k!)
        vk = vx * k - v3f                     # valuation of term
        if vk >= N:
            fact *= (k + 1)
            continue
        den = (fact // 3**v3f) % M            # k!/3^{v3(k!)} — a unit
        t = pow(3, vk, M) * pow(y, k, M) % M * pow(den, -1, M) % M
        total = (total + t) % M
        fact *= (k + 1)
    return total % M

def digitsum3(k):
    return sum(digs(k, 20))

def repunit(t):
    """r_t = (3^t - 1)/2 = 111..1_3 (t ones)."""
    return (3**t - 1) // 2

def first2(x, maxp=1 << 30):
    """first (lowest) position with digit 2; None if none within loop (use bounded)."""
    p = 0
    while x:
        if x % 3 == 2:
            return p
        x //= 3
        p += 1
    return None

def first2_pow4(K, maxp):
    """first row p <= maxp with d_p(4^K) = 2; None if none."""
    m = 3**(maxp+1)
    x = pow(4, K, m)
    for p in range(maxp+1):
        if x % 3 == 2:
            return p
        x //= 3
    return None

def clean_depth_pow4(K, maxp):
    return first2_pow4(K, maxp)

def v3_int(k):
    return v3(k)

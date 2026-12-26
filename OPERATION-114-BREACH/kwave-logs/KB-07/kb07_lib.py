# kb07_lib.py — KB-07 shared ternary/window utilities (exact integer arithmetic only)
# Seat KB-07, K-WAVE, OPERATION 114. The rigidity collision: window machine vs powers of 4.
import random

P3 = [3**t for t in range(0, 80)]  # exact python ints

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

def quiet_mod(x, t):
    """digits 0..t-1 of x all in {0,1}"""
    for i in range(t):
        if x % 3 == 2:
            return False
        x //= 3
    return True

def first2(x):
    q = 0
    while x:
        if x % 3 == 2:
            return q
        x //= 3
        q += 1
    return None  # quiet

def tri(x):
    if x == 0:
        return "0"
    return "".join(str(t) for t in reversed(digs(x)))

def v3(x):
    """3-adic valuation, x != 0"""
    v = 0
    while x % 3 == 0:
        x //= 3
        v += 1
    return v

# ---------------- digit-level cube map ----------------
def cube_digits_map(ds, n, sigma=1):
    """Digit-level map C -> sigma*C^3 for C with digits ds (little-endian, ds[0]=d_0),
    producing the first n output digits e_0..e_{n-1} (little-endian).
    Triangular recurrence:  e_i = (S_i + k_{i-1}) mod 3,  k_i = (S_i + k_{i-1}) // 3,
    S_i = sum_{a+b+c=i} d_a d_b d_c  (convolution of the digit sequence with itself twice).
    Only digits d_0..d_i enter (triangularity); verified against big-int in kb07_e12.py.
    Returns (es, carries) where carries[i] = k_i."""
    m = len(ds)
    # extend digits by zero as needed
    es = []
    ks = []  # carry after column i
    kprev = 0
    for i in range(n):
        S = 0
        # all (a,b,c) with a+b+c = i, a,b,c <= i
        for a in range(0, min(i, m - 1) + 1):
            da = ds[a] if a < m else 0
            if da == 0:
                continue
            for b in range(0, min(i - a, m - 1) + 1):
                db = ds[b] if b < m else 0
                if db == 0:
                    continue
                c = i - a - b
                if c < 0 or c > m - 1:
                    continue
                dc = ds[c] if c < m else 0
                S += da * db * dc
        tot = sigma * S + kprev
        es.append(tot % 3)
        kprev = tot // 3
        ks.append(kprev)
    return es, ks

def cube_digits_map_fast(ds, n, sigma=1):
    """O(n^2) version: convolve once. ds little-endian (d_0 first). Returns es (len n)."""
    m = len(ds)
    L = 4 * n + 8
    d = list(ds) + [0] * (L - m)
    # first convolution: u_s = sum_{a+b=s} d_a d_b
    u = [0] * L
    for a in range(m):
        if d[a]:
            for b in range(m):
                u[a + b] += d[a] * d[b]
    # second: S_i = sum_{s+c=i} u_s d_c
    S = [0] * L
    for s in range(2 * m):
        if u[s]:
            for c in range(m):
                if d[c]:
                    S[s + c] += u[s] * d[c]
    es = []
    kprev = 0
    for i in range(n):
        tot = sigma * S[i] + kprev
        es.append(tot % 3)
        kprev = tot // 3
    return es

# ---------------- window machine decomposition ----------------
def decompose(C, p):
    """C = n0 + 3^p * w with n0 = C mod 3^p (the quiet prefix), w the rest."""
    n0 = C % P3[p]
    w = (C - n0) // P3[p]
    return n0, w

def window_terms(n0, w, p, sigma):
    """The four terms of sigma*C^3 with C = n0 + 3^p w:
       sigma*n0^3 + (sigma*n0^2 w) 3^{p+1} + (sigma n0 w^2) 3^{2p+1} + (sigma w^3) 3^{3p}.
       Returns the four integer coefficients (unshifted), offsets (0, p+1, 2p+1, 3p).
       Identity: (n0 + 3^p w)^3 = n0^3 + n0^2 w 3^{p+1} + n0 w^2 3^{2p+1} + w^3 3^{3p}."""
    return (sigma * n0**3, sigma * n0 * n0 * w, sigma * n0 * w * w, sigma * w**3)

# ---------------- discrete log base 4 mod 3^T (Hensel lift) ----------------
def dlog4(C, T):
    """Return v in [0, 3^(T-1)) with 4^v = C mod 3^T. Requires C = 1 mod 3, T >= 2.
    Hensel lift digit by digit: maintains 4^v = C mod 3^{k+1}."""
    assert C % 3 == 1
    v = 0  # 4^0 = 1 = C mod 3 (C=1 mod 3)
    for k in range(0, T - 1):
        # current: 4^v = C mod 3^{k+1}; want v' = v + j*3^k with 4^{v'} = C mod 3^{k+2}
        cur = pow(4, v, P3[k + 2]) if k + 2 <= 79 else None
        # 4^{3^k} = 1 + 3^{k+1} u, u not = 0 mod 3 (LTE: v3(4^{3^k}-1) = k+1)
        g = pow(4, P3[k], P3[k + 2])  # = 1 + 3^{k+1} u
        # need j: cur * g^j = C mod 3^{k+2};  g^j = 1 + j*u*3^{k+1} mod 3^{k+2}
        # cur*(1 + j u 3^{k+1}) = C  =>  j u cur = (C - cur)/3^{k+1} mod 3
        diff = ((C - cur) // P3[k + 1]) % 3
        u = ((g - 1) // P3[k + 1]) % 3
        curinv = cur % 3  # cur = 1 mod 3 => inverse = itself
        j = (diff * u * curinv) % 3
        v = v + j * P3[k]
    assert pow(4, v, P3[T]) == C % P3[T]
    return v

def quiet_pow4(K, D):
    """first2 position of 4^K, searching digits 0..D-1 (returns None if quiet through D)."""
    x = pow(4, K, P3[D])
    for i in range(D):
        if x % 3 == 2:
            return i
        x //= 3
    return None

"""I07 library -- INDEPENDENT implementation for attacking seat A09 (Operation 114, session 3).
Run with `python3 -I`.  u* is taken from the pinned `ustar_mod` (scripts/audit_intelligence.py).
Everything here is exact integer arithmetic.

Chart (K, s, a, j): K = a + 3^s j, a = K mod 3^s, 3 !| j, 4^a < 3^(s+1), s >= 1  (A09's definition).
Series: 4^K = sum_k A_k,  A_k = 4^a T_k,  T_k = W^k / k!,  W = 3^(s+1) u,  u = j u*.
  k! = 3^v_k k'_k  ->  A_k = 3^(e_k) B_k,  e_k = k(s+1) - v_k,  B_k = 4^a u^k (k'_k)^{-1}.
A_k mod 3^P needs only u mod 3^P and (k'_k)^{-1} mod 3^P (no extra precision: 3^(e_k) B_k mod 3^P
depends on B_k mod 3^(P-e_k), which is determined by B_k mod 3^P).
"""
import sys

SCRIPTS = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts"
if SCRIPTS not in sys.path:
    sys.path.insert(0, SCRIPTS)
from audit_intelligence import ustar_mod  # pinned implementation (do not re-implement)

_UCACHE = {}


def ustar(P):
    if P not in _UCACHE:
        _UCACHE[P] = ustar_mod(P)
    return _UCACHE[P]


def ustar_limit(N, t=None):
    """Independent reference: u* mod 3^N = lim_t (4^(3^t) - 1) / 3^(t+1) mod 3^(t+1).
    4^(3^t) - 1 = 3^(t+1) (u* + O(3^(t+1))), so t = N gives u* mod 3^N; 4^(3^t) is needed mod 3^(t+1+N)."""
    if t is None:
        t = N
    q = 3 ** (t + 1)
    x = pow(4, 3 ** t, 3 ** (t + 1 + N))
    return ((x - 1) // q) % 3 ** N


def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def vfact(k):
    """v_3(k!) by Legendre."""
    v = 0
    q = k
    while q:
        q //= 3
        v += q
    return v


def e_val(k, s):
    """e_k = k(s+1) - v_3(k!) = v_3(T_k)."""
    return k * (s + 1) - vfact(k)


def ksharp(s, P):
    """Sharp truncation: max k with e_k < P (-1 if none).  Scans k up to P (e_k >= k >= P for k >= P)."""
    m = -1
    for k in range(1, P + 1):
        if e_val(k, s) < P:
            m = k
    return m


def Krule(s, P):
    return (2 * P - 1) // (2 * s + 1)


def charts(Kmax, smin=1, smax=None, allow_j_div3=False):
    """All admissible charts with K <= Kmax, smin <= s <= smax."""
    out = []
    s = smin
    while 3 ** s <= Kmax and (smax is None or s <= smax):
        m3 = 3 ** s
        lim = 3 ** (s + 1)
        a = 0
        while 4 ** a < lim:
            jmax = (Kmax - a) // m3
            for j in range(1, jmax + 1):
                if allow_j_div3 or j % 3 != 0:
                    out.append((a + m3 * j, s, a, j))
            a += 1
        s += 1
    return out


def series(K, s, a, j, P, kmax=None):
    """A[k] = A_k mod 3^P for k = 0..kmax (default P).  A[0] = 4^a mod 3^P."""
    M = 3 ** P
    u = (j * ustar(P)) % M
    if kmax is None:
        kmax = P
    fa = pow(4, a, M)
    A = [fa]
    kp = 1  # k'_k mod M
    v = 0
    upow = 1
    for k in range(1, kmax + 1):
        e = v3(k)
        v += e
        kp = kp * (k // 3 ** e) % M
        upow = upow * u % M
        ek = k * (s + 1) - v
        if ek >= P:
            A.append(0)
        else:
            A.append(fa * pow(3, ek, M) % M * upow % M * pow(kp, -1, M) % M)
    return A


def oracle_digits(K, P):
    x = pow(4, K, 3 ** P)
    out = []
    for _ in range(P):
        out.append(x % 3)
        x //= 3
    return out


def carry_stream(A, P, direct=False):
    """gamma_p := floor( sum_k (A_k mod 3^p) / 3^p ), p = 0..P, BY DEFINITION (direct=True recomputes
    every S_p from scratch; default uses the exact identity S_{p+1} = S_p + 3^p Delta_p).
    Returns (Delta[0..P-1], gamma[0..P], digit[0..P-1]) with digit_p = (gamma_p + Delta_p) mod 3."""
    n = len(A)
    D = []
    for k in range(n):
        x = A[k]
        if x == 0:
            continue  # term is 0 mod 3^P: contributes no digit, no low part
        row = []
        for _ in range(P):
            row.append(x % 3)
            x //= 3
        D.append(row)
    nz = [k for k in range(n) if A[k] != 0]
    Delta = [sum(D[i][p] for i in range(len(D))) for p in range(P)]
    gamma = [0] * (P + 1)
    digit = [0] * P
    if direct:
        for p in range(P + 1):
            q = 3 ** p
            gamma[p] = sum(A[k] % q for k in nz) // q
    else:
        S = 0
        pw = 1
        for p in range(P):
            S += pw * Delta[p]
            pw *= 3
            gamma[p + 1] = S // pw
    for p in range(P):
        digit[p] = (gamma[p] + Delta[p]) % 3
    return Delta, gamma, digit


def b0_recurrence(gamma, Delta):
    """Check gamma_{p+1} == floor((gamma_p + Delta_p)/3) for all p; return number of failures."""
    bad = 0
    for p in range(len(Delta)):
        if gamma[p + 1] != (gamma[p] + Delta[p]) // 3:
            bad += 1
    return bad


_MC = {}


def mcount(s, p):
    """m_p = #{k >= 1 : e_k <= p}."""
    if (s, p) in _MC:
        return _MC[(s, p)]
    m = 0
    k = 1
    while k <= p + 1:  # e_k >= k so e_k > p for k > p
        if e_val(k, s) <= p:
            m += 1
        k += 1
    _MC[(s, p)] = m
    return m


def cdigits(K, s, a, j, P):
    """Digits L_0..L_{P-1} of c = 4^a j u*."""
    c = pow(4, a, 3 ** P) * j % 3 ** P * ustar(P) % 3 ** P
    out = []
    for _ in range(P):
        out.append(c % 3)
        c //= 3
    return out


def analyse(K, s, a, j, P, direct=False):
    """Full row analysis of one chart at precision P (positions 0..P-1)."""
    A = series(K, s, a, j, P)
    M = 3 ** P
    E = sum(A) % M
    ok_sum = (E == pow(4, K, M))
    Delta, gamma, digit = carry_stream(A, P, direct)
    orc = oracle_digits(K, P)
    ok_digits = (digit == orc)
    b0 = b0_recurrence(gamma, Delta)
    # m_p
    m = [mcount(s, p) for p in range(P + 1)]
    bound_ok = all(gamma[p] <= (m[p] - 1 if m[p] >= 1 else 0) for p in range(P + 1))
    # first nonzero gamma (first carry enters position fcar; generated inside fcar-1)
    fcar = next((p for p in range(P + 1) if gamma[p] != 0), None)
    # g_p = gamma_{p+1} - floor(gamma_p/3): first nonzero
    g_first = next((p for p in range(P) if gamma[p + 1] - gamma[p] // 3 != 0), None)
    first2 = next((p for p in range(P) if digit[p] == 2), None)
    return dict(A=A, E=E, ok_sum=ok_sum, ok_digits=ok_digits, b0=b0, Delta=Delta, gamma=gamma,
                digit=digit, m=m, bound_ok=bound_ok, fcar=fcar, g_first=g_first, first2=first2)

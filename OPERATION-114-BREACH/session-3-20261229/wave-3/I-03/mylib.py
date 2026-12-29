"""I-03 independent library (written from scratch; no A-SOCK code imported).
Exact integer arithmetic only.  Digits LSB-indexed: d_p(x) = (x // 3^p) % 3."""

import random


def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


_V3F = [0]


def v3fact(k):
    """v_3(k!) cached."""
    while len(_V3F) <= k:
        i = len(_V3F)
        _V3F.append(_V3F[i - 1] + v3(i))
    return _V3F[k]


def ustar_limit(N, t=None):
    """u* mod 3^N via the independent reference  lim_t (4^(3^t)-1)/3^(t+1), stable for t >= N+3."""
    if t is None:
        t = N + 3
    M = 3 ** N
    num = (pow(4, 3 ** t, M * 3 ** (t + 1)) - 1) // 3 ** (t + 1)
    return num % M


def ustar_series(N):
    """u* mod 3^N via log(1+3)/3 with an exhaustive scan (k - v_3(k) <= N; for k > 3(N+1)/2 the
    bound v_3(k) <= k/3 gives k - v_3(k) >= 2k/3 > N)."""
    M = 3 ** (N + 1)
    acc = 0
    kmax = (3 * (N + 1)) // 2 + 3
    for k in range(1, kmax + 1):
        e = v3(k)
        if k - e <= N:
            term = pow(3, k - e, M) * pow(k // 3 ** e, -1, M) % M
            acc = (acc + term) if k % 2 == 1 else (acc - term)
    return acc % M // 3


def digits(x, n):
    return [(x // 3 ** p) % 3 for p in range(n)]


def oracle_digits(K, lim):
    return digits(pow(4, K, 3 ** lim), lim)


def first2(K, lim):
    d = oracle_digits(K, lim)
    return d.index(2) if 2 in d else None


def Amax(s):
    a = 0
    while 4 ** (a + 1) < 3 ** (s + 1):
        a += 1
    return a


def decomps(K):
    """All admissible decompositions (s, a, j): s>=1, a = K mod 3^s <= A(s), j = (K-a)/3^s, 3 !| j."""
    out = []
    s = 1
    while 3 ** s <= K:
        a = K % 3 ** s
        j = (K - a) // 3 ** s
        if j % 3 != 0 and a <= Amax(s):
            out.append((s, a, j))
        s += 1
    return out


def vk(k, n):
    return (k - 1) * n - v3fact(k)


def min_v(r, n):
    """m_r = min_{k>r} v_k and E_r = {k>r : v_k = m_r}."""
    m = vk(r + 1, n)
    k = r + 2
    while (2 * (k - 1) * (2 * n - 1)) <= 4 * m:  # v_k >= (k-1)(n-1/2) > m  beyond
        if vk(k, n) < m:
            m = vk(k, n)
        k += 1
    E = [q for q in range(r + 1, k) if vk(q, n) == m]
    return m, E


def predict(a, s, j, r, U, M):
    """P_r = 4^a * sum_{k<=r} W^k/k! mod M, W = 3^(s+1) j u*;  U = u* mod 3^Nbig (Nbig >= log3 M)."""
    n = s + 1
    z = (j % M) * (U % M) % M                      # c' = j u*
    fa = pow(4, a, M)
    P = fa
    zk = 1
    for k in range(1, r + 1):
        zk = zk * z % M
        u = 1                                       # u_k = k!/3^v3(k!)
        for i in range(2, k + 1):
            while i % 3 == 0:
                i //= 3
            u *= i
        P = (P + fa * pow(3, k * n - v3fact(k), M) % M * zk % M * pow(u % M, -1, M)) % M
    return P


def delta_k(k, j, M=3):
    """delta_k = j^k u_k^{-1} mod 3, u_k = k!/3^v3(k!)."""
    u = 1
    for i in range(2, k + 1):
        while i % 3 == 0:
            i //= 3
        u *= i
    return pow(j % 3, k, 3) * pow(u % 3, -1, 3) % 3

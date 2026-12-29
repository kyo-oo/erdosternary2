#!/usr/bin/env python3
"""A-SOCK core: order-r sockets for 4^K with K = a + 3^s j.

Digit convention: d_p(x) = (x // 3^p) % 3, LSB indexed.
u* := log(4)/3 in Z_3, log(1+3) = sum_{k>=1} (-1)^(k+1) 3^k / k.

Order-r prediction for a decomposition (a, s, j), n := s+1, W := 3^n * j * u*:
    P_r := 4^a * sum_{k=0}^{r} W^k / k!   (in Z/3^N)
Validity range (Theorem VR): digits of P_r at positions 0 .. N_r(s)-1 equal those of 4^K, where
    N_r(s) := (r+1)(s+1) - v_3((r+1)!)          (= n + v_{r+1}, v_{r+1} = r n - v_3((r+1)!)).
P_r is wrong at position N_r(s) for every decomposition (sharpness).
"""
import sys


def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def make_v3fact(kmax):
    f = [0] * (kmax + 1)
    for k in range(1, kmax + 1):
        f[k] = f[k - 1] + v3(k)
    return f


V3F = make_v3fact(600)          # V3F[k] = v_3(k!)


def Nval(r, s):
    """Number of valid positions (0..N_r(s)-1) of the order-r prediction for parameter s,
    N_r(s) = n + v_{r+1} with n = s+1, v_k = (k-1)n - v_3(k!).  Valid whenever v is non-decreasing after r+1
    (always true for r <= floor((3^(n+1)-1)(n-1/2)/n); see Nval_exact for the always-valid version)."""
    return (r + 1) * (s + 1) - V3F[r + 1]


def vk(k, n):
    return (k - 1) * n - V3F[k]


def Nval_exact(r, s):
    """Always-valid number of valid positions: n + min_{k>r} v_k  (the tail's valuation may dip below v_{r+1}
    only when r is close to 3^(n+1))."""
    n = s + 1
    bound = vk(r + 1, n)
    m = bound
    k = r + 2
    while (k - 1) * (2 * n - 1) <= 2 * bound:          # v_k >= (k-1)(n-1/2) > bound beyond this
        m = min(m, vk(k, n))
        k += 1
    return n + m


def entering_set(r, n):
    """E_r = {k > r : v_k = m_r}, m_r = min_{k>r} v_k (the terms entering at the first non-valid row)."""
    m = vk(r + 1, n)
    k = r + 1
    while (k - 1) * (2 * n - 1) <= 2 * m + 2 * n:   # v_k >= (k-1)(n-1/2) > m + n beyond this; generous bound
        if vk(k, n) < m:
            m = vk(k, n)
        k += 1
    E = []
    k = r + 1
    while (k - 1) * (2 * n - 1) <= 2 * m + 2 * n:
        if vk(k, n) == m:
            E.append(k)
        k += 1
    return m, E


def ustar_pinned(N):
    """Verbatim logic of scripts/audit_intelligence.py::ustar_mod (the campaign's pinned version)."""
    M = 3 ** (N + 1)
    log4 = 0
    k = 1
    while True:
        e, kp = 0, k
        while kp % 3 == 0:
            e += 1
            kp //= 3
        if k - e >= N + 1:
            break
        term = pow(3, k - e, M) * pow(kp, -1, M) % M
        log4 = (log4 + term) if k % 2 == 1 else (log4 - term)
        k += 1
    return (log4 % M) // 3


def ustar_robust(N):
    """u* mod 3^N. Includes every term with k - v_3(k) <= N.
    For k >= 3, v_3(k) <= log_3 k <= k/3, so k - v_3(k) >= 2k/3 > N for k > 3(N+1)/2: the loop is exhaustive."""
    M = 3 ** (N + 1)
    log4 = 0
    kmax = (3 * (N + 1)) // 2 + 2
    for k in range(1, kmax + 1):
        e, kp = 0, k
        while kp % 3 == 0:
            e += 1
            kp //= 3
        if k - e <= N:
            term = pow(3, k - e, M) * pow(kp, -1, M) % M
            log4 = (log4 + term) if k % 2 == 1 else (log4 - term)
    return (log4 % M) // 3


def digits_low(x, n):
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def oracle_digits(K, lim):
    """d_p(4^K) for p < lim (exact)."""
    x = pow(4, K, 3 ** lim)
    return digits_low(x, lim)


def first_two(K, lim):
    d = oracle_digits(K, lim)
    return d.index(2) if 2 in d else None


def Amax(s):
    """max a >= 0 with 4^a < 3^(s+1)."""
    a = 0
    while 4 ** (a + 1) < 3 ** (s + 1):
        a += 1
    return a


AMAX = [Amax(s) for s in range(0, 260)]


def decomp(K):
    """Admissible decompositions (s, a, j) of K: s >= 1, 3^s <= K, a = K mod 3^s <= A(s), j = (K-a)/3^s with 3 !| j."""
    out = []
    s = 1
    p3 = 3
    while p3 <= K:
        a = K % p3
        j = (K - a) // p3
        if j % 3 != 0 and a <= AMAX[s]:
            out.append((s, a, j))
        s += 1
        p3 *= 3
    return out


def uk_inv(k, M):
    """Inverse mod M of u_k = k! / 3^v_3(k!)."""
    uk = 1
    for i in range(2, k + 1):
        m = i
        while m % 3 == 0:
            m //= 3
        uk *= m
    return pow(uk, -1, M)


def predict(a, s, j, r, U, extra=0):
    """P_r mod 3^(N_r(s)+extra) and N_r(s).  U = u* mod 3^Nbig with Nbig >= N_r(s)+extra.
    (extra >= 1 exposes the digit at position N_r(s), where the prediction is wrong -- sharpness.)"""
    n = s + 1
    Nr = Nval(r, s)
    M = 3 ** (Nr + extra)
    z = (j % M) * (U % M) % M
    fa = (4 ** a) % M
    P = fa
    zk = 1
    for k in range(1, r + 1):
        zk = zk * z % M
        term = pow(3, k * n - V3F[k], M) * zk % M * uk_inv(k, M) % M * fa % M
        P = (P + term) % M
    return P, Nr


def rK_direct(K, U, rmax=80):
    """Least r such that some admissible decomposition's order-r prediction has a digit 2 in its validity range.
    Returns (rK or None, detail list of (s, a, j, r_s, pos_s))."""
    best = None
    detail = []
    for (s, a, j) in decomp(K):
        rs = None
        pos = None
        for r in range(1, rmax + 1):
            P, Nr = predict(a, s, j, r, U)
            d = digits_low(P, Nr)
            if 2 in d:
                rs = r
                pos = d.index(2)
                break
        detail.append((s, a, j, rs, pos))
        if rs is not None and (best is None or rs < best):
            best = rs
    return best, detail


def rK_fast(K, f2, rmax=200):
    """Same quantity from the oracle: f2 = first2(4^K).  r_s = min{r : Nval_exact(r,s) > f2}; uses Theorem VR (exactness)."""
    best = None
    for (s, a, j) in decomp(K):
        for r in range(1, rmax + 1):
            if Nval_exact(r, s) > f2:
                if best is None or r < best:
                    best = r
                break
    return best


if __name__ == "__main__":
    for N in (12, 24, 60):
        print(N, digits_low(ustar_pinned(N), N)[:12] == digits_low(ustar_robust(N), N)[:12])

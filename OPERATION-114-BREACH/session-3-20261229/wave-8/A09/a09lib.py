#!/usr/bin/env python3
"""A09 library -- physical carry reconstruction of 4^K from the exponential series.

All arithmetic is exact integer arithmetic modulo 3^P.
Chart: K = a + 3^s j, a = K mod 3^s, 3 !| j, 4^a < 3^(s+1), s >= 1.
Series: 4^K = 4^a exp(W) = sum_{k>=0} A_k,  A_k := 4^a W^k / k!,  W = 3^(s+1) j u*.
Rows: row r = physical position s+1+r.
"""
import sys
import os
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts')
from audit_intelligence import ustar_mod  # PINNED implementation of u* = log(4)/3

SEAT = os.path.dirname(os.path.abspath(__file__))


def v3fact(k):
    """v_3(k!) = sum_{i>=1} floor(k / 3^i) = (k - s_3(k)) / 2."""
    v = 0
    q = 3
    while q <= k:
        v += k // q
        q *= 3
    return v


def val(k, s):
    """v_3(A_k) = v_3(T_k) = k(s+1) - v_3(k!)  (4^a is a unit)."""
    return k * (s + 1) - v3fact(k)


def Ktrunc(P, s):
    """STOPPING RULE: K(P) := floor((2P-1)/(2s+1)).
    Theorem (proved in report): for every k > K(P), k(s+1) - v_3(k!) >= P, hence A_k = 0 mod 3^P."""
    return (2 * P - 1) // (2 * s + 1)


def sharp_trunc(P, s):
    """Smallest n such that val(k,s) >= P for ALL k > n (computed by exhaustive scan past the safe bound)."""
    n = Ktrunc(P, s)
    # every k > n already satisfies the bound; scan k <= n for the last violating k
    last = -1
    for k in range(0, n + 1):
        if val(k, s) < P:
            last = k
    return last


def entry_row(k, s):
    """Row at which the term of order k first acts: (k-1)(s+1) - v_3(k!)."""
    return (k - 1) * (s + 1) - v3fact(k)


def charts(Kmax):
    """All admissible charts (K, s, a, j), K <= Kmax, s >= 1."""
    out = []
    for K in range(3, Kmax + 1):
        s = 1
        while 3 ** s <= K:
            a = K % 3 ** s
            j = K // 3 ** s
            if j % 3 != 0 and 4 ** a < 3 ** (s + 1):
                out.append((K, s, a, j))
            s += 1
    return out


def terms(s, a, j, P):
    """A_k = 4^a W^k / k! mod 3^P for k = 0..K(P,s), as integers in [0, 3^P).
    W^k/k! = 3^(k(s+1) - v_3(k!)) * u^k * (k!/3^v_3(k!))^{-1} with u := j u* (a unit)."""
    M = 3 ** P
    n = Ktrunc(P, s)
    u = (j % M) * ustar_mod(P) % M
    fa = pow(4, a, M)
    A = []
    kp = 1  # k!/3^v3(k!)
    for k in range(n + 1):
        if k >= 2:
            kp = kp * k
            while kp % 3 == 0:
                kp //= 3
        v = v3fact(k)
        e = k * (s + 1) - v
        if e >= P:
            A.append(0)
            continue
        A.append(pow(3, e, M) * pow(u, k, M) % M * pow(kp, -1, M) % M * fa % M)
    return A


def E_of(A, n, P):
    """E_n = 4^a sum_{k<=n} T_k mod 3^P."""
    return sum(A[:n + 1]) % 3 ** P


def carry_stream(A, P):
    """Multioperand carries of the series at physical positions 0..P-1.
    gamma[p] = carry INTO position p = floor( sum_k (A_k mod 3^p) / 3^p ),  gamma[0] = 0  (size P+1)
    delta[p] = sum_k d_p(A_k)                (operand digits at position p)
    gen[p]  = gamma[p+1] - floor(gamma[p]/3) (carry generated inside position p)
    dg[p]   = (gamma[p] + delta[p]) % 3      (= digit p of E_n)"""
    gamma = [0] * (P + 1)
    delta = [0] * P
    gen = [0] * P
    dg = [0] * P
    g = 0
    q = 1
    for p in range(P):
        d = 0
        for x in A:
            d += (x // q) % 3
        delta[p] = d
        gn = (g + d) // 3
        gen[p] = gn - g // 3
        dg[p] = (g + d) % 3
        gamma[p + 1] = gn
        g = gn
        q *= 3
    return gamma, delta, gen, dg


def oracle(K, p):
    """Fast exact oracle d_p(4^K)."""
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3


def first2_row(K, s, nrows):
    """Row r of the first digit 2 at position >= s+1 (rows 0..nrows-1 scanned); None if none."""
    for r in range(nrows):
        if oracle(K, s + 1 + r) == 2:
            return r
    return None


def active(kmax, s, r):
    """Number of terms of order >= 1 active at row r (entry row <= r)."""
    return sum(1 for k in range(1, kmax + 1) if entry_row(k, s) <= r)


def digits_low(x, n):
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out

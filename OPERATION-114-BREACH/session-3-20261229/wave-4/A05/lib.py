"""A05 core: digits of 4^K rows via truncated exponential, and the exact oracle.
Row i  == position s+1+i of 4^K.  c = 4^a * j * u* (mod 3^(n+1)).
4^K = 4^a + 4^a*(exp(W)-1), W = 3^(s+1)*c/4^a, so rows are digits of
   H(c) = sum_{k>=1} T_k,  T_k = 3^((s+1)(k-1) - v3(k!)) * c^k * inv( (k!/3^v3(k!)) * 4^(a(k-1)) ).
Term k first acts at row v_k = (k-1)(s+1) - v3(k!).
"""
import sys

P3 = [3 ** i for i in range(400)]


def ustar_mod(N):
    """u* = log(4)/3 mod 3^N -- verbatim copy of scripts/audit_intelligence.py (the pinned implementation)."""
    M = 3 ** (N + 1)
    log4 = 0
    T = N + 1
    for k in range(1, 2 * T + 1):
        e, kp = 0, k
        while kp % 3 == 0:
            e += 1
            kp //= 3
        if k - e < T:
            term = pow(3, k - e, M) * pow(kp, -1, M) % M
            log4 = (log4 + term) if k % 2 == 1 else (log4 - term)
    return (log4 % M) // 3


_U = {}


def ustar(N):
    if N not in _U:
        _U[N] = ustar_mod(N)
    return _U[N]


def v3(k):
    e = 0
    while k % 3 == 0:
        e += 1
        k //= 3
    return e


def c_mod(a, j, n):
    """c mod 3^n."""
    return 4 ** a * j * ustar(n) % P3[n]


def H_rows(a, s, c, n, r):
    """digits 0..n-1 of sum_{k=1..r} T_k(c).  Needs v_k < n for all k<=r that are included; terms with v_k>=n are dropped."""
    m = P3[n]
    H = c % m
    fact = 1
    for k in range(2, r + 1):
        fact *= k
        e = v3(fact)
        sh = (k - 1) * (s + 1) - e
        if sh >= n:
            continue   # v_k is NOT monotone in k: do not break (k=81 dips below k=80 for s=2)
        # T_k = 3^sh * c^k * inv((fact/3^e) * 4^(a(k-1)))  mod 3^(n-sh)
        mm = P3[n - sh]
        t = pow(c % mm, k, mm) * pow((fact // P3[e]) * pow(4, a * (k - 1), mm), -1, mm) % mm
        H = (H + t * P3[sh]) % m
    return [(H // P3[i]) % 3 for i in range(n)]


def rows_needed(s, maxrow):
    """smallest r such that all rows <= maxrow are covered by terms 1..r (v_{r+1} > maxrow)."""
    n = s + 1
    # v_k = (k-1)n - v3(k!) > k(n - 1/2) - n  (since v3(k!) < k/2); so all k > (maxrow+n)/(n-1/2) have v_k > maxrow
    return int((maxrow + n) / (n - 0.5)) + 1


def oracle_rows(a, s, j, n):
    """exact digits d_{s+1+i}(4^K), i<n, K = a + 3^s j."""
    K = a + P3[s] * j
    m = P3[s + 1 + n]
    x = pow(4, K, m) // P3[s + 1]
    return [(x // P3[i]) % 3 for i in range(n)]


def digits_low(x, n):
    return [(x // P3[i]) % 3 for i in range(n)]


def max_run(flags):
    """longest run of consecutive True in flags; returns (length, start)."""
    best, bs, cur, st = 0, -1, 0, 0
    for i, f in enumerate(flags):
        if f:
            if cur == 0:
                st = i
            cur += 1
            if cur > best:
                best, bs = cur, st
        else:
            cur = 0
    return best, bs

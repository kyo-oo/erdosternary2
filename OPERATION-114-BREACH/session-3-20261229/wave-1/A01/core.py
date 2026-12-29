"""A01 core machinery: exact 3-adic expansion of 4^K for K = a + 3^s j.
All decisions with python big ints only.

Notation (n = s+1):
  W  = 3^n * j * log(4) = 3^(n+1) * j * u*        (v_3(W) = n+1 ... see note)
  u* = log(4)/3  in Z_3, so log 4 = 3 u*, W = 3^n * j * 3 u* = 3^(n+1) j u*.
  4^K = 4^a * exp(W).
  H  := (4^K - 4^a) / 3^(n+1)  (in Z_3); digits of H at pos i = digit of 4^K at pos n+1+i... (see report)
"""
import sys


def ustar_mod(N):
    """u* = log(4)/3 in Z_3 mod 3^N  (copied verbatim in logic from audit_intelligence.py)."""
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


def v3(k):
    v = 0
    while k % 3 == 0:
        k //= 3
        v += 1
    return v


def digits_low(x, n):
    """low n ternary digits (LSB first) of integer x"""
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def H_series(a, s, j, N):
    """H = sum_{k>=1} 3^((k-1)(s+1)) * j^k u*^k / k! * 4^a  mod 3^N, exact truncation.
    Equivalently (4^K - 4^a)/3^(s+1) with K = a + 3^s j, computed WITHOUT exponentiation of 4^K.
    term k has valuation (k-1)(s+1) - v3(k!) in H-world; drop when >= N."""
    n = s + 1
    M = 3 ** N
    u = ustar_mod(N + n)          # u* known to enough precision (c^k needs N digits after shift)
    z = (j % M) * u % M            # z = j u* mod 3^N ... but z^k mod 3^(N) is not enough; use bigger modulus
    Mb = 3 ** (N + n)
    zb = (j % Mb) * ustar_mod(N + n) % Mb
    H = 0
    k = 1
    while (k - 1) * n - k // 2 < N:      # val >= (k-1)n - k/2 ; robust to non-monotone val
        kf = 1
        for t in range(2, k + 1):
            kf *= t
        v = v3(kf)
        val = (k - 1) * n - v
        if val < N:
            unit = kf // 3 ** v
            ck = pow(4, a, Mb) * pow(zb, k, Mb) % Mb      # 4^a * z^k  (NOT 4^(ak))
            term = pow(3, val, Mb) * ck % Mb * pow(unit, -1, Mb) % Mb
            H = (H + term) % Mb
        k += 1
    return H % M


def H_direct(a, s, j, N):
    """(4^K - 4^a)/3^(s+1) mod 3^N computed directly from 4^K (exact oracle)."""
    n = s + 1
    K = a + 3 ** s * j
    M = 3 ** (N + n)
    d = (pow(4, K, M) - 4 ** a) % M
    assert d % 3 ** n == 0
    return (d // 3 ** n) % 3 ** N


if __name__ == "__main__":
    print("u* digits:", digits_low(ustar_mod(12), 12))

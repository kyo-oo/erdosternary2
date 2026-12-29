#!/usr/bin/env python3
"""C-AMP core: u* = log(4)/3 in Z_3 (independent implementation), digit helpers,
D(n) = first position of a digit 2 in n*u* (3-adic), first2(K) = first 2 in 4^K."""
import sys

NMAX = 130                      # digits of u* we materialise
M3 = 3 ** NMAX


def log4_mod(N):
    """log(1+3) mod 3^N, from log(1+x) = sum_{k>=1} (-1)^(k+1) x^k / k in Z_3.
    Term k: (-1)^(k+1) 3^k / k; with k = 3^e k' this is (-1)^(k+1) 3^(k-e) inv(k')."""
    M = 3 ** N
    tot = 0
    k = 1
    while True:
        e, kp = 0, k
        while kp % 3 == 0:
            e += 1
            kp //= 3
        if k - e >= N:
            break
        term = pow(3, k - e, M) * pow(kp, -1, M) % M
        tot = (tot + term) if k % 2 == 1 else (tot - term)
        k += 1
    return tot % M


def exp3_mod(x, N):
    """exp(x) mod 3^N for x in 3 Z_3 given as an integer representative (x % 3^N).
    v_3(x^n/n!) >= n - v_3(n!) >= n - (n-1)/2 = (n+1)/2, so all terms with (n+1)/2 >= N vanish.
    NOTE: n - v_3(n!) is NOT monotone in n, so one must not stop at the first vanishing term."""
    M = 3 ** N
    tot, fact = 1, 1
    for n in range(1, 2 * N + 2):
        fact *= n
        f, e = fact, 0
        while f % 3 == 0:
            f //= 3
            e += 1
        term = pow(x, n, M * 3 ** e) // 3 ** e * pow(f, -1, M) % M
        tot = (tot + term) % M
    return tot


LOG4 = log4_mod(NMAX)           # log(4) mod 3^NMAX
U = (LOG4 // 3) % M3            # u* = log(4)/3 ; LOG4 is divisible by 3 exactly
assert LOG4 % 3 == 0 and (LOG4 // 3) % 3 == 1, "u* must be a unit, = 1 mod 3"


def digits_low(x, n):
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def d_int(x, p):
    return (x // 3 ** p) % 3


def first_two_int(x, limit):
    """least p < limit with d_p(x)=2, else None."""
    for p in range(limit):
        if x % 3 == 2:
            return p
        x //= 3
    return None


# lookup table for 13-digit limbs: position of first 2, or 13 if none
LIMB = 13
P = 3 ** LIMB
TAB = bytearray(P)
for v in range(P):
    x, pos = v, 0
    while pos < LIMB and x % 3 != 2:
        x //= 3
        pos += 1
    TAB[v] = pos


def first_two_int_fast(x):
    """first position of digit 2 in integer x, or None if none (x must be < 3^(NMAX))."""
    pos = 0
    while x:
        r = x % P
        t = TAB[r]
        if t < LIMB:
            return pos + t
        x //= P
        pos += LIMB
    return None


def D(n):
    """D(n) = least i with digit_i(n u*) = 2, or None if none below NMAX digits."""
    return first_two_int_fast(n * U % M3)


def first2(K, limit=200):
    """first position p with d_p(4^K) = 2 (searched below `limit`), else None."""
    return first_two_int(pow(4, K, 3 ** limit), limit)


def amax_of_s(s):
    """largest a with 4^a < 3^(s+1)  (equals floor((s+1)*log_3 4) since log_3 4 is irrational).
    Only a <= s can qualify, so this is cheap."""
    a = 0
    while 4 ** (a + 1) < 3 ** (s + 1):
        a += 1
    return a


_AMAX = {}


def admissible_decompositions(K):
    """all (s, a, j): K = a + 3^s j, s>=1, 3 !| j, a>=0, 4^a < 3^(s+1).
    Returns list sorted by s.  a = K mod 3^s (proved unique)."""
    out = []
    kk = K
    s = 0
    pow3 = 1
    a = 0                       # K mod 3^s
    while kk:
        dig = kk % 3            # digit of K at position s
        if s >= 1 and dig != 0:
            if s not in _AMAX:
                _AMAX[s] = amax_of_s(s)
            if a <= _AMAX[s]:
                out.append((s, a, (K - a) // pow3))
        kk //= 3
        s += 1
        pow3 *= 3
        a = K % pow3
    return out


if __name__ == "__main__":
    print("u* digits (LSB first):", digits_low(U, 24))
    # exp(3u*) = 4 check
    N = 60
    assert exp3_mod(3 * (U % 3 ** (N + 1)), N + 1) % 3 ** N == 4 % 3 ** N
    print("exp_3(3 u*) == 4 mod 3^60 :", True)
    # Theorem I re-verification on a random sample
    import random
    random.seed(114)
    ok = tot = 0
    for _ in range(2000):
        s = random.randint(1, 8)
        amax = 0
        while 4 ** (amax + 1) < 3 ** (s + 1):
            amax += 1
        a = random.randint(0, amax)
        j = random.randint(1, 3 ** 6)
        if j % 3 == 0:
            j += 1
        K = a + 3 ** s * j
        dig = digits_low(pow(4, K, 3 ** (2 * s + 3)), 2 * s + 3)
        c = 4 ** a * j * U % M3
        L = digits_low(c, s + 2)
        good = all(dig[s + 1 + i] == L[i] for i in range(s + 1))
        good2 = dig[2 * s + 2] == (L[s + 1] + 2) % 3
        ok += good and good2
        tot += 1
    print(f"Theorem I + quadratic edge on random sample: {ok}/{tot}")
    # campaign claims
    for n in (7, 679, 3495775, 94385925, 4545937830, 68728276381, 490246152316):
        print(f"D({n}) = {D(n)}")

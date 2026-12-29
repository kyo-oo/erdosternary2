#!/usr/bin/env python3
"""TASK 3c -- the c-form of the series and its isometry property (Theorem D), exact checks.
Y(c) := sum_{k>=1} 3^(r_k) c^k / (4^(a(k-1)) k'_k),  r_k = (k-1)(s+1) - v_3(k!),  k'_k = k!/3^v_3(k!).
Claim: 4^K = 4^a + 3^(s+1) Y(c) with c = 4^a j u*;  |Y(c)-Y(c')|_3 = |c-c'|_3."""
import os
import sys
import random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a09lib import *
from collections import Counter

out = []
random.seed(9)
Kmax = 5000
P = 60
M = 3 ** P
ch = charts(Kmax)

def Y_of_c(c, s, a, R):
    """Y(c) mod 3^R (row-indexed digits)."""
    MR = 3 ** R
    c %= MR
    fa_inv = pow(pow(4, a, MR), -1, MR)
    y = 0
    kp = 1
    k = 1
    while True:
        if k >= 2:
            kp *= k
            while kp % 3 == 0:
                kp //= 3
        rk = entry_row(k, s)
        if rk >= R:
            break
        coef = pow(3, rk, MR) * pow(fa_inv, k - 1, MR) % MR * pow(kp, -1, MR) % MR
        y = (y + coef * pow(c, k, MR)) % MR
        k += 1
    return y

# (1) c-form equals the series   (Y is known only modulo 3^(P-s-1) from E = 4^a + 3^(s+1) Y mod 3^P)
bad = 0
for (K, s, a, j) in random.sample(ch, 300):
    A = terms(s, a, j, P)
    E = E_of(A, len(A) - 1, P)
    R = P - s - 1
    Y_series = ((E - 4 ** a) % M) // 3 ** (s + 1)
    c = A[1] // 3 ** (s + 1)
    if Y_of_c(c, s, a, R) != Y_series:
        bad += 1
out.append("c-form Y(c) == (E - 4^a)/3^(s+1) mod 3^(60-s-1) on 300 random charts: %d mismatches" % bad)

# (2) isometry: v3(Y(c)-Y(c')) == v3(c-c') for random pairs (all c in Z/3^R, not only units)
bad = 0
tests = 0
for s, a in [(1, 0), (1, 1), (2, 1), (3, 2), (5, 4)]:
    R = 14
    MR = 3 ** R
    for _ in range(60):
        v = random.randrange(0, R)
        c = random.randrange(MR)
        cp = (c + random.randrange(1, 3) * 3 ** v) % MR
        d1 = (c - cp) % MR
        d2 = (Y_of_c(c, s, a, R) - Y_of_c(cp, s, a, R)) % MR
        tests += 1
        if d1 % 3 ** v != 0 or d2 % 3 ** v != 0 or d1 % 3 ** (v + 1) == 0 or d2 % 3 ** (v + 1) == 0:
            bad += 1
out.append("isometry |Y(c)-Y(c')|_3 = |c-c'|_3 on %d random pairs (s,a) in 5 cases, R=14: %d mismatches" % (tests, bad))

# (3) census: number of c mod 3^R with Y(c) quiet, split units / non-units
for (s, a) in [(1, 0), (1, 1), (2, 1), (3, 2)]:
    R = 9
    MR = 3 ** R
    tot = 0
    uni = 0
    for c in range(MR):
        y = Y_of_c(c, s, a, R)
        if 2 not in digits_low(y, R):
            tot += 1
            if c % 3:
                uni += 1
    out.append("s=%d a=%d R=%d: c mod 3^R with Y(c) quiet: %d (expect 2^R=%d); units among them: %d (expect 2^(R-1)=%d)" % (
        s, a, R, tot, 2 ** R, uni, 2 ** (R - 1)))

# (4) carry reconstruction identity: gamma_p == floor(sum_k A_k / 3^p) - sum_k floor(A_k/3^p)   (unreduced, exact)
#     and gamma_p == (c_p - sum_k floor(A_k/3^p)) mod 3^(P-p) whenever gamma_p < 3^(P-p)
bad = 0
bad_r = 0
tests_r = 0
for (K, s, a, j) in random.sample(ch, 200):
    A = terms(s, a, j, P)
    E = E_of(A, len(A) - 1, P)
    gamma, delta, gen, dg = carry_stream(A, P)
    S = sum(A)
    for p in range(P):
        if gamma[p] != S // 3 ** p - sum(x // 3 ** p for x in A):
            bad += 1
        if gamma[p] < 3 ** (P - p):
            tests_r += 1
            if gamma[p] != (E // 3 ** p - sum(x // 3 ** p for x in A)) % 3 ** (P - p):
                bad_r += 1
out.append("reconstruction: gamma_p = floor(sum A_k/3^p) - sum floor(A_k/3^p): %d mismatches / 12000; reduced form gamma_p=(c_p-sum floor(A_k/3^p)) mod 3^(60-p): %d mismatches / %d (tested where gamma_p < 3^(60-p))" % (bad, bad_r, tests_r))
with open(os.path.join(SEAT, 'task3c.txt'), 'w') as f:
    f.write("\n".join(out) + "\n")
print("\n".join(out))

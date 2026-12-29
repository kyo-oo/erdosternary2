#!/usr/bin/env python3
"""TASK 1 -- truncation theorem verification (exact integers)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a09lib import *
from collections import Counter

Kmax = 5000
P = 64
M = 3 ** P
ch = charts(Kmax)
out = []
out.append("charts K<=%d: %d  by s: %s" % (Kmax, len(ch), sorted(Counter(s for _, s, _, _ in ch).items())))

# --- (1) full-series identity 4^K = 4^a sum_{k<=K(P)} T_k mod 3^P, and oracle digits p<=30
full_ok = 0
digit_checks = 0
digit_bad = 0
partial_bad = Counter()   # smallest p where a too-short truncation n fails
for (K, s, a, j) in ch:
    A = terms(s, a, j, P)
    n = Ktrunc(P, s)
    # stopping rule: every k > K(P) (scanned far beyond) has valuation >= P
    for k in range(n + 1, 3 * n + 40):
        assert val(k, s) >= P, (s, P, k)
    E = E_of(A, n, P)
    if E == pow(4, K, M):
        full_ok += 1
    for p in range(31):
        digit_checks += 1
        if (E // 3 ** p) % 3 != oracle(K, p):
            digit_bad += 1
    # too-short truncations: n-1 should already be fine modulo 3^P? (no: the last term is needed only if val(n)<P)
    if val(n, s) < P:
        E2 = E_of(A, n - 1, P)
        if E2 != E:
            partial_bad[n] += 1
out.append("full P=%d-digit identity holds for %d / %d charts" % (P, full_ok, len(ch)))
out.append("oracle digit checks p=0..30: %d checks, %d mismatches" % (digit_checks, digit_bad))
out.append("charts where dropping term k=K(P) changes E mod 3^P (term k=K(P) is really needed): %d" % sum(partial_bad.values()))

# --- (2) sharp truncation vs safe bound, per (s, P); and the failure of the naive 'stop at first val>=P' rule
rows = []
for s in range(1, 9):
    for Pt in range(1, 65):
        n = Ktrunc(Pt, s)
        sh = sharp_trunc(Pt, s)
        # naive: first k with val >= P
        k = 0
        while val(k, s) < Pt:
            k += 1
        naive = k
        # does some k > naive still have val < P ?
        later = [kk for kk in range(naive + 1, n + 1) if val(kk, s) < Pt]
        rows.append((s, Pt, n, sh, naive, len(later)))
out.append("s  P   K(P)  sharp  naive  #later-terms-missed-by-naive")
for r in rows:
    if r[5] > 0 and r[0] <= 3:
        out.append("%d %3d %5d %6d %6d %6d" % r)
fails = sum(1 for r in rows if r[5] > 0)
out.append("naive rule fails in %d / %d (s,P) pairs" % (fails, len(rows)))
out.append("all rows sharp <= K(P): %s" % all(r[3] <= r[2] for r in rows))

# --- (3) independent cross-check of the term computation: direct W^k / k! with extra precision
import random
random.seed(114)
bad_direct = 0
for (K, s, a, j) in random.sample(ch, 40):
    PP = P + 30
    MM = 3 ** PP
    W = 3 ** (s + 1) * (j % MM) * ustar_mod(PP) % MM
    A = terms(s, a, j, P)
    for k in range(0, Ktrunc(P, s) + 1):
        v = v3fact(k)
        kp = 1
        for i in range(2, k + 1):
            kp *= i
        kp //= 3 ** v
        direct = pow(W, k, MM) // 3 ** v  # exact: W^k mod 3^PP is divisible by 3^(k(s+1)) >= 3^v (k(s+1)<PP here)
        direct = direct * pow(kp, -1, MM) % MM * pow(4, a, MM) % MM
        if direct % M != A[k]:
            bad_direct += 1
out.append("direct-method cross-check on 40 random charts, all k<=K(P): %d mismatches" % bad_direct)

with open(os.path.join(SEAT, 'task1.txt'), 'w') as f:
    f.write("\n".join(out) + "\n")
print("\n".join(out[:40]))

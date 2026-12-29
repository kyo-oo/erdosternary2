#!/usr/bin/env python3
"""Attack OMEGA checks.
(A) Route A (3-adic socket): for (a,j) with D(4^a j)=d<∞, verify that for all s>=max(d,1) (4^a<3^(s+1))
    the number 4^(a+3^s j) has digit 2 at position s+1+d  (so it is not quiet): finite range.
(B) D(4^a j) for a<=A, j<=J: all finite? max?
(C) Archimedean side: leading ternary digit of 4^(3^s j) governed by {3^s j alpha}, alpha=log_3 4:
    empirical frequency of leading digit 2 over s<=S  vs 1-log_3(2) = 0.36907 (equidistribution heuristic);
    min_s {3^s j alpha} (distance to the 'quiet top' region [0,log_3 2)).
(D) Finite evidence for U(a,j): top M digits of 4^(a+3^s j) contain a 2 for a<=A2, j<=J2, s<=S2.
(E) The equivalence  Quiet(4^K) <=> {K alpha} in T, with T = {x: 3^x has ternary digits in {0,1}},
    spot-checked against direct computation for small K."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core
from mpmath import mp

mp.prec = 700
alpha = mp.log(4) / mp.log(3)
log3_2 = mp.log(2) / mp.log(3)
print("alpha = log_3 4 =", mp.nstr(alpha, 40))
print("1 - log_3 2 =", mp.nstr(1 - log3_2, 20))

# ---------- (B) ----------
A, J = 12, 200
mx, arg, none = 0, None, []
for a in range(A + 1):
    for j in range(1, J + 1):
        d = core.D(4 ** a * j)
        if d is None:
            none.append((a, j))
        elif d > mx:
            mx, arg = d, (a, j)
print(f"(B) D(4^a j) for a<={A}, j<={J}: all finite? {not none}; max D = {mx} at (a,j)={arg}")

# ---------- (A) ----------
pairs = [(0, 1), (0, 7), (1, 1), (2, 3), (4, 5), (6, 679), (12, 97)]
SMAX_A = 15
okA = totA = okA_first = totA_first = 0
for (a, j) in pairs:
    d = core.D(4 ** a * j)
    for s in range(max(d, 1), SMAX_A + 1):
        if 4 ** a >= 3 ** (s + 1):
            continue
        K = a + 3 ** s * j
        x = pow(4, K, 3 ** (s + d + 2))
        totA += 1
        okA += core.d_int(x, s + 1 + d) == 2
        if core.first_two_int(4 ** a, s + 1) is None:       # 4^a quiet: the socket 2 must be the FIRST 2
            totA_first += 1
            okA_first += core.first_two_int(x, s + d + 2) == s + 1 + d
print(f"(A) Route A: digit 2 at position s+1+D(4^a j): {okA}/{totA} cases (pairs {pairs}, s in [D,15]); "
      f"and it is the first 2 whenever 4^a is quiet: {okA_first}/{totA_first}")

# ---------- (C) ----------
S = 400
for j in (1, 2, 5, 7, 11):
    n2 = 0
    mn = mp.mpf(1)
    for s in range(0, S + 1):
        x = mp.frac(3 ** s * j * alpha)
        if x >= log3_2:
            n2 += 1
        mn = min(mn, x)
    print(f"(C) j={j}: fraction of s<= {S} with leading digit 2 = {n2/(S+1):.4f} (heuristic {float(1-log3_2):.4f}); "
          f"min {{3^s j alpha}} = {mp.nstr(mn, 6)}")

# ---------- (D) ----------
A2, J2, S2, M = 12, 30, 30, 60
bad = 0; cnt = 0
for a in range(A2 + 1):
    for j in range(1, J2 + 1):
        for s in range(1, S2 + 1):
            K = a + 3 ** s * j
            x = mp.frac(mp.mpf(K) * alpha)          # K alpha mod 1 ; needs alpha precise to 3^-M / K
            y = 3 ** x                               # mantissa in [1,3)
            found = False
            for _ in range(M):
                d = int(y)
                if d == 2:
                    found = True
                    break
                y = 3 * (y - d)
            cnt += 1
            if not found:
                bad += 1
print(f"(D) top {M} ternary digits of 4^(a+3^s j) contain a 2: {cnt-bad}/{cnt} "
      f"(a<={A2}, j<={J2}, s<={S2}); failures {bad}")

# ---------- (E) ----------
def in_T(x, M):
    y = 3 ** x
    for _ in range(M):
        d = int(y)
        if d == 2:
            return False
        y = 3 * (y - d)
    return True
okE = 0; nE = 0
for K in list(range(0, 40)) + [12729, 79570, 124984]:
    x = mp.frac(mp.mpf(K) * alpha)
    n_digits = int(mp.floor(mp.mpf(K) * alpha)) + 1
    t = in_T(x, n_digits + 2)
    q = core.first2(K, n_digits + 2) is None
    okE += (t == q); nE += 1
print(f"(E) Quiet(4^K) <=> {{K alpha}} in T  (checked to all digits): {okE}/{nE}")

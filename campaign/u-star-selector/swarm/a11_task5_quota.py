#!/usr/bin/env python3
"""A11 TASK 5 (v2) — MIRROR QUOTA LAW, corrected identity.
For 0 < m < 3^L, n = 3^L - m (mirror), the mirror shares rows 0..L with 4^m, and row L+1 = digit-1:
  (i) SHARED DEATH:  if 4^m has a 2 at row r <= L (rho_pos(m) = r <= L), then rho_neg(n) = r (mirror dies WITH m);
 (ii) OFFSET DEATH:  if 4^m clean through L and digit_{L+1}(4^m) = 0, then rho_neg(n) = L+1;
(iii) DEEP MIRROR:   if 4^m clean through L and digit_{L+1}(4^m) != 0, then rho_neg(n) > L+1 (deep).
I15's quota (deep <=> digit_{L+1} != 0) is the shadow case of (ii)/(iii)."""
import sys
sys.path.insert(0, '/home/z/my-project/swarm')
from a11_lib import *
P = [3**i for i in range(3800)]
from statistics import mean

def rho_neg_x(n, K):
    e = (P[K-1] - n) % P[K-1]
    return fd(pow(4, e, P[K]), K)

print("="*104)
print("Q1. FULL MIRROR GRIDS m = 5..60, ALL scales L (3^L > m), window L+34 — laws (i)/(ii)/(iii)")
bad = {"i": 0, "ii": 0, "iii": 0}
n_cases = n_shared = n_off = n_deep = 0
deltas = []
for m in range(5, 61):
    rp = fd(pow(4, m, P[90]), 90)          # death row of 4^m (window 90)
    for L in range(0, 85):
        if P[L] <= m: continue
        n = P[L] - m
        r = rho_neg_x(n, L + 34)
        if r == -1: r = 10**9
        d = (pow(4, m, P[L+2]) // P[L+1]) % 3
        n_cases += 1
        if rp != -1 and rp <= L:            # m itself dies within the shared prefix
            n_shared += 1
            if r != rp: bad["i"] += 1
        elif d == 0:
            n_off += 1
            if r != L + 1: bad["ii"] += 1
        else:
            n_deep += 1
            if r <= L + 1: bad["iii"] += 1
            else: deltas.append(r - (L+1))
print(f"  cases {n_cases}: shared-death {n_shared} (fails {bad['i']}), "
      f"offset-death {n_off} (fails {bad['ii']}), deep {n_deep} (fails {bad['iii']})")
print(f"  deep extra depth: max {max(deltas)}, mean {mean(deltas):.2f}")

print("Q2. BOUNDED: m = 5..3000, L = 2..12 (mirrors < 3^12), window 46")
bad2 = 0; n2 = 0
for m in range(5, 3001):
    rp = fd(pow(4, m, P[16]), 16)
    for L in range(2, 13):
        if P[L] <= m: continue
        r = rho_neg_x(P[L] - m, 46)
        if r == -1: r = 10**9
        d = (pow(4, m, P[L+2]) // P[L+1]) % 3
        n2 += 1
        if rp != -1 and rp <= L:
            if r != rp: bad2 += 1
        elif d == 0:
            if r != L + 1: bad2 += 1
        else:
            if r <= L + 1: bad2 += 1
print(f"  cases {n2}  fails {bad2}")

print("="*104)
print("Q3. BUDGET (full scale range): C(m) = #deep mirrors = #nonzero rows of 4^m at valid scales")
C = {}; D1 = {}
for m in range(0, 3001):
    cap = int(1.26 * m) + 8
    lo = 0
    while P[lo] <= m: lo += 1
    dg = digits3(pow(4, m, P[cap]), cap)
    C[m] = sum(1 for L in range(lo, cap - 1) if dg[L+1] != 0)
    D1[m] = sum(1 for L in range(lo, cap - 1) if dg[L+1] == 1)
print(f"  C(0), C(1), C(4) = {C[0]}, {C[1]}, {C[4]}   (paid: budget 1, only 4 spends it — on n=77)")
mn = min(C[m] for m in range(5, 3001))
print(f"  min C over [5,3000] = {mn} (at m = {[m for m in range(5,3001) if C[m]==mn][:6]});  "
      f"#{{m>=5: C<=1}} = {sum(1 for m in range(5,3001) if C[m] <= 1)}")
print(f"  mean C/m = {mean(C[m]/m for m in range(5,3001)):.3f} (all nonzero rows); "
      f"mean D1/m = {mean(D1[m]/m for m in range(5,3001)):.3f} (digit-1 rows; I15 shadow figure 0.63)")
print(f"  BUDGET LAW 'C(m) >= 2 exactly when m >= 5': "
      f"{all(C[m] >= 2 for m in range(5,3001)) and max(C[0],C[1],C[4]) <= 1}")

print("="*104)
print("Q4. PRECISION PROBE m=4, L=4 (n=77): mirror rows beyond L+1 are lambda_L-driven, not 4^m's")
mir = digits3(pow(pow(4, 77, P[20]), -1, P[20]), 16)
print("  4^4=256 rows 6..15 :", digits3(256,16)[6:], " (all 0)")
print("  4^-77 rows 6..15   :", mir[6:], " -> first divergence from 256 at row",
      next(r for r in range(6,16) if mir[r] != 0))
lam4 = (pow(4, P[4], P[15]) - 1) // P[5]
print("  rows 5..9 of 4^-77 == digits of (-256*lambda_4 mod 3^5) [first-order correction]:",
      mir[5:10] == digits3((-256*lam4) % P[5], 5))

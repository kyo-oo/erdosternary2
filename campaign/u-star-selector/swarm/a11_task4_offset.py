#!/usr/bin/env python3
"""A11 TASK 4 — OFFSET-1 law: digit_{L+1}(4^(m-3^L)) = digit_{L+1}(4^m) - 1 (mod 3), 0 < m < 3^L.
10^4 random (m, L) + all edge cases. THREE methods for 4^(m-3^L) mod 3^(L+2):
  (A) pow-inverse:  4^m * inv(4^(3^L))
  (B) positive-exponent rep: exponent (m - 3^L) mod ord = m - 3^L + 3^(L+1)
  (C) exact structural identity: 4^(m-3^L) ≡ 4^m - 3^(L+1)  (mod 3^(L+2))  [stronger: full residue]
Also verifies shared prefix (shadow_mirror_prefix): rows 0..L of 4^-(3^L-m) equal rows 0..L of 4^m."""
import sys, random
sys.path.insert(0, '/home/z/my-project/swarm')
from a11_lib import *

random.seed(406)
cases = []
# random 10^4
for _ in range(10**4):
    L = random.randrange(1, 21)
    m = random.randrange(1, P[L])
    cases.append((m, L))
# edge cases: m=1, m=4, m=3^L-1, m near 3^L, small L full sweep
for L in range(1, 13):
    cases += [(1, L), (4, L), (P[L]-1, L), (P[L]-2, L), (2, L), (P[L]//2, L)]
for L in (1, 2, 3):
    for m in range(1, P[L]):
        cases.append((m, L))

bad_off = bad_pre = bad_res = bad_meth = 0
for m, L in cases:
    K = L + 2
    M = P[K]
    A = pow(4, m, M) * pow(pow(4, P[L], M), -1, M) % M      # method A
    e = m - P[L] + P[L+1]                                    # method B (positive exponent)
    B = pow(4, e, M)
    C = (pow(4, m, M) - P[L+1]) % M                          # method C (structural identity)
    if not (A == B == C): bad_meth += 1
    if A != C: bad_res += 1
    dpos = (pow(4, m, M) // P[L+1]) % 3                      # digit_{L+1}(4^m)
    dmir = (A // P[L+1]) % 3                                 # digit_{L+1}(4^(m-3^L))
    if dmir != (dpos - 1) % 3: bad_off += 1
    # shared prefix rows 0..L: mirror value (negative side) vs 4^m
    n_mir = P[L] - m                                        # the mirror integer 3^L - m
    X = pow(pow(4, n_mir, P[L+1]), -1, P[L+1])               # 4^-(3^L-m) mod 3^(L+1), independent inverse
    if A % P[L+1] != X: bad_pre += 1                         # rows 0..L of A == rows of X
    if X != pow(4, m, P[L+1]): bad_pre += 1                  # and == rows 0..L of 4^m  (prefix)

n = len(cases)
print(f"cases: {n} (10^4 random L∈[1,20] + edges + full sweeps L≤3)")
print(f"  three methods (pow-inv | positive-exp | structural 4^m - 3^(L+1)) agree: {bad_meth == 0}")
print(f"  EXACT residue identity 4^(m-3^L) ≡ 4^m - 3^(L+1) (mod 3^(L+2)): {bad_res == 0}")
print(f"  offset-1 digit law digit_(L+1)(4^(m-3^L)) = digit_(L+1)(4^m) - 1 (mod 3): {bad_off == 0}  (fails: {bad_off})")
print(f"  shared prefix rows 0..L (4^-(3^L-m) ≡ 4^m mod 3^(L+1)): {bad_pre == 0}  (fails: {bad_pre})")
# distribution of dpos across cases (which digit classes exercised)
from collections import Counter
cnt = Counter((pow(4, m, P[L+2]) // P[L+1]) % 3 for m, L in cases)
print("  digit_(L+1)(4^m) class coverage {0,1,2}:", dict(cnt))

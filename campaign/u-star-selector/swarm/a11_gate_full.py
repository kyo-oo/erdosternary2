#!/usr/bin/env python3
"""A11 TASK 3 — GATE law, exhaustive BOTH directions, m = 1..10^7.
For m = 3^a * t (3∤t), verify on both chains simultaneously:
  x+ = 4^m  : rows 0..a clean (x+ ≡ 1 mod 3^(a+1)), row a+1 digit == t mod 3   (so t≡2 -> rho_pos = a+1, t≡1 -> survives)
  x- = 4^-m : rows 0..a clean, row a+1 digit == (3 - t) mod 3                  (so t≡1 -> rho_neg = a+1, t≡2 -> survives)
  => min(rho_pos, rho_neg) = v3(m) + 1 for EVERY m <= 10^7  (lane_gates_antisymmetric, exhaustive)
Integrity: pow spot checks on both chains + independent negExp cross-check."""
import sys, time
sys.path.insert(0, '/home/z/my-project/swarm')
from a11_lib import P

N = 10**7
M = P[40]
w = pow(4, -1, M)
xp = 1; xn = 1
fail_pos = []; fail_neg = []
t0 = time.time()
for m in range(1, N + 1):
    xp = xp * 4 % M
    xn = xn * w % M
    mm = m; a = 0
    while mm % 3 == 0:
        mm //= 3; a += 1
    t = mm % 3
    q = P[a+1]
    # positive: rows 0..a clean + row a+1 == t
    if (xp - 1) % q != 0 or (xp // q) % 3 != t:
        fail_pos.append(m)
    # negative: rows 0..a clean + row a+1 == (3-t)%3
    if (xn - 1) % q != 0 or (xn // q) % 3 != (3 - t) % 3:
        fail_neg.append(m)
    if m % 1000000 == 0:
        assert xp == pow(4, m, M) and xn == pow(w, m, M)
        assert xn == pow(4, (P[39] - m) % P[39], M)      # independent negExp rep
        print(f"  m={m/1e6:.0f}M ok  {time.time()-t0:.0f}s", flush=True)

print("pos-lane gate failures:", len(fail_pos), fail_pos[:10])
print("neg-lane gate failures:", len(fail_neg), fail_neg[:10])
print("VERDICT: min(rho_pos,rho_neg) = v3(m)+1 for ALL m <= 10^7:",
      not fail_pos and not fail_neg)
with open("/home/z/my-project/swarm/a11work/gate_full.txt", "w") as f:
    f.write(f"fail_pos={fail_pos}\nfail_neg={fail_neg}\nexhaustive N={N} both chains\n")

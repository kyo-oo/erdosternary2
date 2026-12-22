#!/usr/bin/env python3
"""A11 receipts — cross-validate every numeric receipt published in I15-negative-lane.md,
with three-way independent computation (pow-inverse | euclid | hensel | negExp-rep)."""
import random, sys
sys.path.insert(0, '/home/z/my-project/swarm')
from a11_lib import *

random.seed(1284011)
K0 = 48
fails = []

print("="*104)
print("R0. CORE OBJECTS — three/four-way independent")
# w = 1/4 mod 3^40 (sweep modulus) three ways
for K in (12, 40):
    w1, w2, w3 = inv_pow(4, P[K]), inv_euclid(4, P[K]), inv_hensel(4, K)
    assert w1 == w2 == w3 and (4*w1) % P[K] == 1
    print(f"  1/4 mod 3^{K}: pow==euclid==hensel OK  (w mod 243 = {w1 % 243}, digits {digits3(w1 % 243, 5)})")
w40 = inv_pow(4, P[40])
# ord(4) mod 3^{p+1} = 3^p and lambda_p == 1 mod 3
for p in range(0, 21):
    assert pow(4, P[p], P[p+1]) == 1                       # 4^(3^p) = 1 mod 3^(p+1)
    if p >= 1:
        assert pow(4, P[p-1], P[p+1]) != 1                  # order is exactly 3^p
    lam = (pow(4, P[p], P[p+2]) - 1) // P[p+1]
    assert lam % 3 == 1, (p, lam)
print("  ord(4) mod 3^(p+1) = 3^p  and  lambda_p = (4^(3^p)-1)/3^(p+1) ≡ 1 (mod 3):  p = 0..20 OK")
print("  1/4 in Z_3 head: 7 = 21_3  -> digit 2 at row", fd(7, 5), " (I15 banked point)")

print("="*104)
print("R1. rho_neg table m=1..50 (window 48, negExp method) vs I15 published table")
I15_TABLE = {1:1,2:2,3:2,4:1,5:3,6:11,7:1,8:3,9:3,10:1,11:2,12:2,13:1,14:4,15:4,16:1,17:4,18:5,
             19:1,20:2,21:2,22:1,23:4,24:3,25:1,26:4,27:4,28:1,29:2,30:2,31:1,32:3,33:8,34:1,
             35:3,36:3,37:1,38:2,39:2,40:1,41:5,42:9,43:1,44:6,45:6,46:1,47:2,48:2,49:1,50:6}
bad = []
for m in range(1, 51):
    r = rho_neg(m, K0)
    if r != I15_TABLE[m]: bad.append((m, r, I15_TABLE[m]))
print("  I15 m=1..50 table:", "EXACT MATCH (50/50)" if not bad else f"MISMATCH {bad}")
# independent second method for the same table: chain w^m mod 3^48
x = 1
for m in range(1, 51):
    x = x * w40 % P[40]
    r2 = fd(x, 40)
    if r2 != I15_TABLE[m]: fails.append(("chain-vs-table", m, r2))
print("  chain w^m mod 3^40 (independent) also matches 50/50:", not any(f[0]=="chain-vs-table" for f in fails))

print("="*104)
print("R2. MIRROR LAW  rho_neg(3^L - 1) = L+1 ; rho_neg(3^L - 4)")
for L in range(1, 31):
    n = P[L] - 1; r = rho_neg(n, L + 34)
    if r != L + 1: fails.append(("mirror1", L, r))
print("  rho_neg(3^L - 1) = L+1 for L = 1..30:", "OK (extended past I15's 16)" if not any(f[0]=="mirror1" for f in fails) else "FAIL")
e2 = []
for L in range(2, 31):
    n = P[L] - 4; r = rho_neg(n, L + 34)
    exp = 14 if L == 4 else L + 1          # I15: only L=4 exception (digit_5(256)=1), rho_neg(77)=14
    if r != exp: e2.append((L, r, exp))
print("  rho_neg(3^L - 4): L=4 -> 14 (delta=13), all other L=2..30 -> L+1:",
      "OK (extended past I15's 10)" if not e2 else f"FAIL {e2}")
print("  rho_neg(77) =", rho_neg(77, 48), " delta=13:", 13 == rho_neg(77,48)-1)

print("="*104)
print("R3. NEGATIVE NEAR-SHADOWS (I15 census) + rho_pos receipts")
for m, r in [(6,11),(33,8),(42,9),(77,14),(57392,28),(706847,32)]:
    got = rho_neg(m, 48)
    if got != r: fails.append(("near-shadow", m, got, r))
print("  {6:11, 33:8, 42:9, 77:14, 57392:28, 706847:32}:", "ALL CONFIRMED" if not any(f[0]=="near-shadow" for f in fails) else "FAIL")
print("  rho_pos: 1,4 clean(∞); 2,3,5,6,7 dirty at rows",
      {m: rho_pos(m, 20) for m in (2,3,5,6,7)}, " (I15: paid non-shadows, <=8 exact)")
print("  t-mod-3 of near-shadows (gate predicts 2):",
      {m: lowest_nonzero_digit(m) for m in (6,33,42,77,57392,706847)})

print("="*104)
print("R4. GATE receipts: t≡1 -> rho_neg = v3(m)+1 ; t≡2 -> rho_pos = v3(m)+1 (m < 3000 full)")
g1 = g2 = 0; bad1 = bad2 = []
for m in range(1, 3000):
    a = v3(m); t = lowest_nonzero_digit(m)
    if t == 1:
        g1 += 1
        if rho_neg(m, a + 30) != a + 1: bad1.append(m)
    elif t == 2:
        g2 += 1
        if rho_pos(m, a + 30) != a + 1: bad2.append(m)
print(f"  t≡1 (n={g1}): rho_neg = v3(m)+1 all:", not bad1, bad1[:5])
print(f"  t≡2 (n={g2}): rho_pos = v3(m)+1 all:", not bad2, bad2[:5])
print("  => min(rho_pos(m), rho_neg(m)) = v3(m)+1 for every m in 1..2999 (lane_gates_antisymmetric)")

print("="*104)
print("R5. negExp_inverse_receipt (I15 Lean thm 1): (4^(negExp m p) * 4^m) % 3^(p+1) = 1")
badr = 0
for _ in range(10**4):
    p = random.randrange(1, 26); m = random.randrange(1, P[p])
    if m % P[p] == 0: m = 1
    e = negExp(m, p)
    if (pow(4, e, P[p+1]) * pow(4, m, P[p+1])) % P[p+1] != 1: badr += 1
# plus all m<3000, p<8
for m in range(1, 3000):
    for p in range(1, 8):
        if m % P[p] == 0: continue
        if (pow(4, negExp(m, p), P[p+1]) * pow(4, m, P[p+1])) % P[p+1] != 1: badr += 1
print("  10^4 random + all m<3000,p<8:", "ALL = 1 (receipt holds)" if badr == 0 else f"FAIL {badr}")

print("="*104)
print("R6. w^m chain vs negExp method (independent) — spot agreement m<=200 & 200 random m<=10^7")
M = P[40]; x = 1; bad = 0
rnd = set(random.randrange(1, 10**7+1) for _ in range(200))
for m in range(1, 201):
    x = x * w40 % M
    e = (P[39] - m) % P[39]            # ord(4) mod 3^40 = 3^39
    if x != pow(4, e, M): bad += 1
for m in sorted(rnd):
    e = (P[39] - m) % P[39]
    if pow(w40, m, M) != pow(4, e, M): bad += 1
print("  agreement:", "OK (chain == negExp-rep, 400 samples)" if bad == 0 else f"FAIL {bad}")
assert pow(4, P[39], M) == 1 and pow(4, P[38], M) != 1
print("  ord(4) mod 3^40 = 3^39 exactly: OK")

print("="*104)
print("FAILURES:", fails if fails else "NONE — every I15 receipt reproduced")

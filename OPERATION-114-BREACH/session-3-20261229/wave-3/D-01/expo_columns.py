#!/usr/bin/env python3
"""Task 3: what the digits of c in E force, column by column, on y = exp_3(3c) = sum_k (3c)^k/k!.
(1) column p of y depends only on c mod 3^p;  (2) d_1 = eps_0, d_2 = eps_0 + eps_1 (mod 3);
(3) similarity: v_3(y(c) - y(c')) = v_3(c - c') - 1 ;  (4) valuations of the terms."""
import sys, random
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/D-01')
import core
N = 30
M = 3 ** N
def expc(c):
    return core.exp3((3 * c) % 3 ** (2 * N + 2), N)
def d(x, p): return (x // 3 ** p) % 3
random.seed(1)
# (4) term valuations k - v3(k!) for v3(c)=0
print("term valuations (k + s_3(k))/2 :", [ (k + sum(core.digits_low(k, 6))) // 2 for k in range(1, 16)])
# (1) column p depends on c mod 3^p only
bad = 0
for _ in range(300):
    p = random.randint(1, 20)
    c = random.randrange(M); cc = (c + random.randrange(3 ** p) * 3 ** p) % M
    if d(expc(c), p) != d(expc(cc), p): bad += 1
print("(1) column-p dependence on c mod 3^p only: violations =", bad, "/300")
# (2) formulas d_1 = eps_0, d_2 = eps_0+eps_1 for c in E
bad = 0; cnt = 0
for _ in range(400):
    eps = [random.randint(0, 1) for _ in range(N)]
    c = sum(e * 3 ** i for i, e in enumerate(eps))
    y = expc(c)
    cnt += 1
    if d(y, 0) != 1 or d(y, 1) != eps[0] or d(y, 2) != (eps[0] + eps[1]) % 3: bad += 1
print("(2) y == 1 mod 3, d_1(y) = eps_0, d_2(y) = eps_0 + eps_1 mod 3 : violations =", bad, "/", cnt)
# (3) similarity
bad = 0
for _ in range(300):
    c = random.randrange(M); cc = random.randrange(M)
    v = 0; z = (c - cc) % M
    while z and z % 3 == 0: z //= 3; v += 1
    if v == 0: continue
    w = (expc(c) - expc(cc)) % M; vv = 0
    while w and w % 3 == 0: w //= 3; vv += 1
    if vv != v + 1: bad += 1
print("(3) v_3(exp(3c) - exp(3c')) = v_3(c - c') + 1 : violations =", bad, "/300")
# (5) for integer n: the integer powers are 3-adically dense: for each c in E_8 there are n with n u* = c mod 3^8
u = core.ustar_series(N); ui = pow(u, -1, M)
miss = 0
for r in range(3 ** 8):
    # r is in E_8 iff digits in {0,1}
    if all((r // 3 ** i) % 3 < 2 for i in range(8)):
        n = r * ui % 3 ** 8
        if (n * u % 3 ** 8) != r: miss += 1
print("(5) every c in E_8 is n u* mod 3^8 for exactly one n mod 3^8 (256 classes): failures =", miss)
# (6) the digits of 4^n for integer n: the first-2 position of the 3-adic number exp_3(3 n u*) is the true first 2 of the integer 4^n
bad = 0
for n in range(1, 300):
    y = expc(n * u % M)
    if y != pow(4, n, M): bad += 1
print("(6) exp_3(3 n u*) == 4^n mod 3^30 for n=1..299 : violations =", bad)

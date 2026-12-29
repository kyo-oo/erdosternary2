#!/usr/bin/env python3
"""Cross-check the two computations of u* and the identity exp_3(3 u*) = 4."""
import sys, time
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/D-01')
import core

def exp3(x, N):
    """exp(x) mod 3^N for x in 3 Z_3 (x given mod 3^N): term k has valuation >= k - v_3(k!) >= (k+1)/2."""
    M = 3 ** N
    s, term = 1, 1
    k = 0
    while True:
        k += 1
        if (k + 1) // 2 > N + 2:
            break
        term = term * x % M
        term = term * pow(k, -1, M) % M if False else term  # placeholder
    return s

def exp3(x, N):
    """exp(x) mod 3^N for x in 3Z_3 given modulo 3^(N+1): sum_k x^k/k!, k-th term has valuation
    k - v_3(k!) >= (k+1)/2, so stop when (k+1)/2 >= N."""
    M = 3 ** N
    s, term = 1, 1
    for k in range(1, 2 * N + 3):
        term = term * x % M
        # divide by k: remove the 3-part exactly (term is divisible by it), invert the unit part
        e, kp = 0, k
        while kp % 3 == 0:
            e += 1; kp //= 3
        # x has valuation 1 so term has valuation >= k >= e
        term = (term // 3 ** e) * pow(kp, -1, M) % M
        s = (s + term) % M
        if (k + 1) // 2 > N:
            break
    return s

t0 = time.time()
N = 400
us = core.ustar_series(N)
ui = core.ustar_iter(N)
print("ustar_series(400) == ustar_iter(400) (t=N):", us == ui, f"  [{time.time()-t0:.1f}s]")
# stability in t of the reference and agreement at smaller N
ok = all(core.ustar_series(n) == core.ustar_iter(n) for n in range(1, 60))
print("agreement for all N in 1..59:", ok)
for t in (200, 299, 399, 400):
    print(f"  reference with t={t}: matches mod 3^400 ?", core.ustar_iter(400, t) == us)
d = core.digits_low(us, N)
print("first 12 digits LSB-first:", d[:12], " brief: [1,2,1,0,2,2,0,1,0,2,1,2]", d[:12] == [1,2,1,0,2,2,0,1,0,2,1,2])
# exp_3(3 u*) = 4 mod 3^400  (u* mod 3^401 needed; use series)
u401 = core.ustar_series(401)
print("exp_3(3 u*) == 4 mod 3^400:", exp3(3 * u401 % 3 ** 401, 400) == 4)
# and the log series itself: log(1+3)/3
print("u* is a unit:", us % 3 == 1)
open('ustar_digits_400.txt', 'w').write(''.join(map(str, d)) + '\n')

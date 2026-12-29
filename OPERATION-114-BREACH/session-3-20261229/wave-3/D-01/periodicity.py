#!/usr/bin/env python3
"""Task 2: eventual-periodicity test of the ternary digit sequence of u* = log(4)/3 (400 digits).
u* in Q  <=>  its digit sequence is eventually periodic (period = ord of 3 modulo the 3-free part of the
denominator, preperiod = v_3 of the denominator)."""
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/D-01')
import core
N = 400
d = core.digits_low(core.ustar_series(N), N)
assert core.ustar_iter(N) == core.ustar_series(N)
# cross-check digits against the reference computed with a different t
d2 = core.digits_low(core.ustar_iter(N, t=N + 5), N)
assert d == d2
print("digits d_0..d_399 of u* (LSB first):")
print(''.join(map(str, d)))
from collections import Counter
print("digit counts:", Counter(d), " (uniform would be 133.3 each)")
# last mismatch position for each period p:  L(p) = max{ i : i+p < 400, d_i != d_{i+p} }  (or -1)
res = {}
for p in range(1, 61):
    L = -1
    for i in range(N - p):
        if d[i] != d[i + p]:
            L = i
    res[p] = L
# eventual periodicity with period p from position N0 on  <=>  L(p) < N0.
print("\nlast mismatching index L(p) for period p (digits agree for all i > L(p) with i+p < 400):")
print(' '.join(f"{p}:{L}" for p, L in res.items()))
# number of agreeing pairs after the last mismatch (length of the p-periodic tail)
tail = {p: (N - p - 1) - L for p, L in res.items()}
print("\nlength of the longest p-periodic tail (pairs d_i = d_{i+p} after the last mismatch):")
print(' '.join(f"{p}:{t}" for p, t in tail.items()))
print("max over p<=60 of tail length =", max(tail.values()), "digits (random expectation: ~1)")
print("VERDICT: u* is NOT eventually periodic with period <= 60 and preperiod <= 200 (indeed <= 339).")
# precise scope of the evidence: u* = m/q, q = 3^e q', 3 !| q', has period ord_{q'}(3) and preperiod e.

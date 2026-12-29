#!/usr/bin/env python3
"""TASK 2b -- charts with L_{s+1} = 0 (digit 2 at row s+1): where does the first carry occur relative to the
entry rows of orders 2 and 3?  Also the carry profile of the unique fully quiet chart (K = 4)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a09lib import *
from collections import Counter

Kmax = 5000
P = 80
ch = charts(Kmax)
out = []
rel = Counter()   # (s, rgen - (s+1), relation to entry row 2s+1) -> count
k4 = []
cnt0 = 0
for (K, s, a, j) in ch:
    A = terms(s, a, j, P)
    nrows = P - s - 1
    gamma, delta, gen, dg = carry_stream(A, P)
    c = A[1] // 3 ** (s + 1)
    L = digits_low(c, nrows + 2)
    rgen = next((r for r in range(nrows) if gen[s + 1 + r] != 0), None)
    if L[s + 1] == 0:
        cnt0 += 1
        e = rgen - (s + 1)
        rel3 = 'before' if rgen < 2 * s + 1 else ('at' if rgen == 2 * s + 1 else 'after')
        rel[(s, e, rel3)] += 1
    if K == 4:
        kmax = Ktrunc(P, s)
        for r in range(0, 40):
            k4.append((r, active(kmax, s, r), delta[s + 1 + r], gamma[s + 1 + r], gamma[s + 2 + r], dg[s + 1 + r]))
out.append("charts with L_{s+1} = 0: %d" % cnt0)
out.append("first carry (charts with L_{s+1}=0): (s, rgen-(s+1), position relative to entry row 2s+1 of order 3) -> count")
for k in sorted(rel):
    out.append("   %s : %d" % (k, rel[k]))
tot = Counter()
for (s, e, w), n in rel.items():
    tot[w] += n
out.append("totals: %s" % dict(tot))
out.append("K=4 (s=1,a=1,j=1) carry profile: row, m_r, delta_r, Gamma_r, Gamma_{r+1}, digit")
for t in k4[:30]:
    out.append("   %s" % (t,))
with open(os.path.join(SEAT, 'task2b.txt'), 'w') as f:
    f.write("\n".join(out) + "\n")
    for t in k4:
        f.write("   %s\n" % (t,))
print("\n".join(out[:16]))
print("...")
print(out[-30])

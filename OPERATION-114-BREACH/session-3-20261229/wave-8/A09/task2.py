#!/usr/bin/env python3
"""TASK 2 -- carry reconstruction: where is the first nonzero carry of the full series?"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a09lib import *
from collections import Counter

Kmax = 5000
P = 80
ch = charts(Kmax)
out = []
rows_by_s = {}

first_gen_zero = Counter() # (rgen - (s+1)) -> count, for L_{s+1} == 0 charts
mism = Counter()
carry_value = Counter()    # value of first nonzero carry, by (rgen-(s+1) >= s ?)
quiet_sp1 = 0              # charts with no digit 2 on rows 0..s+1
quiet_sp1_ok = 0
val2_where = Counter()
E1_carryfree = 0
rel = Counter()
per_chart = []
for (K, s, a, j) in ch:
    A = terms(s, a, j, P)
    nrows = P - s - 1
    gamma, delta, gen, dg = carry_stream(A, P)
    for p in range(P):
        assert dg[p] == oracle(K, p), (K, s, p)
    # truncation order 1: E_1 = 4^a + 3^(s+1) c has no carry at any position
    g1, _, _, _ = carry_stream(A[:2], P)
    if max(g1) == 0:
        E1_carryfree += 1
    c = A[1] // 3 ** (s + 1)
    L = digits_low(c, nrows + 2)
    Gam = [gamma[s + 1 + r] for r in range(nrows + 1)]   # carry INTO row r
    Gen = [gen[s + 1 + r] for r in range(nrows)]          # carry generated INSIDE row r
    rgen = next((r for r in range(nrows) if Gen[r] != 0), None)
    rent = rgen + 1
    d_sp1 = dg[s + 1 + (s + 1)]  # digit at row s+1
    if (d_sp1 == 2) != (L[s + 1] == 0):
        mism['digit(row s+1)=2 iff L[s+1]=0'] += 1
    if (Gen[s + 1] != 0) != (L[s + 1] != 0):
        mism['Gen[s+1]!=0 iff L[s+1]!=0'] += 1
    if Gen[s + 1] not in (0, 1) or (Gen[s + 1] == 1 and Gam[s + 2] != 1):
        mism['Gen[s+1] not in {0,1} / Gam[s+2] != 1'] += 1
    if L[s + 1] != 0 and rgen != s + 1:
        mism['L!=0 but rgen != s+1'] += 1
    if rgen is not None and rgen <= s:
        mism['carry generated inside row <= s'] += 1
    quiet_rows = all(dg[s + 1 + r] != 2 for r in range(s + 2))  # rows 0..s+1 free of 2
    if quiet_rows:
        quiet_sp1 += 1
        if rgen == s + 1 and Gam[s + 2] == 1:
            quiet_sp1_ok += 1
        else:
            mism['quiet rows 0..s+1 but first carry not (s+1, value 1)'] += 1
    if rgen is not None:
        carry_value[(Gen[rgen], rgen - (s + 1) >= s)] += 1
        if Gen[rgen] == 2:
            val2_where[(s, rgen - (s + 1))] += 1
        if L[s + 1] == 0:
            first_gen_zero[rgen - (s + 1)] += 1
    per_chart.append((K, s, a, j, L[s + 1], rgen, rent, Gen[rgen], int(quiet_rows)))

out.append("charts: %d, P=%d; series digits == oracle digits on all positions < P for every chart: OK" % (len(ch), P))
out.append("E_1 (= 4^a + 3^(s+1) c) has identically zero carry stream in %d / %d charts" % (E1_carryfree, len(ch)))
out.append("law mismatches: %s" % dict(mism))
out.append("charts with rows 0..s+1 free of digit 2: %d; of these first carry generated inside row s+1, enters row s+2 with value 1: %d" % (quiet_sp1, quiet_sp1_ok))
out.append("first nonzero carry: (value, generated at row >= 2s+1) -> count: %s" % dict(sorted(carry_value.items())))
out.append("charts with first carry value 2, by (s, rgen-(s+1)): %s" % dict(sorted(val2_where.items())))
out.append("L_{s+1} == 0 charts: rgen-(s+1) distribution: %s" % dict(sorted(first_gen_zero.items())))
out.append("L_{s+1} != 0 charts: rgen-(s+1) == 0 for all (see mismatches)")
with open(os.path.join(SEAT, 'task2.txt'), 'w') as f:
    f.write("\n".join(out) + "\n")
    f.write("# K s a j L[s+1] rgen rent value quiet_rows0..s+1\n")
    for t in per_chart:
        f.write(" ".join(str(x) for x in t) + "\n")
print("\n".join(out))

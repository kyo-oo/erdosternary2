#!/usr/bin/env python3
"""TASK 3b -- full list of carry patterns on quiet rows (with counts) and allowed-vs-observed transition sets."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a09lib import *
from collections import Counter, defaultdict

Kmax = 5000
P = 80
ch = charts(Kmax)
out = []
nrows_max = P - 2
obs = defaultdict(Counter)       # m -> Counter of (Gamma_r, y_r, Gamma_{r+1}) on quiet rows
obs_all = defaultdict(Counter)   # same on ALL rows (quiet or not) of ALL charts, for comparison of Gamma_r range
patterns = defaultdict(Counter)  # (s, f2) -> Counter of (Gamma_{s+1},...,Gamma_{f2}) ; f2=None for K=4 (cut at 30)
empty_pat = 0
allowed_ok = True
k4_pat = None
for (K, s, a, j) in ch:
    A = terms(s, a, j, P)
    nrows = P - s - 1
    gamma, delta, gen, dg = carry_stream(A, P)
    kmax = Ktrunc(P, s)
    f2 = first2_row(K, s, nrows)
    R = nrows if f2 is None else f2
    for r in range(R):
        m = active(kmax, s, r)
        obs[m][(gamma[s + 1 + r], dg[s + 1 + r], gamma[s + 2 + r])] += 1
    for r in range(nrows):
        m = active(kmax, s, r)
        obs_all[m][gamma[s + 1 + r]] += 1
    if f2 is None:
        patterns[(s, None)][tuple(gamma[s + 1 + r] for r in range(s + 1, s + 31))] += 1
    elif f2 <= s:
        empty_pat += 1
    else:
        patterns[(s, f2)][tuple(gamma[s + 1 + r] for r in range(s + 1, f2 + 1))] += 1

out.append("charts: %d; charts whose first digit 2 lies in rows 0..s (empty carry pattern): %d" % (len(ch), empty_pat))
# allowed vs observed
out.append("per m: |allowed (g,y,g')|, |observed|, observed-not-allowed, allowed-not-observed")
for m in sorted(set(list(obs.keys()) + list(obs_all.keys()))):
    allowed = set()
    for g in range(m):
        for y in (0, 1):
            for g2 in range(m):
                if g <= y + 3 * g2 <= g + 2 * m:
                    allowed.add((g, y, g2))
    o = set(obs.get(m, {}))
    bad = o - allowed
    if bad:
        allowed_ok = False
    if m <= 8:
        out.append("  m=%2d: %3d  %3d  %s  %s" % (m, len(allowed), len(o), sorted(bad), sorted(allowed - o)))
out.append("every observed quiet-row transition lies in the allowed set: %s" % allowed_ok)
# Gamma_r range on all rows of all charts vs bound m-1
rng = {m: (min(obs_all[m]), max(obs_all[m])) for m in sorted(obs_all)}
viol = [m for m in rng if rng[m][1] > m - 1 or rng[m][0] < 0]
out.append("all rows (quiet or not), Gamma_r range by m: %s ; bound violations: %s" % ({m: rng[m] for m in rng if m <= 8}, viol))
# patterns
out.append("carry patterns (carry INTO rows s+1..first-2-row) by s: number of charts, distinct patterns")
for s in range(1, 8):
    keys = [k for k in patterns if k[0] == s]
    out.append("  s=%d: charts with nonempty pattern %d, distinct patterns %d, max length %d" % (
        s, sum(sum(patterns[k].values()) for k in keys), len(set(p for k in keys for p in patterns[k])),
        max((k[1] or 30) - s for k in keys) if keys else 0))
with open(os.path.join(SEAT, 'task3b.txt'), 'w') as f:
    f.write("\n".join(out) + "\n")
    f.write("# (s, first-2 row or None) : pattern (Gamma_{s+1},...,Gamma_{f2}) : count\n")
    for k in sorted(patterns, key=lambda z: (z[0], 999 if z[1] is None else z[1])):
        for p, n in sorted(patterns[k].items()):
            f.write("%s : %s : %d\n" % (k, p, n))
print("\n".join(out))

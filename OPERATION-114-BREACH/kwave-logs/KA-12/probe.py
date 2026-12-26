#!/usr/bin/env python3
"""Probe: measure the joint-tree growth constants to calibrate the sweep budget."""
import time, math
import ka12

print("level-(q+1) joint-root counts N(q+1) (3-free, quiet digits + first2):")
for M, fam in ((1, 'F0'), (4, 'F1')):
    Ns = {}
    for q in range(1, 23):
        mem, lev, leaves = ka12.joint_tree(M, q, q + 1)
        Ns[q] = lev[q + 1]
    print(fam, {q: Ns[q] for q in sorted(Ns)})
    # fit ln N(q+1) ~ a*q + b over q=8..22
    xs = list(range(8, 23))
    ys = [math.log(Ns[q]) for q in xs]
    n = len(xs)
    mx = sum(xs) / n; my = sum(ys) / n
    a = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    b = my - a * mx
    print(f"  fit q=8..22: N(q+1) ~ exp({a:.4f}*q + {b:.3f})  => growth {math.exp(a):.4f}/level")
    for q in (16, 18, 20, 21, 22):
        pred = math.exp(a * q + b)
        print(f"    q={q}: measured N={Ns[q]}, fit={pred:.0f}, projected leaves(q+13)~{pred*7000:.3g}")

# subtree growth beyond q+1 (pure survivor subtree): measure exactly from control
import json
res = json.load(open('controls.json'))
lev = {int(k): v for k, v in res['F1_q5_D26']['levels'].items()}
print("\nF1 q=5 D=26 per-level counts (levels 6..26):", [lev[t] for t in range(6, 27)])
ratios = [lev[t + 1] / lev[t] for t in range(6, 26)]
print("subtree ratios beyond q+1:", [round(x, 4) for x in ratios])
print("geometric mean:", round(math.exp(sum(map(math.log, ratios)) / len(ratios)), 4))

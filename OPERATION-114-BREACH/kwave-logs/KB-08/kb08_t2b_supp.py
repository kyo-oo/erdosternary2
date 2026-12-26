#!/usr/bin/env python3
"""KB-08 Task 2b (supplements): (a) 2s-per-v z-scores (span-corrected);
(b) pairwise 3x3 joint digit matrices + independence chi-square (dependence beyond linear corr);
(c) lag-1 autocorr of d_p sequence for p up to 10 (cycle content)."""
import statistics, math
from collections import Counter
from pathlib import Path
WORK = Path("/home/z/breach-reports/K-work/KB-08")

def tern(x):
    ds = []
    while x:
        ds.append(x % 3); x //= 3
    return ds

rows = []
with open(WORK/"kb08_t1_table.csv") as f:
    next(f)
    for line in f:
        v, f2, span, ratio, n0, n1, n2 = line.strip().split(",")
        rows.append((int(v), int(span), int(n2)))
zs = [(n2 - span/3)/math.sqrt(2*span/9) for (_, span, n2) in rows]
print(f"[T2b] span-corrected z-scores of #2s in 4^v (Binomial(span,1/3) null): "
      f"mean={statistics.mean(zs):+.4f}  sd={statistics.stdev(zs):.4f}  (null: 0, 1)")
print(f"      max |z| = {max(abs(z) for z in zs):.3f}  over n={len(zs)}")

print("\n[T2b] pairwise 3x3 joint matrices P(d_i=a, d_j=b) over full period v mod 3^(j+1):")
for (i, j) in [(1, 2), (2, 3), (1, 3), (3, 5), (4, 6)]:
    Pj = 3**(j+1); M = 3**(j+1)
    x = 1; mat = [[0]*3 for _ in range(3)]
    for v in range(Pj):
        di = (x // 3**i) % 3
        dj = (x // 3**j) % 3
        mat[di][dj] += 1
        x = x*4 % M
    n = Pj
    chi = 0.0
    for a in range(3):
        for b in range(3):
            e = (sum(mat[a])) * (sum(mat[b][c] for c in range(3))) / n
            chi += (mat[a][b] - e)**2 / e
    print(f"  (d{i},d{j}) rows=di cols=dj, n={n}: {mat}  indep-chi2={chi:.2f} (4 dof, 5% crit 9.49)")

print("\n[T2b] lag-1 circular autocorr of cycle sequence d_p(4^v), v mod 3^p (p up to 10):")
for p in range(1, 11):
    M = 3**(p+1)
    x = 1; seq = []
    for v in range(3**p):
        seq.append((x // 3**p) % 3)
        x = x*4 % M
    m = sum(seq)/len(seq)
    varr = sum((s-m)**2 for s in seq)/len(seq)
    cov = sum((seq[i]-m)*(seq[(i+1) % len(seq)]-m) for i in range(len(seq)))/len(seq)
    print(f"  p={p:2d}: lag-1 autocorr = {cov/varr:+.4f}")

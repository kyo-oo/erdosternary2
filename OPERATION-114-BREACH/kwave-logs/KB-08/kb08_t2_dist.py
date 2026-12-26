#!/usr/bin/env python3
"""KB-08 TASK 2: DISTRIBUTION of first2(4^v) + digit statistics + autocorrelation + cycle content.
- histogram vs Geometric(1/3)
- digit frequencies (aggregate, per-position), 2s-per-v
- within-string autocorrelation of d_i(4^v) (i-window)
- across-v cycle content of d_p(4^v) (fixed digit, full period 3^p)
- cross-digit correlation matrix (dependence structure)"""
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
        rows.append((int(v), None if f2 == "INF" else int(f2), int(span), int(n0), int(n1), int(n2)))
vals = [f2 for (v, f2, *_) in rows if f2 is not None]
n = len(vals)
hist = Counter(vals)

print("[T2] === HISTOGRAM of first2(4^v), v=2..1000, n=998 finite (v=4 quiet) ===")
print("  p   observed   expected(999*2^(p-1)/3^p)   obs/exp")
chi2, dof = 0.0, 0
for p in range(1, 15):
    c = hist.get(p, 0)
    e = 999 * 2**(p-1) / 3**p
    if p <= 13:
        chi2 += (c - e)**2 / e; dof += 1
    if c or e >= 0.4:
        print(f"  {p:2d}  {c:8d}  {e:14.2f}   {c/e if e else 0:6.3f}")
tail_o, tail_e = hist.get(14, 0) + hist.get(15, 0) + hist.get(16, 0) + hist.get(17, 0) + hist.get(18, 0) + hist.get(19, 0) + hist.get(20, 0) + hist.get(21, 0), 999 * (2/3)**13
chi2 += (tail_o - tail_e)**2 / tail_e; dof += 1
print(f"  14+ {tail_o:8d}  {tail_e:14.2f}   {tail_o/tail_e:6.3f}")
print(f"[T2] chi-square = {chi2:.2f} on {dof} dof (mean/var: {statistics.mean(vals):.4f}/{statistics.variance(vals):.4f} vs Geom(1/3): 3/6)")

print("\n[T2] === aggregate digit frequencies over ALL digits of 4^v, v=2..1000 ===")
N0 = sum(r[3] for r in rows); N1 = sum(r[4] for r in rows); N2 = sum(r[5] for r in rows)
NT = N0+N1+N2
print(f"  0: {N0} ({N0/NT:.4f})   1: {N1} ({N1/NT:.4f})   2: {N2} ({N2/NT:.4f})   total digits {NT} (uniform model: 0.3333 each)")

print("\n[T2] === per-position digit frequencies (v>=16 so span>20... using all v with span>i) ===")
for i in [0, 1, 2, 3, 4, 5, 10, 15, 20]:
    c = Counter()
    for v in range(max(2, math.ceil((i+1)/math.log(4,3)+0.001)) if i>0 else 2, 1001):
        ds = tern(4**v)
        if len(ds) > i:
            c[ds[i]] += 1
    t = sum(c.values())
    print(f"  position {i:2d}: 0:{c[0]/t:.4f} 1:{c[1]/t:.4f} 2:{c[2]/t:.4f}  (n={t})")

print("\n[T2] === 2s-per-v vs Binomial(span,1/3) ===")
n2s = [r[5] for r in rows]; spans = [r[2] for r in rows]
ms, mn = statistics.mean(spans), statistics.mean(n2s)
print(f"  mean span={ms:.2f}  mean #2s={mn:.2f}  ratio={mn/ms:.4f} (model 1/3); "
      f"sd(#2s)={statistics.stdev(n2s):.2f} vs sqrt(2s/9)={math.sqrt(2*ms/9):.2f}")

print("\n[T2] === WITHIN-STRING autocorrelation of digit sequence d_i(4^v) (pooled over v=2..1000, all i) ===")
for L in range(1, 6):
    sxy = sx = sx2 = 0.0; cnt = 0
    for v in range(2, 1001):
        ds = tern(4**v)
        if len(ds) <= L: continue
        for i in range(len(ds) - L):
            sxy += ds[i]*ds[i+L]; sx += ds[i]; sx2 += ds[i]*ds[i]; cnt += 1
    mean = sx/cnt; var = sx2/cnt - mean*mean
    print(f"  lag-{L}: pooled autocorr = {(sxy/cnt - mean*mean)/var:+.4f}  (0 = no linear correlation; n={cnt} pairs)")

print("\n[T2] === ACROSS-v CYCLE CONTENT: sequence d_p(4^v), v over full period 3^p ===")
for p in range(1, 9):
    M = 3**(p+1)
    x = 1; seq = []
    for v in range(3**p):
        seq.append((x // 3**p) % 3)
        x = x * 4 % M
    c = Counter(seq)
    per_ok = all((pow(4, v, M)//3**p) % 3 == (pow(4, v + 3**p, M)//3**p) % 3
                 for v in range(0, 3**p, max(1, 3**p // 61)))
    m = sum(seq)/len(seq)
    varr = sum((s-m)**2 for s in seq)/len(seq)
    cov = sum((seq[i]-m)*(seq[(i+1) % len(seq)]-m) for i in range(len(seq)))/len(seq)
    print(f"  p={p}: period 3^{p} = {3**p}; digit counts 0/1/2 = {c[0]}/{c[1]}/{c[2]} "
          f"(law: {3**(p-1)} each); period verified={per_ok}; circular lag-1 autocorr={cov/varr:+.4f}")
print("  [note] exact uniform marginals per digit position follow from the tree law (one 2-child per node).")

print("\n[T2] === CYCLE-LAW receipt: pow(4, v+3^(t-1), 3^t) == pow(4, v, 3^t) ===")
ok = tot = 0
for t in range(2, 13):
    for v in range(0, min(3**(t-1), 37)):
        tot += 1
        if pow(4, v + 3**(t-1), 3**t) == pow(4, v, 3**t): ok += 1
print(f"  {ok}/{tot} PASS (t = 2..12)")

print("\n[T2] === CROSS-DIGIT dependence: corr(d_i(4^v), d_j(4^v)) over full period v mod 3^7 ===")
P = 7; M = 3**(P+1)
x = 1; data = []
for v in range(3**P):
    y = x; ds = []
    for i in range(P+1):
        ds.append(y % 3); y //= 3
    data.append(ds)
    x = x*4 % M
def corr(a, b):
    ma = sum(a)/len(a); mb = sum(b)/len(b)
    ca = sum((u-ma)**2 for u in a); cb = sum((w-mb)**2 for w in b)
    cab = sum((u-ma)*(w-mb) for u, w in zip(a, b))
    return cab/(ca*cb)**0.5
print("        " + "".join(f"   d{j}   " for j in range(1, P)))
for i in range(1, P):
    print(f"   d{i}:  " + "".join(f"{corr([d[i] for d in data], [d[j] for d in data]):+6.3f} " for j in range(1, P)))
print("  [note] d_1..d_6 over v mod 3^7 = 2187 samples; diagonal omitted from interpretation.")

#!/usr/bin/env python3
"""KB-08 TASK 1: first2(4^v) for v = 2..1000 — table (v, first2, span, ratio), stats,
second-method cross-check, ladder receipts.
Methods: (1) exact big-int ternary digits; (2) independent modular pow method."""
import statistics, math
from pathlib import Path
WORK = Path("/home/z/breach-reports/K-work/KB-08")

def tern(x):                      # little-endian ternary digits
    ds = []
    while x:
        ds.append(x % 3); x //= 3
    return ds

def first2_int(x):                # method 1: direct digits
    for i, d in enumerate(tern(x)):
        if d == 2:
            return i
    return None                   # fully quiet

def first2_pow(u, cap=400):       # method 2: modular, digit k of 4^u
    k = 1
    while k <= cap:
        if (pow(4, u, 3**(k+1)) // 3**k) % 3 == 2:
            return k
        k += 1
    return None

rows, quiet, records = [], [], []
best = -1
for v in range(0, 1001):
    x = 4**v
    ds = tern(x)
    f2 = None
    for i, d in enumerate(ds):
        if d == 2:
            f2 = i; break
    span = len(ds)
    if f2 is None:
        quiet.append(v)
    if v >= 2:
        if f2 is not None and f2 > best:
            best = f2; records.append((v, f2))
        rows.append((v, f2, span, ds.count(0), ds.count(1), ds.count(2)))

with open(WORK/"kb08_t1_table.csv", "w") as f:
    f.write("v,first2,span,first2_over_v,n0,n1,n2\n")
    for v, f2, span, n0, n1, n2 in rows:
        ratio = f"{f2/v:.4f}" if f2 is not None else "INF"
        f.write(f"{v},{f2 if f2 is not None else 'INF'},{span},{ratio},{n0},{n1},{n2}\n")

vals = [f2 for (v, f2, *_ ) in rows if f2 is not None]
print(f"[T1] v=2..1000: {len(rows)} rows; fully-quiet v in 0..1000 (4^v quiet): {quiet}")
print(f"[T1] finite first2 count: {len(vals)}/999 (only v=4 is quiet in 2..1000)")
print(f"[T1] first2 stats: mean={statistics.mean(vals):.4f} (Geom(1/3) model: 3)  "
      f"var={statistics.variance(vals):.4f} (model: 6)  min={min(vals)}  max={max(vals)}")
print(f"[T1] RECORD SETTERS (v, first2(4^v)): {records}")
spans = [r[2] for r in rows]
print(f"[T1] span: min={min(spans)} max={max(spans)}; span(4^1000)={max(spans)} "
      f"(= floor(1000*log_3 4)+1 = {int(1000*math.log(4,3))+1}); mean first2/span="
      f"{statistics.mean([f2/s for (v,f2,s,*_) in rows if f2 is not None]):.4f}")

# ---- second method cross-check: v=2..200, all record setters, 990..1000, and v=4 ----
sample = list(range(2, 201)) + [v for v, _ in records] + list(range(990, 1001)) + [4]
bad = 0
for v in sample:
    f2a = first2_int(4**v)
    f2b = first2_pow(v)
    if f2a != f2b:
        bad += 1; print("  MISMATCH", v, f2a, f2b)
print(f"[T1][2ND-METHOD] modular-pow first2 vs big-int first2 on {len(sample)} values: "
      f"{len(sample)-bad} MATCH, {bad} MISMATCH")

# ---- ladder receipts against the brief ----
for v, s in [(3, "2101"), (12, "1011120101000101"), (13, "11200021111001111")]:
    got = "".join(map(str, reversed(tern(4**v))))
    print(f"[T1][LADDER] 4^{v} = {got}_3   brief: {s}_3   MATCH={got == s}")
print(f"[T1][LADDER-EXT] 4^m fully quiet for m<=1000 exactly at m in {quiet} "
      f"(brief banked: {{0,1,4}} machine-verified m<=30) — EVIDENCE extension to 1000")

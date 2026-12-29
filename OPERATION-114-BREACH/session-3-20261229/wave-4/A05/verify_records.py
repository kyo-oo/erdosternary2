"""A05: oracle verification of record runs to row 200.
For each record (a, s, m, x, L) from the runs_*.json files: y = x - 3^m; choose j = y*(4^a u*)^{-1} mod 3^202
(so c = 4^a j u* = y + 3^202 * something, i.e. c = y in Z_3 exactly up to row 201), K = a + 3^s j.
Checks with the exact oracle pow(4,K,3^(p+1))//3^p%3, rows 0..200:
  (V1) oracle digit at every row 0..200 equals digit of the truncated exponential H(y) (full order);
  (V2) digits of c at rows m..m+L-1 are all 2 (hits) and the oracle digits there are all != 2 (cancelled);
  (V3) oracle digit at row m+L is 2 (the run ends exactly there with a REAL digit 2 of 4^K) -- provided m+L <= 200;
  (V4) the longest run of cancelled hits in rows s+1..200 equals L (no longer run elsewhere).
Also reports the first real digit 2 of 4^K at position >= s+1 and the number of digit-2's in c below row m.
"""
import sys, json, glob
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-4/A05')
from lib import *

R = 200
files = sorted(set(glob.glob('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-4/A05/runs_a*_s*_*.json')))
best = {}
for f in files:
    d = json.load(open(f))
    tag = f.split('/')[-1].split('.json')[0]
    a = int(tag.split('_')[1][1:]); s = int(tag.split('_')[2][1:])
    for m, rec in d.items():
        if rec['best'] == 0:
            continue
        key = (a, s)
        if key not in best or rec['best'] > best[key][0]:
            best[key] = (rec['best'], int(m), rec['x'])
print("record runs found by exhaustive prefix search (a, s): L, start row m, x, y=x-3^m")
for (a, s), (L, m, x) in sorted(best.items()):
    y = x - P3[m]
    j = y % P3[R + 2] * pow(4 ** a * ustar(R + 2), -1, P3[R + 2]) % P3[R + 2]
    K = a + P3[s] * j
    OR = oracle_rows(a, s, j, R + 1)
    C = digits_low(c_mod(a, j, R + 2), R + 1)
    HY = H_rows(a, s, y % P3[R + 2], R + 1, rows_needed(s, R))
    v1 = all(OR[i] == HY[i] for i in range(R + 1))
    v2 = all(C[i] == 2 for i in range(m, m + L)) and all(OR[i] != 2 for i in range(m, m + L))
    v3 = (OR[m + L] == 2) and (C[m + L] == 2) if m + L <= R else None
    flags = [(C[i] == 2 and OR[i] != 2) for i in range(s + 1, R + 1)]
    rl, rs = max_run(flags)
    v4 = (rl == L and rs + s + 1 == m)
    firstreal = next((i for i in range(s + 1, R + 1) if OR[i] == 2), None)
    low2 = sum(1 for i in range(m) if C[i] == 2)
    print(f"(a,s)=({a},{s}): L={L} m={m} x={x} y={y} | V1 oracle=H(y) on rows 0..{R}: {v1} | V2 hits+cancelled: {v2} | "
          f"V3 real 2 at row m+L: {v3} | V4 longest run in rows {s+1}..{R} is this one: {v4} | "
          f"physical digits in run: {''.join(map(str, OR[m:m+L]))} | first real 2 at row {firstreal} (position {None if firstreal is None else s+1+firstreal}) | digit-2's in c below row m: {low2} | K has {len(str(K))} digits",
          flush=True)

"""A05 runs: exhaustive search over ALL prefixes x < 3^m for the longest run of consecutive cancelled hits
starting at row m (hits at every row m..; forced digits 2 from row m on, i.e. c = y = x - 3^m as a 3-adic integer).
Row i >= m of 4^K (i.e. position s+1+i) is digit i of H(y); cancelled <=> digit i of H(y) != 2.
usage: runs.py a s mmin mmax cap
"""
import sys, json, time
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-4/A05')
from lib import *

a, s, mmin, mmax, cap = map(int, sys.argv[1:6])
n = s + 1
STAGES = [3, 8, 15, 25, 40, 60, 90, 130, 200]
res = {}
for m in range(mmin, mmax + 1):
    t0 = time.time()
    best, argx, counts = 0, None, {}
    N = P3[m]
    for x in range(N):
        y = x - N
        L = 0
        for st in STAGES + [cap]:
            top = min(st, cap)
            if top <= L:
                continue
            r = rows_needed(s, m + top - 1)
            d = H_rows(a, s, y % P3[m + top + 1], m + top + 1, r)
            ok = True
            for i in range(m + L, m + top):
                if d[i] == 2:
                    ok = False
                    break
                L += 1
            if not ok or top >= cap:
                break
        if L > best:
            best, argx = L, x
        counts[L] = counts.get(L, 0) + 1
    res[m] = dict(best=best, x=argx, y=(argx - N) if argx is not None else None, counts={str(k): v for k, v in sorted(counts.items())})
    print(f"a={a} s={s} m={m}: 3^m={N} best run={best} x={argx} y={argx - N if argx is not None else None} "
          f"time={time.time() - t0:.1f}s  hist={sorted(counts.items())[-6:]}", flush=True)
    json.dump(res, open(f'/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-4/A05/runs_a{a}_s{s}_{mmin}_{m}.json', 'w'))

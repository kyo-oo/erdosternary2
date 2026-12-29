import sys, time
from collections import Counter, defaultdict
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07")
from i07lib import *

SEAT = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07"
out = open(SEAT + "/task5.txt", "w")
def P(*a):
    print(*a); print(*a, file=out)

P("TASK 5 (extra probes)")
# (1) term K(P) genuinely needed at P = 64, K <= 5000  (A09: 108 charts)
cnt = 0
for (K, s, a, j) in charts(5000):
    cnt += (e_val(Krule(s, 64), s) < 64)
P("(1) charts K<=5000 with e_{K(64)} < 64 (term K(64) needed): %d  [A09: 108]" % cnt)

# (2) charts with 3 | j (excluded by A09's definition): do the Theorem B laws still hold?
t0 = time.time()
ch = charts(20000, allow_j_div3=True)
n = len(ch); c_law = c_b2 = c_bound = c_sum = c_b1ext = 0
for (K, s, a, j) in ch:
    if j % 3 != 0:
        continue
    r = analyse(K, s, a, j, 60)
    L = cdigits(K, s, a, j, 60)
    g = r["gamma"]; gf = r["g_first"]
    c_sum += r["ok_sum"]; c_bound += r["bound_ok"]
    c_b1ext += all(g[p] == 0 for p in range(2 * s + 3))
    c_b2 += (g[2 * s + 3] == (1 if L[s + 1] != 0 else 0))
    c_law += (((gf - (s + 1) == s + 1) and g[gf + 1] == 1) == (L[s + 1] != 0))
P("(2) NON-admissible charts with 3|j, K<=20000: %d; sum==oracle %d; bound %d; gamma_p=0 for p<=2s+2 %d; B2 holds %d; B3-law holds %d  (%.0fs)" % (
    sum(1 for c in ch if c[3] % 3 == 0), c_sum, c_bound, c_b1ext, c_b2, c_law, time.time() - t0))

ex = next((K, s, a, j) for (K, s, a, j) in charts(20000, allow_j_div3=True) if j % 3 == 0 and j == 3 and s == 1)
r = analyse(*ex, 60); L = cdigits(*ex, 60)
P("    example (K,s,a,j)=%s: L_{s+1}=%d, digit(row s+1)=%d, Gamma_{s+2}=%d, first carry at row %d value %d" % (
    ex, L[ex[1] + 1], r["digit"][2 * ex[1] + 2], r["gamma"][2 * ex[1] + 3],
    r["g_first"] - (ex[1] + 1), r["gamma"][r["g_first"] + 1]))
# (3) gamma_p = 0 for all p <= 2s+2 (carry into rows 0..s+1) on all admissible charts K<=20000
ch = charts(20000)
n = c_ext = c_quietrow = 0; delayed = []
pats = defaultdict(set); npat = 0; starts01 = 0; nafter = 0
for (K, s, a, j) in ch:
    r = analyse(K, s, a, j, 100)
    g, dg = r["gamma"], r["digit"]
    n += 1
    c_ext += all(g[p] == 0 for p in range(2 * s + 3))
    L = cdigits(K, s, a, j, 100)
    if L[s + 1] == 0 and r["g_first"] is not None and r["g_first"] - (s + 1) > s + 8:
        delayed.append((K, s, a, j, r["g_first"] - (s + 1)))
    f2row = next((q - (s + 1) for q in range(s + 1, 100) if dg[q] == 2), None)
    if f2row is not None and f2row >= s + 1:
        pat = tuple(g[s + 1 + rr] for rr in range(s + 1, f2row + 1))
        pats[s].add(pat); npat += 1
        nafter += (f2row > s + 1)
        starts01 += (f2row > s + 1) and pat[:2] == (0, 1)
P("(3) admissible charts K<=20000: %d; gamma_p = 0 for all p <= 2s+2: %d" % (n, c_ext))
P("    charts with L_{s+1}=0 and first carry later than row s+8: %s" % delayed)
P("(4) carry patterns (Gamma_{s+1..first-2 row}), K<=20000: charts with nonempty pattern %d; distinct per s: %s" % (
    npat, {s: len(v) for s, v in sorted(pats.items())}))
P("    patterns with first 2 after row s+1 starting (0,1): %d of %d" % (starts01, nafter))
# (5) same census at K <= 5000 for comparison with A09 (1084 charts; 93/33/18/8/1 distinct)
pats5 = defaultdict(set); npat5 = 0
for (K, s, a, j) in charts(5000):
    r = analyse(K, s, a, j, 80); g, dg = r["gamma"], r["digit"]
    f2row = next((q - (s + 1) for q in range(s + 1, 80) if dg[q] == 2), None)
    if f2row is not None and f2row >= s + 1:
        pats5[s].add(tuple(g[s + 1 + rr] for rr in range(s + 1, f2row + 1))); npat5 += 1
P("(5) K<=5000: charts with nonempty pattern %d [A09: 1084]; distinct per s %s [A09: 93,33,18,8,1]" % (npat5, {s: len(v) for s, v in sorted(pats5.items())}))
out.close()

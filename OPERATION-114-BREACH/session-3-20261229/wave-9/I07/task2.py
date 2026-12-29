import sys, time
from collections import Counter
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07")
from i07lib import *

SEAT = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07"
out = open(SEAT + "/task2.txt", "w")
def P(*a):
    print(*a); print(*a, file=out)

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
Pp = int(sys.argv[2]) if len(sys.argv) > 2 else 80
DIRECT = (len(sys.argv) > 3 and sys.argv[3] == "direct")
t0 = time.time()
ch = charts(KMAX)
P("TASK 2: Theorem B on all charts K <= %d, P = %d, gamma %s" % (KMAX, Pp, "by direct definition" if DIRECT else "exact incremental"))
P("charts:", len(ch), dict(sorted(Counter(s for _, s, _, _ in ch).items())))

n_sum = n_dig = n_b0 = n_b1 = n_b2dig = n_b2car = 0
n_law = n_quiet = n_quiet_ok = n_rent = n_bound = 0
cnt_L = Counter(); cnt_val = Counter(); rows_val2 = []; delay = Counter(); delay_by_s = {}
quiet_quiet_rows = Counter()       # charts quiet through row r, by r (rows <= 2s)
viol = []
first2_row = Counter()
no_carry = []
for (K, s, a, j) in ch:
    r = analyse(K, s, a, j, Pp, direct=DIRECT)
    g, dg, m = r["gamma"], r["digit"], r["m"]
    L = cdigits(K, s, a, j, Pp)
    n_sum += r["ok_sum"]; n_dig += r["ok_digits"]; n_b0 += (r["b0"] == 0)
    n_bound += r["bound_ok"]
    if not r["bound_ok"]:
        viol.append((K, s, a, j))
    # B1
    n_b1 += all(g[p] == 0 for p in range(s + 2))
    # B2
    n_b2dig += ((dg[2 * s + 2] == 2) == (L[s + 1] == 0))
    n_b2car += (g[2 * s + 3] == (1 if L[s + 1] != 0 else 0))
    # first carry
    gf = r["g_first"]
    if gf is None:
        no_carry.append((K, s, a, j)); continue
    rgen = gf - (s + 1); val = g[gf + 1]; rent = r["fcar"] - (s + 1)
    cnt_val[val] += 1
    if val >= 2:
        rows_val2.append(rgen - (2 * s + 1))
    n_rent += (rent == rgen + 1)
    n_rent += 0
    # B3 law: generated inside row s+1 with value 1  iff  L_{s+1} != 0
    n_law += ((rgen == s + 1 and val == 1) == (L[s + 1] != 0))
    cnt_L[L[s + 1] != 0] += 1
    if L[s + 1] == 0:
        delay[rgen - (s + 1)] += 1
        delay_by_s.setdefault(s, Counter())[rgen - (s + 1)] += 1
    # quiet through row s+1
    f2 = r["first2"]
    first2_row[(f2 - (s + 1)) if f2 is not None else None] += 1
    if f2 is None or f2 > 2 * s + 2:
        n_quiet += 1
        n_quiet_ok += (rgen == s + 1 and val == 1 and g[2 * s + 2] == 0 and g[2 * s + 3] == 1)
    # quiet through row 2s
    if f2 is None or f2 > 3 * s + 1:
        quiet_quiet_rows[s] += 1
P("series sum == 4^K mod 3^P:", n_sum, " series digits == oracle digits (all P positions):", n_dig)
P("B0 recurrence failures:", len(ch) - n_b0, " B4 bound gamma_p <= m_p-1 (all positions):", n_bound, " violations:", viol[:5])
P("B1 gamma_p = 0 for p <= s+1:", n_b1)
P("B2 digit(row s+1)=2 iff L_{s+1}=0:", n_b2dig, " Gamma_{s+2}=1 iff L_{s+1}!=0:", n_b2car)
P("charts with L_{s+1} != 0:", cnt_L[True], " = 0:", cnt_L[False])
P("B3: (rgen==s+1 and value==1) == (L_{s+1}!=0):", n_law, "of", len(ch))
P("quiet through row s+1:", n_quiet, " of which first carry inside row s+1, value 1, (Gamma_{s+1},Gamma_{s+2})=(0,1):", n_quiet_ok)
P("rent == rgen+1:", n_rent, " charts with no carry in range:", no_carry[:5])
P("first carry value histogram:", dict(sorted(cnt_val.items())))
P("value>=2 first carries: (rgen - (2s+1)) min/max:", (min(rows_val2), max(rows_val2)) if rows_val2 else None, " count", len(rows_val2))
P("L_{s+1}=0 charts: delay rgen-(s+1) histogram:", dict(sorted(delay.items())))
for s in sorted(delay_by_s):
    P("   s=%d:" % s, dict(sorted(delay_by_s[s].items())))
P("first-2 row histogram (None = no digit 2 in range):", dict(sorted(first2_row.items(), key=lambda kv: (kv[0] is None, kv[0]))))
P("charts quiet through row 2s, by s:", dict(sorted(quiet_quiet_rows.items())))
P("time %.1fs" % (time.time() - t0))
out.close()

import sys, time
from collections import Counter, defaultdict
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07")
from i07lib import *

SEAT = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07"
tag = sys.argv[3] if len(sys.argv) > 3 else "5000"
out = open(SEAT + "/task3_%s.txt" % tag, "w")
def P(*a):
    print(*a); print(*a, file=out)

KMAX = int(sys.argv[1]); SMIN = int(sys.argv[2]); Pp = 100


def allowed(m):
    """All (Gamma_r, y, Gamma_{r+1}) with 0<=G,G'<=m-1, y in {0,1}, 0 <= y+3G'-G <= 2m."""
    S = set()
    for g in range(m):
        for y in (0, 1):
            for g2 in range(m):
                d = y + 3 * g2 - g
                if 0 <= d <= 2 * m:
                    S.add((g, y, g2))
    return S


ALLOW = {m: allowed(m) for m in range(1, 9)}
def AL(m):
    if m not in ALLOW:
        ALLOW[m] = allowed(m)
    return ALLOW[m]
P("TASK 3 (Theorem C): charts K <= %d, s >= %d, P = %d" % (KMAX, SMIN, Pp))
P("allowed quiet-row transitions per m (Theorem C converse):", {m: len(ALLOW[m]) for m in range(1, 9)})
two_term = [(0, 0, 0, 0), (0, 1, 1, 0), (0, 3, 0, 1), (0, 4, 1, 1), (1, 0, 1, 0), (1, 2, 0, 1), (1, 3, 1, 1)]

t0 = time.time()
ch = charts(KMAX, smin=SMIN)
P("charts:", len(ch), dict(sorted(Counter(s for _, s, _, _ in ch).items())))
obs = defaultdict(Counter)       # m -> Counter of (G, y, G')
obs_s = defaultdict(lambda: defaultdict(Counter))   # s -> m -> Counter
trans2 = Counter(); trans2_s = defaultdict(Counter)
bad_bound = []; bad_allowed = []; bad_death = []; bad_ineq = []
n_quiet_rows = 0; n_quiet_rows_sp1 = 0
quiet_sp1 = 0; quiet_sp1_ok = 0; quiet_strict = 0; n_sum = 0; n_dig = 0
per_s = defaultdict(lambda: Counter())
for (K, s, a, j) in ch:
    r = analyse(K, s, a, j, Pp)
    g, dg, m, Delta = r["gamma"], r["digit"], r["m"], r["Delta"]
    L = cdigits(K, s, a, j, Pp)
    n_sum += r["ok_sum"]; n_dig += r["ok_digits"]
    # quiet rows (A09's row-based definition: positions >= s+1)
    f2row = next((q - (s + 1) for q in range(s + 1, Pp) if dg[q] == 2), None)   # first 2 among positions >= s+1 (rows)
    R = f2row if f2row is not None else Pp - (s + 1)
    per_s[s]["charts"] += 1
    per_s[s]["rows0..s+1 quiet"] += (R > s + 1)
    if R > s + 1:
        quiet_sp1 += 1
        quiet_sp1_ok += (g[2 * s + 2] == 0 and g[2 * s + 3] == 1)
    if r["first2"] is None:
        quiet_strict += 1
    if f2row is not None:
        per_s[s]["first-2 row (rows def)"] += 0
    for row in range(R):
        p = s + 1 + row
        if dg[p] == 2:
            bad_allowed.append((K, s, a, j, row, "digit 2 on quiet row"))
        n_quiet_rows += 1
        n_quiet_rows_sp1 += (row >= s + 1)
        G, G2, y, mm = g[p], g[p + 1], dg[p], m[p]
        D = Delta[p]
        if not (0 <= G <= mm - 1):
            bad_bound.append((K, s, a, j, row, G, mm))
        if not (0 <= G2 <= mm - 1):
            bad_bound.append((K, s, a, j, row, G2, mm, "out"))
        if not (G <= y + 3 * G2 <= G + 2 * mm):
            bad_ineq.append((K, s, a, j, row))
        if (G, y, G2) not in AL(mm):
            bad_allowed.append((K, s, a, j, row, mm, G, y, G2, D))
        obs[mm][(G, y, G2)] += 1
        obs_s[s][mm][(G, y, G2)] += 1
        if mm == 2:
            trans2[(G, D, y, G2)] += 1
            trans2_s[s][(G, D, y, G2)] += 1
            if G == 1 and G2 == 0 and not (D == 0 and y == 1):
                bad_death.append((K, s, a, j, row, D, y))
P("series sum == oracle:", n_sum, " series digits == oracle:", n_dig, "of", len(ch))
P("quiet rows examined: %d (of which rows >= s+1: %d)" % (n_quiet_rows, n_quiet_rows_sp1))
P("B4 bound violations on quiet rows:", len(bad_bound), bad_bound[:3])
P("inequality G <= y+3G' <= G+2m violations:", len(bad_ineq), bad_ineq[:3])
P("quiet-row transitions outside the allowed set:", len(bad_allowed), bad_allowed[:3])
P("2-term carry deaths (1->0) not at (Delta=0, y=1):", len(bad_death), bad_death[:3])
P("charts with rows 0..s+1 free of 2 (A09's definition): %d, with (Gamma_{s+1},Gamma_{s+2})=(0,1): %d" % (quiet_sp1, quiet_sp1_ok))
P("charts with no digit 2 in all %d positions: %d" % (Pp, quiet_strict))
P("2-term transitions (G, Delta, y, G') -> count:", sorted(trans2.items()))
P("  A09's seven:", two_term, " subset check:", set(trans2) <= set(two_term))
P("observed/allowed quiet-row transitions by m (all s):")
for mm in sorted(obs):
    gv = Counter()
    for (G, y, G2), c in obs[mm].items():
        gv[G] += c
    P("   m=%d: %d/%d  rows by Gamma_r: %s" % (mm, len(obs[mm]), len(AL(mm)), dict(sorted(gv.items()))))
P("per s: charts, charts with rows 0..s+1 quiet, quiet rows >= s+1 examined, transitions by m (observed/allowed):")
for s in sorted(obs_s):
    rows_sp1 = sum(c for mm in obs_s[s] for c in obs_s[s][mm].values())
    P("   s=%d: %d charts, %d quiet thr. s+1, %d quiet rows>=s+1, by m: %s" % (
        s, per_s[s]["charts"], per_s[s]["rows0..s+1 quiet"], rows_sp1,
        {mm: "%d/%d" % (len(obs_s[s][mm]), len(AL(mm))) for mm in sorted(obs_s[s])}))
    P("      2-term transitions:", sorted(trans2_s[s].items()))
P("time %.1fs" % (time.time() - t0))
out.close()

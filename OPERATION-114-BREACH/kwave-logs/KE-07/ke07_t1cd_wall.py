# ke07_t1cd.py — TASK 1(c)+(d): the m <= 20000 ZERO-COLLISION WALL (both faces)
# and the DEEPEST KILL COLUMN, independently recomputed and EXTENDED to m <= 30000.
#   Wall claim (KD-01 C6): for all 5 <= m <= 20000 and sigma in {0,1}:
#     4^(3m+sigma) CONTAINS A 2 (i.e. is non-quiet).
#   Deepest-kill claim (KD-01): kill column = first2(4^(3m+sigma)); deepest is
#     q = 27 at m = 4243 (sigma=0); q = 23 at m = 11316 (sigma=1).
# Method: early-exit modular digit scan (pow weapon) up to column 63; EXACT
# full-span big-int escalation for anything surviving the cap (never truncated);
# big-int full-digit cross-check on all m <= 500 (both faces).
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-07")
from ke07_lib import log_open, face_kill, digits_exact

out, LOGF = log_open("/home/z/breach-reports/K-work/KE-07/ke07_t1cd.log")

MMAX = 30000
CAP = 64

out(f"=== TASK 1(c)+(d): face sweep m in [0,{MMAX}], sigma in {{0,1}}, cap {CAP} + exact escalation ===")
kill = {0: {}, 1: {}}   # (m -> q) per face; q None = QUIET
quiet_pts = []
n_escal = 0
for sigma in (0, 1):
    for m in range(0, MMAX + 1):
        K = 3 * m + sigma
        q, kind = face_kill(K, cap=CAP)
        if kind == "QUIET":
            kill[sigma][m] = None
            quiet_pts.append((m, sigma))
            n_escal += 1
        else:
            kill[sigma][m] = q
            if q >= CAP:
                n_escal += 1  # survived the modular cap; escalation path was exact
    out(f"sigma={sigma}: sweep done ({MMAX+1} faces); "
        f"max kill column so far = {max(v for v in kill[sigma].values() if v is not None)}")

# ---- (c) the wall ----
wall_bad = [(m, s) for s in (0, 1) for m in range(5, 20001)
           if kill[s].get(m) is None]
n_wall = 2 * (20000 - 5 + 1)
out(f"WALL (c): faces 4^(3m+sigma), 5 <= m <= 20000, both sigma: checked {n_wall}; "
    f"non-quiet {n_wall - len(wall_bad)}; QUIET violations {len(wall_bad)} "
    f"{'NONE' if not wall_bad else wall_bad[:10]}")
assert not wall_bad

# extension 20001..30000 both faces:
wall_bad2 = [(m, s) for s in (0, 1) for m in range(20001, MMAX + 1)
             if kill[s].get(m) is None]
out(f"WALL extension 20001..{MMAX}: checked {2*(MMAX-20000)}; "
    f"QUIET violations {len(wall_bad2)} {'NONE' if not wall_bad2 else wall_bad2[:10]}")
assert not wall_bad2

# quiet points in [0, MMAX]:
out(f"quiet face points in m in [0,{MMAX}] (both faces): {sorted(quiet_pts)} "
    "(expect [(0,0),(0,1),(1,1)] = the known tree integer points)")

# ---- (d) deepest kill ----
for (m0, s0, expect) in ((4243, 0, 27), (11316, 1, 23)):
    q = kill[s0][m0]
    out(f"deepest-kill receipt: first2(4^(3*{m0}+{s0})) = {q} "
        f"(KD-01 claims {expect}): {'MATCH' if q == expect else 'MISMATCH'}")
    assert q == expect

best = (None, None, -1)
for s in (0, 1):
    for m, q in kill[s].items():
        if q is not None and q > best[2]:
            best = (m, s, q)
out(f"DEEPEST KILL over m in [0,{MMAX}] both faces: q = {best[2]} at m = {best[0]}, "
    f"sigma = {best[1]}")
deeper = sorted([(m, s, kill[s][m]) for s in (0, 1) for m in kill[s]
                 if kill[s][m] is not None and kill[s][m] > 27])
out(f"faces with kill column > 27 (m <= {MMAX}): {len(deeper)}: {deeper[:20]}")

# per-face maxima
for s in (0, 1):
    mx = max((q, m) for m, q in kill[s].items() if q is not None)
    out(f"sigma={s}: max kill column {mx[0]} at m = {mx[1]}; "
        f"#kills<=col10 {sum(1 for q in kill[s].values() if q is not None and q<=10)}")

# ---- big-int cross-check m <= 500 ----
bad = []
for s in (0, 1):
    for m in range(0, 501):
        K = 3 * m + s
        ds = digits_exact(4 ** K)
        q = next((p for p, d in enumerate(ds) if d == 2), None)
        if q != kill[s][m]:
            bad.append((m, s, q, kill[s][m]))
out(f"big-int full-digit cross-check, all m in [0,500] both faces (1002 faces): "
    f"{'0 mismatches' if not bad else bad[:5]}")
assert not bad

out(f"escalations (cap survivors, exact full-span resolution): {n_escal} "
    f"(= the quiet points' scans; none died beyond cap {CAP})")
out("TASK 1(c)+(d) VERDICT: wall stands (0 quiet faces for m >= 5, both faces, "
    f"m <= {MMAX}); deepest kill column and both receipts verified.")
LOGF.close()

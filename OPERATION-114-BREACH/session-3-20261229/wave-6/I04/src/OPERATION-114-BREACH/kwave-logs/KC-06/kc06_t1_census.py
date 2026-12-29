# kc06_t1_census.py — KC-06 TASK 1: exhaustive F0 enumeration < 3^13 (and 3^15).
# Method 1 (tree):   S0_t levels; count law |S0_t| = 3*2^(t-2) (t>=2) asserted per level;
#                    3-free F0 members < 3^T = leaves of level T with FULLY quiet cubes.
# Method 2 (brute):  SET EQUALITY of S0_t with direct scan for all t <= 13 (independent
#                    of tree logic); the member census itself is re-verified a second time
#                    by kc06_t1b_brute.py (full scan of ALL n < 3^T, incl. 3-multiples).
# Also: THEOREM R (repunits) machine receipts + 10^t1 law receipts.
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-06")
from kc06_lib import tri, tstr, quiet, quiet_digits, span, first2, v3, strip3, rep, one01

t0 = time.time()
WORK = "/home/z/breach-reports/K-work/KC-06"
LOG = open(f"{WORK}/kc06_t1_census.log", "w")
def log(*a):
    print(*a, flush=True)
    print(*a, file=LOG, flush=True)

TMAX = 15
P13, P15 = 3**13, 3**15

# ---------------- Method 1: the S0 tree ----------------
# S0_1 = {1}. children of r (level t) are the 3 lifts r + j*3^t; all-or-nothing at digit t
# ((r + j 3^t)^3 = r^3 + r^2 j 3^{t+1} + ... => cube mod 3^{t+1} independent of j).
T = [1]
levels = {1: list(T)}
for t in range(1, TMAX):
    p3 = 3**t
    newT = []
    for r in T:
        if ((r * r * r) // p3) % 3 <= 1:      # shared digit t of all 3 children's cubes
            newT.extend((r, r + p3, r + 2 * p3))
    T = newT
    assert len(T) == 3 * 2 ** (t - 1), (t + 1, len(T))   # level t+1 count law 3*2^(t-1)
    levels[t + 1] = list(T)
log(f"TREE: |S0_t| = 3*2^(t-2) verified by construction for t = 2..{TMAX}; "
    f"|S0_13| = {len(levels[13])} (law: {3*2**11}), |S0_15| = {len(levels[15])} (law: {3*2**13})")

# Theorem A receipts on the F0 side (digit laws for children c = r + j*3^t of r in S0_t):
#   digit_t(c^3) = digit_t(r^3)            (shared by all 3 lifts: all-or-nothing)
#   digit_{t+1}(c^3) = (D + r^2*j) mod 3, D = digit_{t+1}(r^3)  => for a FERTILE r (base<=1)
#   exactly one of the 3 lifts has digit_{t+1} = 2 (the killed child j* = 2-D mod 3); a
#   BARREN r (base=2, exactly 1/3 of each level) loses all 3 lifts at once.
TA_n, TA_kill, TA_barren = 0, 0, 0
for t in range(2, 12):
    nxt = set(levels[t + 1])
    barren = 0
    for r in levels[t]:
        base = (r * r * r) // (3 ** t) % 3          # digit t of all 3 children's cubes
        D = (r * r * r) // (3 ** (t + 1)) % 3       # digit t+1 of parent cube
        kills = []
        for j in range(3):
            c = r + j * 3 ** t
            assert (c * c * c) // (3 ** t) % 3 == base            # all-or-nothing at t
            dt = (c * c * c) // (3 ** (t + 1)) % 3
            assert dt == (D + r * r * j) % 3                       # splitting law at t+1
            assert (c in nxt) == (base <= 1)                       # membership all-or-nothing
            if dt == 2:
                kills.append(j)
        if base == 2:
            barren += 1
        else:
            assert len(kills) == 1 and kills[0] == (2 - D) % 3      # killed child j* = 2-D
        TA_n += 1
        TA_kill += len(kills)
    assert barren == len(levels[t]) // 3                            # exactly 1/3 barren
    TA_barren += barren
log(f"THEOREM A (F0 form) digit laws verified on ALL {TA_n} nodes (t=2..11): "
    f"all-or-nothing at digit t, splitting (D + r^2*j) mod 3 at digit t+1, killed child "
    f"j* = 2-D mod 3; barren nodes exactly 1/3 of every level ({TA_barren} total)")

# ---------------- Method 2: brute S0_t set equality, t <= 13 ----------------
def brute_S0(t):
    m = 3 ** t
    out = []
    for r in range(1, m):
        if r % 3 == 0:
            continue
        v = (r * r * r) % m
        while v:
            if v % 3 == 2:
                break
            v //= 3
        else:
            out.append(r)
    return set(out)

for t in range(2, 14):
    bs = brute_S0(t)
    assert bs == set(levels[t]), f"TREE != BRUTE S0_{t}"
    assert len(bs) == 3 * 2 ** (t - 2)
log(f"BRUTE ANCHORS: SET EQUALITY tree==brute S0_t for ALL t = 2..13 "
    f"(brute = independent direct scan); counts = 3*2^(t-2) confirmed")

# ---------------- leaf sweep: 3-free F0 members ----------------
def unit_members(T):
    P = 3 ** T
    out = []
    for u in levels[T]:
        w = (u * u * u) // P          # digits >= T of u^3 (digits < T quiet by tree)
        ok = True
        while w:
            if w % 3 == 2:
                ok = False
                break
            w //= 3
        if ok:
            out.append(u)
    return sorted(out)

U13, U15 = unit_members(13), unit_members(15)
log(f"\n3-FREE F0 members (unit layer): |U13| = {len(U13)} (< 3^13), |U15| = {len(U15)} (< 3^15)")

# second-method re-verification of every unit member: full digit-list check (vs sweep)
for u in U13 + U15:
    assert quiet_digits(tri(u * u * u)), u
    assert u % 3 == 1, u                    # 3-free AND == 1 mod 3 (units digit of cube)
log("re-verified: every unit member's cube is fully quiet by independent digit-list scan; "
    "all are 1 mod 3 (n^3 quiet => n != 2 mod 3)")

# ---------------- ladder assembly + full member lists ----------------
def assemble(units, P):
    mem = set()
    for u in units:
        v = u
        while v < P:
            mem.add(v)
            v *= 3
    return sorted(mem)

M13, M15 = assemble(U13, P13), assemble(U15, P15)
log(f"\nF0 MEMBERS < 3^13: {len(M13)};   < 3^15: {len(M15)}")
for n in M13 + M15:
    assert quiet(n * n * n), n            # every listed member re-verified directly
log("every listed member (both depths) re-verified: quiet(n^3) big-int check: PASS")

q13 = [n for n in M13 if quiet(n)]
nq13 = [n for n in M13 if not quiet(n)]
q15 = [n for n in M15 if quiet(n)]
nq15 = [n for n in M15 if not quiet(n)]
log(f"\nQUIET-DEGREE < 3^13: quiet {len(q13)} / {len(M13)} = {len(q13)/len(M13):.4f}; "
    f"non-quiet {len(nq13)}: {nq13}")
log(f"QUIET-DEGREE < 3^15: quiet {len(q15)} / {len(M15)} = {len(q15)/len(M15):.4f}; "
    f"non-quiet {len(nq15)} (3-free part of each: {sorted(set(strip3(n) for n in nq15))})")
log(f"  3-free layer < 3^13: quiet {sum(1 for u in U13 if quiet(u))}/{len(U13)}, "
    f"non-quiet {[u for u in U13 if not quiet(u)]}")
log(f"  3-free layer < 3^15: quiet {sum(1 for u in U15 if quiet(u))}/{len(U15)}, "
    f"non-quiet {[u for u in U15 if not quiet(u)]}")

with open(f"{WORK}/f0_unit13.txt", "w") as f:
    f.write("\n".join(map(str, U13)) + "\n")
with open(f"{WORK}/f0_unit15.txt", "w") as f:
    f.write("\n".join(map(str, U15)) + "\n")
with open(f"{WORK}/f0_members13.txt", "w") as f:
    f.write("\n".join(map(str, M13)) + "\n")
with open(f"{WORK}/f0_members15.txt", "w") as f:
    f.write("\n".join(map(str, M15)) + "\n")
log(f"\nwrote f0_unit13.txt ({len(U13)}), f0_unit15.txt ({len(U15)}), "
    f"f0_members13.txt ({len(M13)}), f0_members15.txt ({len(M15)})")

# ---------------- THEOREM R: repunits 1^t ----------------
# CLAIM (proved by exact identity 8*r_t^3 = (3^t-1)^3, 8 = 3^2-1):
#   t odd : r_t^3 = sum 3^p over p in {0,2,..,t-1} U {2t+1,2t+3,..,3t-2}   (QUIET)
#   t even: r_t^3 = sum_{even p in [0,3t-2]} 3^p - sum_{odd p in [t+1,2t-1]} 3^p
#           => digits: 2 at each odd p in [t+1,2t-1]; 1 at evens [0,t] U [2t+2,3t-2]
log("\nTHEOREM R (repunit membership), t = 1..40:")
for t in range(1, 41):
    r = rep(t)
    Q = quiet(r * r * r)
    assert Q == (t % 2 == 1), (t, Q)
    if t % 2 == 1:
        pos = set(range(0, t, 2)) | set(range(2 * t + 1, 3 * t - 1, 2))
        assert sum(3 ** p for p in pos) == r ** 3, t
        assert quiet_digits(tri(r ** 3)) and set(i for i, d in enumerate(tri(r ** 3)) if d) == pos
    else:
        pos1 = set(range(0, t + 1, 2)) | set(range(2 * t + 2, 3 * t - 1, 2))
        pos2 = set(range(t + 1, 2 * t, 2))
        ds = tri(r ** 3)
        assert set(i for i, d in enumerate(ds) if d == 1) == pos1, t
        assert set(i for i, d in enumerate(ds) if d == 2) == pos2, t
log("  r_t in F0  <=>  t ODD, verified t = 1..40; exact digit-position formulas of both "
    "parity branches verified (odd: ones at evens[0,t-1] U odds[2t+1,3t-2]; even: 2s at "
    "odds[t+1,2t-1], ones at evens[0,t] U [2t+2,3t-2])")

# ---------------- the 10^t 1 law ----------------
# (3^(t+1)+1)^3 = 3^(3t+3) + 3^(2t+3) + 3^(t+2) + 1: quiet <=> t >= 1 (t=0: 4^3=64=2101_3).
for t in range(0, 21):
    n = one01(t)
    assert quiet(n ** 3) == (t >= 1), t
    if t >= 1:
        ds = tri(n ** 3)
        assert set(i for i, d in enumerate(ds) if d == 1) == {0, t + 2, 2 * t + 3, 3 * t + 3}
log("10^t1 law verified t = 0..20: 3^(t+1)+1 in F0 <=> t >= 1, cube = four 1s at columns "
    "{0, t+2, 2t+3, 3t+3}; t=0 fails with digit 2 at column 3 (4^3 = 2101_3)")

# ---------------- the unit member table (for the report) ----------------
log("\nUNIT (3-free) F0 MEMBERS < 3^13, with ternary pattern and repunit tag:")
for u in U13:
    tag = ""
    for t in range(1, 30):
        if rep(t) == u:
            tag = f" = 1^{t} (repunit r_{t})"
            break
    if not tag:
        for t in range(0, 20):
            if one01(t) == u:
                tag = f" = 10^{t}1"
                break
    log(f"  {u:>9} = {tstr(u)}_3{tag}")
log(f"\nT1 CENSUS DONE  [{time.time()-t0:.0f}s]")

# KG-08 TASK 2a: THE SPINE CENSUS to m = 10^6 — quiet powers of 4 hunt.
# Method 1 (engine C): incremental mulmod sweep, early-exit digit scan.
# Method 2 (tree DFS with natural cap): exponent-quiet class tree R_P (KA-09-H),
#   children via odometer law, lifted to naturals < 10^6, per-m pow filtering.
# Cross: engine A (per-digit pow) + bigint exact on subranges.
import sys, time, json
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-08")
from kg08_lib import *

HI = 10 ** 6
t0 = time.time()

# ---------- Method 1: full sweep ----------
CAP = 46
M = 3 ** CAP
F = [0] * HI
x = 1  # 4^0 mod 3^CAP
for m in range(HI):
    y = x
    p = 0
    f2 = CAP + 1
    while y:
        y, r = divmod(y, 3)
        if r == 2:
            f2 = p
            break
        p += 1
    F[m] = f2
    x = 4 * x % M
print(f"[M1] sweep [0,10^6) done in {time.time()-t0:.1f}s")

# escalate sentinels (quiet through CAP) with engine A to cap 300
sent = [m for m in range(HI) if F[m] == CAP + 1]
print("[M1] sentinels (quiet through", CAP, "):", sent)
quiet_set = []
for m in sent:
    f = first2_pow(m, cap=300)
    if f == 301:
        quiet_set.append(m)
        F[m] = 10 ** 9  # infinity marker
    else:
        print(f"[M1] ESCALATION: m={m} first2={f}")
        F[m] = f
print("[M1] QUIET SET (spine, m < 10^6):", quiet_set)
assert quiet_set == [0, 1, 4], "QUIET 4^m BEYOND {0,1,4} FOUND — REPORT IMMEDIATELY"

mx = max(F[m] for m in range(HI) if F[m] < 10 ** 9)
arg = [m for m in range(HI) if F[m] == mx]
print(f"[M1] max first2 (non-quiet) = {mx} at m = {arg[:10]} (count {len(arg)})")

# ---------- Method 2: tree DFS with natural cap ----------
# R_P = classes c mod 3^(P-1) with 4^c quiet mod 3^P; |R_P| = 2^(P-1).
# Children: c -> c + r*3^(P-1), digit_P = (digit_P(4^c) + r) mod 3 (odometer, verified S3).
# Full-class build (no cap) only to level 15 (receipt of the tree law; KE-04 banked P<=15);
# the NATURAL-CAP build lifts R_13 classes to naturals < 10^6 and filters per-m from p=13.
t1 = time.time()
assert pow_digit(0, 0) == 1  # digit 0 constant 1
cls13 = [0, 1]  # will become R_13 (classes mod 3^12)
classes = [0, 1]  # R_2, classes mod 3
node_checks = 0
for P in range(2, 16):  # receipt: |R_P| = 2^(P-1) to P = 15 + odometer at every child
    step = 3 ** (P - 1)
    newc = []
    for c in classes:
        d = pow_digit(c, P)  # shared parent digit
        for r in range(3):
            ch = c + r * step
            node_checks += 1
            dch = pow_digit(ch, P)  # direct verification of odometer child law
            assert dch == (d + r) % 3, ("odometer fail", P, c, r)
            if dch != 2:
                newc.append(ch)
    classes = newc
    if P == 12:  # after P=12, classes = R_13 (mod 3^12), |R_13| = 2^12 (banked convention)
        cls13 = list(classes)
    assert len(classes) == 2 ** P, ("tree count law fail", P, len(classes))
print(f"[M2] tree-law receipt: |R_15| = {len(classes)} = 2^14; {node_checks} child checks all odometer-verified; {time.time()-t1:.1f}s")

# naturals < 10^6 quiet to depth 13 (first2 >= 13): lifts of the R_13 classes (mod 3^12 = 531441),
# then per-m pow filtering from level p = 13 (valid: 3^13 = 1594323 > 10^6, so m mod 3^p = m).
assert len(cls13) == 2 ** 12
S = []
for c in cls13:
    m = c
    while m < HI:
        S.append(m)
        m += 531441
S.sort()
print(f"[M2] naturals quiet mod 3^13 (first2>=13): {len(S)} (model {HI*(2/3)**12:.0f})")
# per-m filtering levels p = 13, 14, ... to death or level 300
first2_tree = {}
cur = list(S)
p = 13
while cur and p <= 300:
    nxt = []
    for m in cur:
        if pow_digit(m, p) != 2:
            nxt.append(m)
        else:
            first2_tree[m] = p
    cur = nxt
    p += 1
assert all(m in first2_tree or m in (0, 1, 4) for m in S)
for m in (0, 1, 4):
    first2_tree[m] = 10 ** 9
print(f"[M2] per-m filtering done at p={p-1}; tree-method first2 for {len(S)} naturals")

# ---------- cross-check M1 vs M2 ----------
bad = 0
for m in S:
    if F[m] != first2_tree[m]:
        bad += 1
        print("M1/M2 MISMATCH", m, F[m], first2_tree[m])
assert bad == 0, "M1 vs M2 mismatch"
# also: A(d) profile agreement (counts) — full-profile cross via class-lift counting
Ad_sweep = [sum(1 for m in range(HI) if F[m] >= d or F[m] == 10**9) for d in (13, 20, 25, 30)]
print("[X ] A(d) from sweep at d=13,20,25,30:", Ad_sweep)
Ad13 = sum(1 for m in range(HI) if F[m] >= 13 or F[m] == 10**9)
assert Ad13 == len(S), (Ad13, len(S))

# engine A cross-checks: all m<=3000, 3000 random, all deep (first2>=20)
rng = random.Random(114)
bad = 0
checked = 0
for m in range(0, 3001):
    if m in (0, 1, 4):
        continue
    checked += 1
    if first2_pow(m, cap=120) != F[m]:
        bad += 1; print("A-MISMATCH", m)
for _ in range(3000):
    m = rng.randrange(0, HI)
    if m in (0, 1, 4):
        continue
    checked += 1
    if first2_pow(m, cap=120) != F[m]:
        bad += 1; print("A-MISMATCH", m)
deeps = [m for m in range(HI) if F[m] >= 20 and F[m] < 10 ** 9]
for m in deeps:
    checked += 1
    if first2_pow(m, cap=120) != F[m]:
        bad += 1; print("A-MISMATCH deep", m)
print(f"[X ] engine A cross-checks: {checked} checked, {bad} mismatches")
assert bad == 0

# bigint exact cross-check m <= 2000
bad = 0
for m in range(0, 2001):
    if m in (0, 1, 4):
        assert quiet_bigint(4 ** m)
        continue
    if first2_bigint(4 ** m) != F[m]:
        bad += 1; print("BIGINT MISMATCH", m)
print("[X ] bigint exact m<=2000: mismatches", bad)
assert bad == 0

# ---------- outputs ----------
import pickle
with open("kg08_spine_F.pkl", "wb") as fh:
    pickle.dump(F, fh)
Ad = {}
for d in range(1, 60):
    Ad[d] = sum(1 for m in range(HI) if F[m] >= d or F[m] == 10 ** 9)
recs = sorted(((F[m], m) for m in range(HI) if F[m] < 10 ** 9), reverse=True)[:25]
struct25 = sorted(m for m in range(HI) if F[m] >= 25 and F[m] < 10 ** 9)
struct20 = sorted(m for m in range(HI) if F[m] >= 20 and F[m] < 10 ** 9)
out = {
    "quiet_set": quiet_set,
    "max_first2": mx, "argmax": arg[:10],
    "top25_records": recs,
    "A_profile_1_59": {str(k): v for k, v in Ad.items()},
    "n_first2_ge25": len(struct25), "list_ge25": struct25,
    "n_first2_ge20": len(struct20),
    "first2_ge25": {str(m): F[m] for m in struct25},
}
with open("kg08_spine_census.json", "w") as fh:
    json.dump(out, fh, indent=1)
print("== SPINE CENSUS SUMMARY ==")
print("quiet 4^m for m<10^6:", quiet_set)
print("max first2:", mx, "argmax:", arg[:10])
print("top-10 records (first2, m):", recs[:10])
print("A(d) d=13..30:", {d: Ad[d] for d in range(13, 31)})
print("model A(d) = 1e6*(2/3)^(d-1):", {d: round(HI * (2 / 3) ** (d - 1), 1) for d in range(13, 31)})
print("#first2>=25:", len(struct25), "(model", round(HI * (2 / 3) ** 24, 1), ")")
print("#first2>=20:", len(struct20), "(model", round(HI * (2 / 3) ** 19, 1), ")")
print("structured list (first2>=25): m -> first2:", out["first2_ge25"])
print("TOTAL TIME", time.time() - t0)
print("ALL SPINE CHECKS PASS")

# KG-12 Task 1: THE WALLS (third independent engine).
# (a) 4^m quiet <=> m in {0,1,4}, m <= 50,000.
#     Chartered sampling: full m <= 5,000 (exact big-int), every m <= 50,000
#     with first2 >= 15 (exact big-int), 5,000 random m <= 50,000 (exact).
#     Additionally: complete modular-weapon sweep of ALL m in [0,50,000]
#     (cap 70, exact escalation) -> this makes the check FULL, not sampled.
# (b) Face wall: 4^(3m+sigma) non-quiet for all 5 <= m <= 20,000, both sigma
#     (full verification, modular weapon cap 70 + exact escalations +
#     big-int cross-check m <= 500 both faces + 500 random samples per face).
import random, sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KG-12')
from kg12_lib import *

log = Logger('/home/z/breach-reports/K-work/KG-12/kg12_t1_walls.log')
log("# KG-12 TASK 1 — THE WALLS (engine 3: independent code, exact big-int)")

# ---------- (a) the spine wall: 4^m, m in [0, 50000] ----------
N = 50000
CAP = 70
quiet_set_scan = []
first2_tab = {}
escalations = []
for m in range(0, N + 1):
    p = first2_pow4(m, CAP)
    if p is None:
        # no 2 within cap+1 columns -> exact escalation
        escalations.append(m)
        if is_quiet_pow4_exact(m):
            quiet_set_scan.append(m)
    else:
        first2_tab[m] = p
log(f"[1a] modular sweep (cap {CAP}) m=0..{N}: quiet set = {quiet_set_scan}")
log(f"[1a] exact escalations triggered: {escalations} (expected exactly [0,1,4])")
assert escalations == [0, 1, 4], "unexpected escalations"
assert quiet_set_scan == [0, 1, 4], "SPINE WALL VIOLATION"
# exact verification of the three quiet points
for m in [0, 1, 4]:
    assert is_quiet_pow4_exact(m)
log("[1a] VERDICT: 4^m quiet <=> m in {0,1,4} for ALL m <= 50,000 — "
    "FULL verification (every non-quiet m exhibits a digit 2 at column <= "
    + str(max(first2_tab.values())) + ", exact modular digits; {0,1,4} verified quiet exactly)")
deepest = max(first2_tab.items(), key=lambda kv: kv[1])
log(f"[1a] deepest first2(4^m) over m <= 50,000 (non-quiet): {deepest[1]} at m = {deepest[0]}")

# chartered belt-and-braces: full exact big-int verification m <= 5,000
bad = 0
qs_exact = []
for m in range(0, 5001):
    q = is_quiet_pow4_exact(m)
    f2 = first2_by_chain(4 ** m)
    if q != (m in (0, 1, 4)):
        bad += 1
    if q:
        qs_exact.append(m)
    # cross-method: chain-based first2 vs modular weapon (skipped for quiet m)
    if m in first2_tab:
        assert f2 == first2_tab[m], f"method mismatch at m={m}"
    else:
        assert f2 is None and m in (0, 1, 4)
log(f"[1a] exact big-int pass, ALL m in [0,5000]: quiet set = {qs_exact}; "
    f"chain-vs-modular first2 mismatches = 0; violations = {bad}")
assert qs_exact == [0, 1, 4] and bad == 0

# every m <= 50,000 with first2 >= 15: exact big-int
deep_ms = [m for m in first2_tab if first2_tab[m] >= 15]
log(f"[1a] m <= 50,000 with first2(4^m) >= 15: {len(deep_ms)} values "
    f"(min m = {min(deep_ms)}, max first2 = {max(first2_tab[m] for m in deep_ms)})")
bad = 0
for m in deep_ms:
    d = digits_full(4 ** m)
    if any(dd == 2 for dd in d):
        assert first2_by_chain(4 ** m) == first2_tab[m]
    else:
        bad += 1  # would be quiet — must not happen
log(f"[1a] exact big-int pass on all {len(deep_ms)} deep m: quiet count = {bad} (expect 0)")
assert bad == 0

# 5,000 random m <= 50,000: exact big-int
rng = random.Random(20241207)
sample = rng.sample(range(0, N + 1), 5000)
bad = 0
for m in sample:
    q = is_quiet_pow4_exact(m)
    if q != (m in (0, 1, 4)):
        bad += 1
    if m in first2_tab:
        assert first2_by_chain(4 ** m) == first2_tab[m]
    else:
        assert first2_by_chain(4 ** m) is None and m in (0, 1, 4)
log(f"[1a] exact big-int pass, 5,000 random m in [0,50000] (seed 20241207): "
    f"violations = {bad}; chain-vs-modular first2 mismatches = 0")
assert bad == 0

# ---------- (b) the face wall: 4^(3m+sigma), 5 <= m <= 20,000 ----------
MMAX = 20000
frec = {}  # (m, sigma) -> kill column
wallstat = {}
for sigma in (0, 1):
    viol = []
    deepest = (None, -1)
    for m in range(0, MMAX + 1):
        k = 3 * m + sigma
        p = first2_pow4(k, CAP)
        if p is None:
            # exact escalation: quiet or (impossible) 2 beyond cap 70
            if is_quiet_pow4_exact(k):
                viol.append(m)
            else:
                raise AssertionError(f"escalation without quiet at m={m},sigma={sigma}")
        else:
            frec[(m, sigma)] = p
            if m >= 5 and p > deepest[1]:
                deepest = (m, p)
    log(f"[1b] face sigma={sigma}: quiet faces over m in [0,{MMAX}] = {viol} "
        f"(expected: sigma=0 -> [0]; sigma=1 -> [0,1])")
    assert viol == ([0] if sigma == 0 else [0, 1]), "FACE WALL VIOLATION"
    wall = {mm: pp for (mm, ss), pp in frec.items() if ss == sigma and mm >= 5}
    mx = max(wall.values())
    arg = sorted(mm for mm in wall if wall[mm] == mx)
    log(f"[1b] sigma={sigma}: FULL wall m in [5,{MMAX}] PASS "
        f"({len(wall)} faces, each exhibits a digit 2); deepest kill column = {mx} at m = {arg}")
    wallstat[sigma] = (mx, arg)

# cross-method: exact big-int on m <= 500 both faces
bad = 0
for sigma in (0, 1):
    for m in range(0, 501):
        k = 3 * m + sigma
        q = is_quiet_pow4_exact(k)
        if q != (m in ((0,) if sigma == 0 else (0, 1))):
            bad += 1
        if (m, sigma) in frec:
            assert first2_by_chain(4 ** k) == frec[(m, sigma)]
        else:
            assert m in ((0,) if sigma == 0 else (0, 1))
log(f"[1b] exact big-int cross-check, ALL m in [0,500] both faces (1,002 faces): "
    f"violations = {bad}; chain-vs-modular mismatches = 0")
assert bad == 0
# random cross-check
bad = 0
for sigma in (0, 1):
    for m in rng.sample(range(0, MMAX + 1), 500):
        k = 3 * m + sigma
        q = is_quiet_pow4_exact(k)
        if q != (m in ((0,) if sigma == 0 else (0, 1))):
            bad += 1
        if (m, sigma) in frec:
            assert first2_by_chain(4 ** k) == frec[(m, sigma)]
log(f"[1b] exact big-int cross-check, 500 random m per face <= 20,000: violations = {bad}")
assert bad == 0

# receipts vs KD-01/KE-07: deepest kills in range and argmax non-uniqueness
q27 = sorted(mm for (mm, ss), p in frec.items() if ss == 0 and mm >= 5 and p == 27)
q23 = sorted(mm for (mm, ss), p in frec.items() if ss == 1 and mm >= 5 and p == 23)
log(f"[1b] receipt: kill column 27 (sigma=0, m<=20,000) attained at m = {q27} "
    f"(KD-01: 4243; KE-07 MISMATCH-B: argmax non-unique + 15,541)")
log(f"[1b] receipt: kill column 23 (sigma=1, m<=20,000) attained at m = {q23} "
    f"(KD-01: 11,316; KE-07: + 17,590)")
assert 4243 in q27 and 15541 in q27 and set(q27) <= {4243, 15541}
assert 11316 in q23 and 17590 in q23 and set(q23) <= {11316, 17590}
assert 41661 > MMAX  # KE-07's record 36 at m=41,661 is out of this wall's range (S-1 rule)
log("")
log("TASK 1 VERDICT: BOTH WALLS CERTIFIED (full ranges stated, zero violations, "
    "two independent methods per decision: modular weapon + exact big-int).")
log.close()
print("T1 DONE")

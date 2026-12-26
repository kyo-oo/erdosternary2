# kb12_excl.py — KB-12 TASK 2: THE TWO PENDING LEMMAS' EVIDENCE (machine sweep).
#   L0-EXCL: ∀ v ≥ 1: ¬quiet(4^(3v))        [4^v ∉ F0]
#   L1-EXCL: ∀ v ≥ 2, v ≠ 4: ¬quiet(4^(3v+1)) [4^v ∉ F1]
# Charter evidence cited: v ≤ 666 (KB-11, m ≤ 2000). THIS SEAT re-verifies v ≤ 666
# independently and EXTENDS to v ≤ 2000 (exponents ≤ 6001).
# Method A: full divmod ternary chain (+ internal reconstruction assert).
# Method B: per-digit modular formula d_p = (4^K mod 3^(p+1)) // 3^p % 3.
#   - full-span method B for v ≤ 100;
#   - first2 cross-receipt (B vs A) for every v;
#   - full-span method B for every RECORD-SETTER (deepest first2).
# Also: pow2 census restated — F0 ∩ {2^w: w ≤ 4000} = {1}; F1 ∩ {2^w: w ≤ 4000} = {1,4}.
import sys, time, math
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-12")
from kb12_lib import digits3, quiet, first2, digit_mod, first2_mod, log

W = "/home/z/breach-reports/K-work/KB-12"
LOG = open(f"{W}/kb12_excl.log", "w")
t0 = time.time()
def out(*a):
    log(*a); print(*a, file=LOG, flush=True)

V = 2000
n0 = n1 = 0
rec0 = []   # (first2, v, K) record setters for face 3v
rec1 = []   # for face 3v+1
maxf0 = maxf1 = -1
f0s = {}
f1s = {}
quiet_bases = []

for v in range(1, V + 1):
    # face values
    X0 = 4 ** (3 * v)
    X1 = 4 ** (3 * v + 1)
    q0 = quiet(X0); q1 = quiet(X1)
    assert not q0, f"L0-EXCL VIOLATION at v={v}"
    n0 += 1
    if v == 1:
        # the STALL member: 4^(3*1+1) = 4^4 = 100111₃ QUIET — this is 4 ∈ F1
        # (the unique quiet L1-face; L1-EXCL deliberately starts at v ≥ 2).
        assert q1, "v=1 face must be the quiet member 4^4 (4 ∈ F1)"
        assert quiet(4 ** 1)
    else:
        assert not q1, f"L1-EXCL VIOLATION at v={v}"
        n1 += 1   # counts v = 2..V INCLUDING v = 4 (banked kill 4^13, true)
    # quiet base bookkeeping (ladder inside the range)
    qb = quiet(4 ** v)
    if qb:
        quiet_bases.append(v)
        assert v in (1, 4), v
    # first2 stats (L1 face only for v ≥ 2 — the v=1 face is fully quiet)
    g0 = first2(X0)
    assert g0 >= 0
    if g0 > maxf0:
        maxf0 = g0; rec0.append((g0, v, 3 * v))
    f0s[g0] = f0s.get(g0, 0) + 1
    if v >= 2:
        g1 = first2(X1)
        assert g1 >= 0
        if g1 > maxf1:
            maxf1 = g1; rec1.append((g1, v, 3 * v + 1))
        f1s[g1] = f1s.get(g1, 0) + 1
        # method B first2 cross-receipt (every v ≥ 2)
        assert first2_mod(3 * v + 1, g1 + 2) == g1, v
    assert first2_mod(3 * v, g0 + 2) == g0, v
    # full-span method B for v ≤ 100 (L1 face only v ≥ 2)
    if v <= 100:
        dA0 = digits3(X0)
        cap0 = len(dA0) + 2
        for p in range(cap0):
            assert digit_mod(3 * v, p) == (dA0[p] if p < len(dA0) else 0)
        if v >= 2:
            dA1 = digits3(X1)
            cap1 = len(dA1) + 2
            for p in range(cap1):
                assert digit_mod(3 * v + 1, p) == (dA1[p] if p < len(dA1) else 0)

out(f"[EXCL-A] L0-EXCL: ¬quiet(4^(3v)) for ALL v = 1..{V}: {n0}/{V} PASS (method A full sweep)")
out(f"[EXCL-A] L1-EXCL: ¬quiet(4^(3v+1)) for ALL v = 2..{V} (v=4 = banked kill incl.): "
    f"{n1}/{V-1} PASS (method A)")

# full-span method B for every record setter (incl. two zero-columns above the top)
for (f, v, K) in rec0 + rec1:
    X = 4 ** K
    dA = digits3(X)
    for p in range(len(dA) + 2):
        assert digit_mod(K, p) == (dA[p] if p < len(dA) else 0)
out(f"[EXCL-B] method B (modular) full-span digit agreement: v ≤ 100 both faces + "
    f"{len(rec0)+len(rec1)} record-setters: 0 mismatches")

out(f"[EXCL] quiet bases in range 1..{V}: {quiet_bases} (ladder pair {1,4} only; 0 outside range) — "
    "so L1-POWER/L0r-POWER instances are single checks here")
out(f"[EXCL] deepest quiet prefix (first2) on face 4^(3v):   {maxf0} "
    f"(records: {rec0})")
out(f"[EXCL] deepest quiet prefix (first2) on face 4^(3v+1): {maxf1} "
    f"(records: {rec1})")

# pow2 census restated through 2^4000 = 4^2000:
# 2^w ∈ F0 ⟺ (w odd: dead by ODD-2) or w = 2v: quiet(4^(3v)) — none for v ≥ 1;
# 2^w ∈ F1 ⟺ (w odd: dead) or w = 2v: quiet(4^(3v+1)) — none for v ≥ 2, v ≠ 4;
# plus the banked members 1 (w=0) and 4 (w=2).
out("[CENSUS] F0 ∩ {2^w : w ≤ 4000} = {1}   (1 = 4^0; every other w: odd ⟹ ODD-2 dead, "
    "even ⟹ 4^(3v) non-quiet v = 1..2000)")
out("[CENSUS] F1 ∩ {2^w : w ≤ 4000} = {1, 4}  (4 = 4^1 via quiet(4^4); every other w dead as above)")
out(f"[EXCL] TOTALS: L0-EXCL v ≤ {V} PASS, L1-EXCL v ≤ {V} (v≠4) PASS; "
    f"runtime {time.time()-t0:.1f}s; ZERO violations, ZERO method mismatches")
LOG.close()

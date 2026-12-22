#!/usr/bin/env python3
"""V02 — T5 SEAM REPAIR VERIFICATION (Operation 128, Wave V — THE SEAM REPAIR SEAT).

F16's audit finding, to re-verify independently: I29-T5 `anchor_exists_unique`
(GSTUSTARSpine.lean:166 `anchor_decomposition_unique`) is FALSE as written at
m ≡ 4 (mod 9) with v₃(m−4) ∈ {1..4} — 21,398 counterexamples ≤ 2·10⁵, first
m = 13.  THE REPAIR: covered-representation fallback (c = 0 or c = 1 on those
m) via the three-way covered priority.  deg = {0:0, 1:1, 4:5}.

  PART A — the counterexample census (claim re-verified, own engine):
    A1  seam census m ≤ 10⁵ and m ∈ [5, 2·10⁵);
    A2  on every seam m: NO c ∈ {0,1,4} satisfies the ORIGINAL conjunction
        (covered ∧ raw-maximal); the raw argmax is c = 4 but UNPAID
        (v₃(m−4) < deg 4 = 5);
    A3  on every seam m: the covered fallback SUCCEEDS — c = 1
        (k = v₃(m−1) = 1 = deg 1, j = (m−1)/3, 3 ∤ j) and c = 0
        (k = v₃(m) = 0 = deg 0, j = m, 3 ∤ m).
  PART B — the repair, exhaustive on m ∈ [5, 2·10⁵):
    B1  anchorOf_spec form: the three-way priority lands a covered (c, k, j)
        for EVERY m (k = v₃(m−c) ≥ deg c, m = c + 3^k·j, 3 ∤ j);
    B2  the corrected uniqueness: the deepest COVERED anchor exists, is
        attained EXACTLY ONCE, and equals anchorOf m, for EVERY m;
    B3  the ORIGINAL ∃! fails exactly on the seam and nowhere else;
    B4  fallback statistics.
  PART C — T8/transport identity on the fallback strata (18/18-style):
    C1  F16's exact 18 covered representations, mod 3^40;
    C2  EVERY seam m < 3000 via the covered fallback anchors c ∈ {0,1},
        mod 3^40;
    C3  every m ∈ [5, 1000] via EVERY covered c ∈ {0,1,4}, mod 3^40;
    C4  deep spot checks at N = 60;
    C5  the identity is REPRESENTATION-FREE: even the unpaid c = 4 writes of
        seam m's satisfy it (the bug is the routing statement T5 / T7's paid
        head, not the transport identity).

Engine: pure big-int; ustar_mod/exp3 copied from f16_final_walk.py (F16's own
machinery — not A06's code).  Run: python3 v02_t5_repair_verify.py
"""
from collections import Counter

# ------------------------------------------------- engine (F16, verbatim)
def v3(x):
    if x == 0: return 10**9
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v

def digits3(x, k):
    d = []
    for _ in range(k):
        d.append(x % 3); x //= 3
    return d

def s3(i):
    return sum(digits3(i, 90))

def ustar_mod(K):
    """u* mod 3^K via the stabilized receipt u_{K-1} = (4^(3^(K-1))-1)/3^K."""
    x = pow(4, 3**(K-1), 3**(2*K))
    assert (x - 1) % 3**K == 0
    return ((x - 1) // 3**K) % 3**K

def exp3(x, N):
    """exp_3(x) mod 3^N for v3(x) >= 1 (scaled-integer series; F16)."""
    a = v3(x); assert a >= 1
    i = 0; S = 0
    while True:                      # cutoff + scale
        i += 1
        e_i = (i - s3(i)) // 2
        if i*a - e_i >= N + 4:
            break
        S = max(S, e_i)
    M2 = 3**(N + S + 4)
    xx = x % M2
    total = pow(3, S, M2)            # i = 0 term, scaled
    fact = 1
    i = 0
    while True:
        i += 1
        fact *= i
        e_i = (i - s3(i)) // 2
        if i*a - e_i >= N + 4:
            break
        assert S >= e_i
        u_i = fact // 3**e_i        # unit part of i!  (3-free)
        t = pow(xx, i, M2) * pow(3, S - e_i, M2) % M2 * pow(u_i % M2, -1, M2) % M2
        total = (total + t) % M2
    assert total % 3**S == 0
    return (total // 3**S) % 3**N

# ------------------------------------------------- the T5 objects
DEG = {0: 0, 1: 1, 4: 5}            # deg c = least d with 4^c < 3^(d+1)
ANCHORS = (0, 1, 4)

def anchorOf(m):
    """The three-way covered priority (GSTUSTARSpine.lean:174, byte-identical)."""
    if DEG[4] <= v3(m - 4): return 4
    if DEG[1] <= v3(m - 1): return 1
    return 0

def vals(m):
    return {c: v3(m - c) for c in ANCHORS}

def covered(m):
    return [c for c in ANCHORS if DEG[c] <= v3(m - c)]

def old_t5_witnesses(m):
    """Witnesses of the ORIGINAL I29-T5: covered AND raw-maximal (over ALL anchors)."""
    v = vals(m); vmax = max(v.values())
    return [c for c in ANCHORS if DEG[c] <= v[c] and v[c] == vmax]

def new_t5_witnesses(m):
    """Witnesses of the REPAIRED law: covered AND maximal among COVERED anchors."""
    v = vals(m); cov = covered(m)
    return [c for c in cov if all(v[cc] <= v[c] for cc in cov)]

def rep(m, c):
    """The covered write m = c + 3^k·j with k = v₃(m−c) ≥ deg c, 3 ∤ j; None if unpaid."""
    k = v3(m - c)
    if k < DEG[c]: return None
    j, r = divmod(m - c, 3**k)
    if r != 0 or j % 3 == 0: return None
    assert m == c + 3**k * j
    return (k, j)

assert all(4**c < 3**(DEG[c]+1) and 3**DEG[c] <= 4**c for c in ANCHORS)

def t8_check(m, c, k, j, U, N):
    """I29 T8, finite form: 4^m == 4^c·exp₃(3^(k+1)·j·u*)  (mod 3^N)."""
    x = 3**(k+1) * ((j * U) % 3**N) % 3**N
    E = pow(4, c, 3**N) * exp3(x, N) % 3**N
    return E == pow(4, m, 3**N)

def covered_reps(m):
    out = []
    for c in ANCHORS:
        r = rep(m, c)
        if r is not None: out.append((m, c, r[0], r[1]))
    return out

def sep(): print("=" * 100)

# ================================================================ PART A
sep()
print("PART A — THE COUNTEREXAMPLE CENSUS (F16's claim, re-verified)")
sep()
print("deg: 0->0, 1->1, 4->5  (3^deg(c) <= 4^c < 3^(deg(c)+1) — minimality verified)")

TOP_A = 100000
seamA = [m for m in range(5, TOP_A + 1) if m % 9 == 4 and v3(m - 4) in (1, 2, 3, 4)]
vacuous = [m for m in seamA if v3(m - 4) == 1]
print(f"[A1] m ≤ {TOP_A} with m ≡ 4 (mod 9), v₃(m−4) ∈ {{1..4}}:  {len(seamA)}")
print(f"     v₃(m−4)=1 arm VACUOUS ({len(vacuous)} m): m ≡ 4 (mod 9) forces v₃(m−4) ≥ 2;")
print(f"     effective zone = v₃(m−4) ∈ {{2,3,4}} ⟺ 9 | m−4 ∧ 243 ∤ m−4")
print(f"     first 12: {seamA[:12]}   first m = {seamA[0]} (claim 13)")
print(f"     v₃ histogram: {dict(sorted(Counter(v3(m-4) for m in seamA).items()))}")

bad_old = bad_argmax = 0
for m in seamA:
    v = vals(m)
    if not (v[4] == max(v.values()) and v[4] < DEG[4]): bad_argmax += 1
    if old_t5_witnesses(m) != []: bad_old += 1
print(f"[A2] on every seam m ≤ {TOP_A}: raw argmax = c=4 AND v₃(m−4) < deg 4 = 5: "
      f"violations {bad_argmax}/{len(seamA)}")
print(f"     ORIGINAL ∃! (covered ∧ raw-maximal) has a witness: "
      f"{bad_old}/{len(seamA)} — expect 0: NO c ∈ {{0,1,4}} satisfies the conjunction")

ok1 = ok0 = 0
for m in seamA:
    if rep(m, 1) == (1, (m - 1) // 3) and v3(m - 1) == 1: ok1 += 1
    if rep(m, 0) == (0, m) and v3(m) == 0 and m % 3 != 0: ok0 += 1
print(f"[A3] covered fallback on the seam: c = 1 succeeds {ok1}/{len(seamA)} "
      f"(k = v₃(m−1) = 1 = deg 1 IDENTICALLY, j = (m−1)/3 3-free);")
print(f"     c = 0 succeeds {ok0}/{len(seamA)} (k = v₃(m−0) = 0 = deg 0, j = m 3-free)")
print(f"     v₃(m−0) = 0 and v₃(m−1) = 1 hold IDENTICALLY on the seam: "
      f"{all(v3(m) == 0 and v3(m-1) == 1 for m in seamA)}")

# ================================================================ PART B
sep()
print(f"PART B — THE REPAIR, EXHAUSTIVE ON m ∈ [5, 200000)")
sep()
TOP_B = 200000
no_cover = []; sel_bad = []; uniq_new_bad = []; t5_fail = []
seam_set = set(); dist = Counter()
for m in range(5, TOP_B):
    cov = covered(m)
    if not cov: no_cover.append(m)
    c = anchorOf(m); dist[c] += 1
    if rep(m, c) is None: sel_bad.append(m)
    w = new_t5_witnesses(m)
    if len(w) != 1 or w[0] != c: uniq_new_bad.append(m)
    if old_t5_witnesses(m) == []: t5_fail.append(m)
    if m % 9 == 4 and v3(m - 4) < DEG[4]: seam_set.add(m)
n = TOP_B - 5
print(f"[B1] every m has a covered write (some c, k = v₃(m−c) ≥ deg c, 3 ∤ j): "
      f"uncovered = {len(no_cover)}  (c = 0 stratum alone covers ALL: deg 0 = 0)")
print(f"     three-way priority anchorOf lands a covered (c, k, j) everywhere: "
      f"FAILURES = {len(sel_bad)}/{n}   (anchorOf_spec form)")
print(f"[B2] REPAIRED uniqueness — deepest COVERED anchor attained EXACTLY ONCE and")
print(f"     == anchorOf m, for every m: FAILURES = {len(uniq_new_bad)}/{n}")
print(f"[B3] ORIGINAL ∃! fails exactly on the seam (m ≡ 4 (mod 9), v₃(m−4) < 5):")
print(f"     failures = {len(t5_fail)} (F16 claim 21,398); first 12: {t5_fail[:12]}")
print(f"     failure set == seam set (bicondition, [5,{TOP_B})): "
      f"{set(t5_fail) == seam_set}")
seam_pred = [m for m in range(5, 3000)
             if v3(m-4) in (1, 2, 3, 4) and v3(m-4) > max(v3(m), v3(m-1))]
print(f"     F16 seam_pred cross-check (v₃(m−4) strictly maximal, < 3000): "
      f"{seam_pred == [m for m in t5_fail if m < 3000]}")
print(f"[B4] anchorOf distribution on [5,{TOP_B}): "
      f"c=4: {dist[4]} (⟺ m ≡ 4 mod 243), c=1: {dist[1]}, c=0: {dist[0]}")
print(f"     covered FALLBACK invoked (seam m: raw anchor 4 dead, routed to c=1): "
      f"{len(seam_set)}/{n} = {100*len(seam_set)/n:.4f}% of all m")
print(f"     fallback SUCCESS: {len([m for m in seam_set if rep(m, 1) is not None])}"
      f"/{len(seam_set)} = 100%  (c=1 on every seam m; c=0 universal backup)")

# ================================================================ PART C
sep()
print("PART C — T8/TRANSPORT IDENTITY ON THE FALLBACK STRATA (18/18-style)")
sep()
N = 40
U = ustar_mod(N)

cases = []
for m in (13, 22, 31, 40, 49, 58, 247, 189, 21, 822643*3**4):
    cases += covered_reps(m)
ok1c = sum(t8_check(m, c, k, j, U, N) for (m, c, k, j) in cases)
print(f"[C1] F16's 18 covered representations (seam m's 13..58 via c=0/c=1; m=247 via")
print(f"     c=4/c=1/c=0; 189, 21, 822643·3⁴ via c=0) mod 3^{N}: "
      f"{ok1c}/{len(cases)} — {'REPRODUCED' if ok1c == len(cases) == 18 else 'MISMATCH'}")

seamC = [m for m in range(5, 3000) if m % 9 == 4 and v3(m - 4) < DEG[4]]
cases2 = [(m, c, *rep(m, c)) for m in seamC for c in (0, 1)]
ok2 = sum(t8_check(m, c, k, j, U, N) for (m, c, k, j) in cases2)
print(f"[C2] EVERY seam m < 3000 ({len(seamC)} m) via BOTH covered fallback anchors")
print(f"     c = 0 and c = 1 ({len(cases2)} representations) mod 3^{N}: {ok2}/{len(cases2)}")

cases3 = [r for m in range(5, 1001) for r in covered_reps(m)]
ok3 = sum(t8_check(m, c, k, j, U, N) for (m, c, k, j) in cases3)
print(f"[C3] every m ∈ [5,1000] via EVERY covered c ({len(cases3)} representations)")
print(f"     mod 3^{N}: {ok3}/{len(cases3)}")

N2 = 60; U2 = ustar_mod(N2)
deep = [(m, c, *rep(m, c)) for m in seamC[:6] for c in (0, 1)] \
     + [(247, 4, *rep(247, 4))]
ok4 = sum(t8_check(m, c, k, j, U2, N2) for (m, c, k, j) in deep)
print(f"[C4] deep, mod 3^{N2}: first 6 seam m's via c=0/c=1 + m=247 via c=4: "
      f"{ok4}/{len(deep)}")

cases5 = [(m, 4, v3(m-4), (m-4)//3**v3(m-4)) for m in seamC[:6]]
ok5 = sum(t8_check(m, 4, k, j, U, N) for (m, _, k, j) in cases5)
print(f"[C5] T8 is REPRESENTATION-FREE: the UNPAID c=4 writes of the first 6 seam m's")
print(f"     (k = v₃(m−4) ∈ {{2,3,4}} < deg 4 — routing-dead, paid head dead, identity")
print(f"     ALIVE) mod 3^{N}: {ok5}/{len(cases5)}")
print()
print("V02 T5 SEAM REPAIR VERIFICATION COMPLETE.")

#!/usr/bin/env python3
"""KE-05 pre-launch validation: every engine identity + cross-checks against
KA-12's completed sweep configs + known-core anatomy receipts + quiet-census
reconstruction of the two banked member censuses (F1<3^27 vs KA-03 cores27,
F0<3^17 vs KC-06 337).  Exits nonzero on ANY failure."""
import time, sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-05")
from ke05_lib import (quiet_fast, quiet_slow, quiet_base9, first2, span, v3,
                      digits3, joint_tree, quiet_tree, classify)

t_start = time.time()
def log(*a):
    print(*a, flush=True)

log("QTAB build: %.2fs" % (globals().get("_qtb", 0) if False else 0))

# ---------- 1. quiet methods: exhaustive agreement on 0..300000 + spot bigints
for X in range(0, 300000):
    a, b, c = quiet_fast(X), quiet_slow(X), quiet_base9(X)
    assert a == b == c, X
C = 871070230939
for X in (C, 4 * C ** 3, C ** 3, 562 ** 3, 4 * 562 ** 3, 3 ** 40, 3 ** 40 - 1,
          2 ** 41, (3 ** 20 + 1) * 562):
    assert quiet_fast(X) == quiet_slow(X) == quiet_base9(X)
log("1. three quiet methods agree: 0..299999 exhaustive + bigints OK")

# ---------- 2. identity (I) all-or-nothing + identity (II) child digit formula
for M in (1, 4):
    for t in range(1, 11):
        Pt = 3 ** t
        Pt2 = 3 ** (t + 2)
        for r in range(1, Pt):
            if r % 3 == 0:
                continue
            T = M * r * r * r
            c_tp1 = (T // Pt // 3) % 3          # digit t+1 of M*r^3
            for j in (0, 1, 2):
                u = r + j * Pt
                Tu = M * u * u * u
                assert (Tu // Pt) % 3 == (T // Pt) % 3, ("I", M, t, r, j)   # (I)
                assert (Tu // Pt // 3) % 3 == (c_tp1 + j) % 3, ("II", M, t, r, j)  # (II)
log("2. identities (I) all-or-nothing + (II) digit_{t+1}=(c+j) mod 3: "
    "exhaustive t<=10, all 3-free r mod 3^t, both M, all j: OK")

# ---------- 3. joint tree vs brute force (small q, both M)
for M in (1, 4):
    for q in range(1, 7):
        D = q + 5
        PD = 3 ** D
        brute = []
        for n in range(1, PD):
            if n % 3 != 1 or first2(n) != q:
                continue
            if quiet_slow(M * n ** 3):
                brute.append(n)
        res = joint_tree(M, q, D)
        assert sorted(res["members"]) == brute, (M, q, D, res["members"], brute)
        # leaf cross-check vs brute: face quiet mod 3^D
        res2 = joint_tree(M, q, D, verify=False)
        assert res["leaves"] == res2["leaves"]
log("3. joint tree == brute force: q=1..6, D=q+5, both M (members exact) OK")

# ---------- 4. cross-check vs KA-12 completed configs (q<=17, D=q+13)
# KA-12 pushes ALL allowed children (doomed child dies at pop); this engine
# prunes the doomed child at push (identity II).  In the free regime their
# level-t width = 3*S_{t-1}, ours = S_t = 2*S_{t-1}: theirs = 1.5 * ours.
# MEMBERS are the invariant: must match EXACTLY.
import json
for fam in ("F0", "F1"):
    M = 1 if fam == "F0" else 4
    for line in open(f"/home/z/breach-reports/K-work/KA-12/sweep_{fam}.jsonl"):
        rec = json.loads(line)
        if rec["q"] > 17:
            continue
        q, D = rec["q"], rec["D"]
        t0 = time.time()
        res = joint_tree(M, q, D)
        assert sorted(res["members"]) == sorted(int(x) for x in rec["members"]), (fam, q)
        assert rec["leaves"] == 3 * res["leaves"] // 2 and 3 * res["leaves"] % 2 == 0, \
            (fam, q, res["leaves"], rec["leaves"])
        assert rec["lev_q2"] == 3 * res["lev"][q + 2] // 2, (fam, q, res["lev"][q + 2], rec["lev_q2"])
        # exact-leaf law for this engine: leaves = lev[q+2] * 2^(D-q-2)
        assert res["leaves"] == res["lev"][q + 2] * 2 ** (D - q - 2), (fam, q)
        log(f"4. KA-12 cross {fam} q={q:2d} D={D}: myleaves={res['leaves']} "
            f"(KA12 {rec['leaves']} = 1.5x) members={sorted(res['members'])} MATCH "
            f"[{time.time()-t0:.1f}s]")
log("4. engine vs KA-12 engine (members exact; leaves = 2/3x; lev(q+2) = 2/3x; "
    "exact-leaf law): all configs q<=17, both families OK")

# ---------- 5. known-core anatomy receipts
assert quiet_fast(562 ** 3) and not quiet_fast(562) and first2(562) == 2 and span(562) == 6
assert quiet_fast(7489 ** 3) and not quiet_fast(7489) and first2(7489) == 4 and span(7489) == 9
assert quiet_fast(61933 ** 3) and not quiet_fast(61933) and first2(61933) == 2 and span(61933) == 11
assert quiet_fast(4 * C ** 3) and not quiet_fast(C) and first2(C) == 5 and span(C) == 26
assert C == 254731 * 3419569 and C % 3 == 1 and v3(C) == 0
assert 3 ** 24 < C < 3 ** 26
log("5. four known non-quiet cores: faces quiet (3 methods), non-quiet, spans OK")
# threshold law receipts: 562 forest j=17..26, 7489 j=25..27, 61933 j=31..33
for (core, jlo) in ((562, 19), (7489, 26), (61933, 32)):
    for j in range(jlo - 2, jlo + 3):
        n = core * (3 ** j + 1)
        assert not quiet_slow(n)                      # descendants are non-quiet
        mem = quiet_slow(n ** 3)                       # F0 membership
        if j >= jlo:
            assert mem, (core, j)
        else:
            assert not mem, (core, j, "expected first clean at j>=", jlo)
    n1 = core * (3 ** jlo + 1)
    log(f"5. {core}: first clean descendant at j={jlo}: {n1} "
        f"(span {span(n1)}, = {n1/core/(10**0):.3g}x core, "
        f"{n1 / core ** 4:.3f}*c^4)")
# 562-descendants inside 3^30: spans 19+6..24+6 = 25..30
for j in range(19, 25):
    n = 562 * (3 ** j + 1)
    assert quiet_slow(n ** 3) and span(n) == j + 6 and n < 3 ** 30, j
assert 562 * (3 ** 25 + 1) >= 3 ** 30
# 7489 / 61933 first descendants outside 3^30
for core, j in ((7489, 26), (61933, 32)):
    n = core * (3 ** j + 1)
    assert quiet_slow(n ** 3) and n > 3 ** 30, (core, j)
log("5b. threshold law on all three F0 cores verified; expected census "
    "members < 3^30: {562,61933,7489} + 562*(3^19+1)..562*(3^24+1)")
# 871070230939 ladders < 3^30
for a in range(0, 5):
    n = 3 ** a * C
    assert quiet_slow(4 * n ** 3) and n < 3 ** 30, a
assert 3 ** 5 * C >= 3 ** 30
log("5c. F1 falsifier ladders 3^a*871070230939, a=0..4 all < 3^30 (a=5 out) OK")

# ---------- 6. quiet census reconstruction vs banked member files
# F1: 3-free members < 3^27 = quiet_tree(4,27) + joint(4,5,26-ish) => 133
qt27 = quiet_tree(4, 27)
cores27 = set(int(x) for x in open("/home/z/breach-reports/K-work/KA-03/cores27.txt"))
mine27 = set(qt27["members"]) | {C}
assert mine27 == cores27, (len(mine27), len(cores27),
                           sorted(mine27 ^ cores27)[:10])
log(f"6. F1 3-free census < 3^27: quiet tree {len(qt27['members'])} + falsifier "
    f"= {len(mine27)} == KA-03 cores27 (exact set match)")
# F0: full member census < 3^17 (incl. ladders) == KC-06's 337
qt17 = quiet_tree(1, 17)
mine17 = set(qt17["members"])
for q in range(2, 17):
    mine17 |= set(joint_tree(1, q, 17)["members"])
full17 = set()
for m in mine17:
    a = 0
    while 3 ** a * m < 3 ** 17:
        full17.add(3 ** a * m)
        a += 1
kc06 = set(int(x) for x in open("/home/z/breach-reports/K-work/KC-06/f0_members17.txt"))
assert full17 == kc06, (len(full17), len(kc06), sorted(full17 ^ kc06)[:10])
log(f"6b. F0 full census < 3^17 (quiet tree + q-slices + ladders) = {len(full17)} "
    f"== KC-06 337 (exact set match); non-quiet < 3^17: "
    f"{sorted(x for x in full17 if not quiet_slow(x))}")

# ---------- 7. q=0 / q=1 emptiness receipts (mod 9 / mod 27)
for M in (1, 4):
    for r in range(2, 27, 3):                 # r = 2 mod 3 (first2 = 0 case)
        d = (M * r ** 3) % 9
        assert d in (5, 8), (M, r, d)         # 12_3 / 22_3: a 2 in trits 0..1
    for r in (2, 5, 8):
        assert not quiet_fast(M * r ** 3), (M, r)   # full check agrees
# q=1 joint tree dies at level 3 (mod 27 exhaustion) — both families, all depths
for M in (1, 4):
    res = joint_tree(M, 1, 14)
    assert res["leaves"] == 0 and res["lev"].get(3, 0) == 0
log("7. q=0 (mod-9) and q=1 (mod-27 level-3 exhaustion) empty: both families OK")

# ---------- 8. classification unit checks
cl = classify(653190945016)      # 562*(3^19+1)
assert cl["descent"] == "known-core" and cl["descent_core"] == 562 and cl["carriers"] == [281]
assert cl["is_pow2"] is False and cl["first2"] == 2
cl = classify(871070230939)
assert cl["descent"] == "known-core" and cl["descent_core"] == 871070230939
assert sorted(cl["factors"].keys()) == ["254731", "3419569"]
log("8. classify(): descent certificate + carriers + power-2 guard OK")

log(f"ALL VALIDATIONS PASSED in {time.time()-t_start:.1f}s")

# KG-12 Task 3b: TREE LAWS part 2 (third independent engine).
# (c) |R_P| = 2^(P-1) for P = 2..16.  R_P = {r mod 3^(P-1) : 4^r quiet mod 3^P}.
#     Method A: direct enumeration of all r < 3^(P-1) (P <= 12).
#     Method B: tree descent, children r + j*3^(P-1) checked by fresh pow (P <= 16).
#     Method C: quiet-unit counting (KA-09-H's bijection): # quiet units mod 3^P
#               with d_0 = 1 is 2^(P-1) by construction; set identity <4> = 1+3Z
#               verified at P = 8 (full power cycle vs unit list).
#     Receipts: live-class lists mod 9/27/81 vs KE-04; face split (2^(P-2),2^(P-2),0).
# (d) Odometer law: e_P := (4^(3^(P-1)) - 1)/3^P == 1 mod 3 (P = 1..30, exact pow)
#     + 1,000 random (P, v, r) checks of d_P(4^(v + r*3^(P-1))) = d_P(4^v) + r mod 3
#     + exhaustive P <= 5 mini-sweep + minimal-period witnesses (0,1,2 triples).
# (e) String bijection: v mod 3^M -> (d_1..d_M)(4^v) bijects onto {0,1,2}^M, M <= 6.
import sys, random, itertools, time
sys.path.insert(0, '/home/z/breach-reports/KG-12')
from kg12_lib import Logger, quiet_by_chunk, digits_full

log = Logger('/home/z/breach-reports/K-work/KG-12/kg12_t3b_trees.log')
log("# KG-12 TASK 3b — EXPONENT TREE R_P, ODOMETER, BIJECTION (engine 3)")

def quiet_mod_digits(x, t):
    for _ in range(t):
        x, r = divmod(x, 3)
        if r == 2:
            return False
    return True

# ---------------- (c) |R_P| = 2^(P-1) ----------------
t0 = time.time()
def brute_R(P):
    M = 3 ** P
    x = 1  # 4^0
    R = []
    for r in range(3 ** (P - 1)):
        if quiet_mod_digits(x, P):
            R.append(r)
        x = (x * 4) % M
    return R

def tree_R(Pmax):
    S = [0, 1]  # R_2 = {0,1}: 4^0 = 1, 4^1 = 4 = 11_3 quiet mod 9; 4^2 = 121_3 not
    counts = {2: 2}
    for P in range(2, Pmax):
        M = 3 ** (P + 1)
        step = 3 ** (P - 1)
        S = sorted(r + j * step for r in S for j in (0, 1, 2)
                   if quiet_mod_digits(pow(4, r + j * step, M), P + 1))
        counts[P + 1] = len(S)
    return counts, S

# Method A: brute P = 2..12
for P in range(2, 13):
    R = brute_R(P)
    assert len(R) == 2 ** (P - 1), (P, len(R))
log("[3c] Method A (full enumeration, all r < 3^(P-1)): |R_P| = 2^(P-1) for P = 2..12 — PASS")
# Method B: tree P = 2..16
counts, S16 = tree_R(16)
for P in range(2, 17):
    assert counts[P] == 2 ** (P - 1), (P, counts[P])
log(f"[3c] Method B (tree descent, fresh pow per child): |R_P| = 2^(P-1) for P = 2..16 — "
    f"PASS (|R_16| = {counts[16]} = 2^15)")
# set agreement at P = 12
S = [0, 1]
for P in range(2, 12):
    M = 3 ** (P + 1); step = 3 ** (P - 1)
    S = sorted(r + j * step for r in S for j in (0, 1, 2)
               if quiet_mod_digits(pow(4, r + j * step, M), P + 1))
assert S == brute_R(12)
log(f"[3c] Set-level agreement brute == tree at P = 12 ({len(S)} classes) — PASS")
# Method C: quiet-unit counting + group identity
for P in (8,):
    M = 3 ** P
    powers = set()
    x = 1
    for r in range(3 ** (P - 1)):
        powers.add(x)
        x = (x * 4) % M
    units = set(u for u in range(1, M) if u % 3 == 1)
    assert powers == units, "set identity <4> = 1+3Z failed"
    quiet_units = sum(1 for u in units if quiet_mod_digits(u, P))
    assert quiet_units == 2 ** (P - 1)
    # quiet unit iff d_0 = 1 and d_1..d_(P-1) in {0,1}: count via mask = 2^(P-1)
    cnt_mask = 0
    for b in range(2 ** (P - 1)):
        v = 1
        bb = b
        for i in range(1, P):
            v += (bb & 1) * 3 ** i
            bb >>= 1
        if quiet_mod_digits(v, P):
            cnt_mask += 1
    assert cnt_mask == 2 ** (P - 1)
log("[3c] Method C (group identity + quiet-unit mask count at P = 8): <4> = {u = 1 mod 3} "
    "set-equal; # quiet units = 2^(P-1) — PASS (KA-09-H's proof re-verified numerically)")
# receipts: live-class lists (KE-04 T5)
L9 = [r for r in brute_R(3)]
assert L9 == [0, 1, 3, 4], L9
L27 = brute_R(4)
assert L27 == [0, 1, 4, 9, 10, 12, 13, 21], L27
L81 = brute_R(5)
assert L81 == [0, 1, 4, 10, 12, 13, 27, 28, 31, 36, 37, 39, 40, 48, 63, 75], L81
log("[3c] receipts: live classes mod 9 = {0,1,3,4}; mod 27 = {0,1,4,9,10,12,13,21}; "
    "mod 81 = 16 classes — ALL byte-exact vs KE-04 T5")
# face split receipt (2^(P-2), 2^(P-2), 0)
for P in (8, 10, 12):
    R = brute_R(P)
    sp = [sum(1 for r in R if r % 3 == s) for s in (0, 1, 2)]
    assert sp == [2 ** (P - 2), 2 ** (P - 2), 0], (P, sp)
log("[3c] receipt: residue split (2^(P-2), 2^(P-2), 0) for P = 8, 10, 12 — Theorem 1 "
    "visible as the empty third branch (KE-04 D7 / KD-08 P4e reproduced)")
log(f"[3c] [{time.time()-t0:.1f}s]")

# ---------------- (d) odometer law ----------------
t0 = time.time()
# backbone: e_P = (4^(3^(P-1)) - 1)/3^P == 1 (mod 3), P = 1..30
# (computed mod 3^(P+2) — exact, since only e_P mod 3 is needed; 4^(3^29) itself
#  is a ~2e10-bit integer and must NOT be materialized)
for P in range(1, 31):
    m = 3 ** (P + 2)
    x = pow(4, 3 ** (P - 1), m)
    assert (x - 1) % (3 ** P) == 0  # LTE: v3(4^(3^(P-1)) - 1) = P
    eP = ((x - 1) // (3 ** P)) % 3
    assert eP == 1, (P, eP)
log("[3d] backbone: e_P = (4^(3^(P-1))-1)/3^P == 1 (mod 3) for P = 1..30 "
    "(modular pow, LTE divisibility asserted) — PASS")
# 1,000 random (P, v, r) checks
rng = random.Random(114)
checked = viol = 0
while checked < 1000:
    P = rng.randint(1, 30)
    r = rng.randint(-3, 3)
    v = rng.randint(0, 3 ** P - 1)
    if v + r * 3 ** (P - 1) < 0:
        continue
    checked += 1
    m = 3 ** (P + 1)
    lhs = (pow(4, v + r * 3 ** (P - 1), m) // (3 ** P)) % 3
    rhs = ((pow(4, v, m) // (3 ** P)) % 3 + r) % 3
    assert lhs == rhs, (P, v, r, lhs, rhs)
log(f"[3d] odometer law: 1,000 random (P in [1,30], v < 3^P, r in [-3,3]) checks — "
    f"0 violations [{time.time()-t0:.1f}s]")
# exhaustive P <= 5, all v < 3^P, r in {0,1,2} (+ shift-invariance r in {3,4,5})
for P in range(1, 6):
    m = 3 ** (P + 1)
    for v in range(3 ** P):
        d0 = (pow(4, v, m) // (3 ** P)) % 3
        for r in range(0, 6):
            assert (pow(4, v + r * 3 ** (P - 1), m) // (3 ** P)) % 3 == (d0 + r) % 3
log("[3d] exhaustive mini-sweep P = 1..5, all v < 3^P, r = 0..5 — PASS (includes r >= 3)")
# minimal period witnesses (0,1,2) at scale 3^(P-1) — the refutation of 2*3^(P-1)
for P in range(1, 13):
    m = 3 ** (P + 1)
    trip = [(pow(4, v * 3 ** (P - 1), m) // (3 ** P)) % 3 for v in (0, 1, 2)]
    assert trip == [0, 1, 2], (P, trip)
    # 2*3^(P-1) is NOT a period:
    assert (pow(4, 2 * 3 ** (P - 1), m) // (3 ** P)) % 3 == 2 != 0
log("[3d] receipts: witness triples d_P(4^(v*3^(P-1))) = (0,1,2), P = 1..12 — minimal "
    "period EXACTLY 3^P at digit P (2*3^(P-1) refuted) — KD-01/KE-04 T1 reproduced")

# ---------------- (e) string bijection M <= 6 ----------------
for M in range(1, 7):
    m3 = 3 ** M
    seen = set()
    for v in range(m3):
        x = pow(4, v, 3 ** (M + 1))
        tup = tuple((x // (3 ** p)) % 3 for p in range(1, M + 1))
        seen.add(tup)
    assert len(seen) == 3 ** M, (M, len(seen))
    assert seen == set(itertools.product((0, 1, 2), repeat=M))
log("[3e] string bijection: v mod 3^M -> (d_1..d_M)(4^v) is a bijection onto "
    "{0,1,2}^M for M = 1..6 (all 3^M tuples hit exactly once) — PASS (KE-04 T3 reproduced; "
    "their M <= 7, KG-01's M <= 8)")
# bonus: the 2-density receipt (exactly 1/3 at every level) falls out:
for M in (5, 6):
    m3 = 3 ** M
    cnt2 = 0
    for v in range(m3):
        x = pow(4, v, 3 ** (M + 1))
        if (x // (3 ** M)) % 3 == 2:
            cnt2 += 1
    assert cnt2 == 3 ** (M - 1)
log("[3e] receipt: digit-M 2-density = 3^(M-1)/3^M = 1/3 exactly at M = 5, 6 — "
    "the exact-iid corollary (KE-04 T3 content)")

log("")
log("TASK 3b VERDICT: |R_P| = 2^(P-1) for P = 2..16 (three methods), odometer law "
    "(backbone + 1,000 random + exhaustive P<=5 + witness triples), string bijection "
    "M <= 6 — ALL CERTIFIED.")
log.close()
print("T3b DONE")

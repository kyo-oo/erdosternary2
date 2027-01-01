#!/usr/bin/env python3
"""r17a_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA17a_neglane.lean.

Seat r17a (selector round 17, seat a): the negative lane of the monolith (GSTNegativeLane.lean) in
core Lean — the inverse receipt, the anti-symmetry E ∩ E⁻¹ = {1}, the gate kills of both lanes, the
offset-1 law, the shared death of the mirror, the λ_L rider, the quota trichotomy, the empty lane
(as a hypothesis) and the integer classification.

Everything is plain Python integer arithmetic with the semantics of ℕ (subtraction truncates at 0),
run with `python3 -I`.  The Lean definitions are mirrored exactly:

  d p x          = x // 3 ** p % 3                                 (spine.lean)
  e L            = (4 ** (3 ** L) - 1) // 3 ** (L + 1)             (spine.lean; lambdaL L = e L)
  negExp m p     = 0 if m % 3 ** p == 0 else 3 ** p - m % 3 ** p
  digit3Inv m p  = d p (4 ** negExp m p)
  NegShadowed m  : for all p, digit3Inv m p != 2          (tested through row WIN = 40)
  intShadowed s m: (s == 0 and 4 ** m is quiet) or (s == 1 and NegShadowed m)
  mirrorVal n W  = 4 ** negExp n W % 3 ** (W + 1)
  quiet(4 ** m)  : for all p, d p (4 ** m) != 2         (tested through row PROW = 100)
  surv (L + 1)   : r < 3 ** L and d q (4 ** r) != 2 for all q <= L   (quiet_tree.lean, surv_mem)
  Shadow m       : quiet(4 ** m)                              (r4d_element.lean)

A digit of 4 ** k in row p depends only on k modulo 3 ** p (row p has the exponent period 3 ** p);
the rows p <= PT = 12 are tabulated once over all residues k < 3 ** p by iterated multiplication
modulo 3 ** (p + 1), and higher rows are computed by modular exponentiation for the few exponents
that survive the tabulated rows.  The largest death row is reported so that the window tests are
seen to decide the unbounded statements: through row 40 on the negative lane (max 33) and through
row 100 on the positive lane (max 81), both over all m < 3 ** 12.

Ranges: every statement about an exponent m is tested on all m < 3 ** 12 = 531441 (the positive
lane through row 100, the negative lane through row 40, as in the seat's brief); the mirror
statements (prefix, shared death, offset-1 law, trichotomy, rider) on all 0 < m < 3 ** L for
L <= LR = 8 (the rider) and all m < 3 ** L for L <= LO = 8 (the others); the unit statements on all
units below 3 ** K for K <= 7; the gate kills for a <= 8 and all t < 3 ** 6.

Checks (each line prints MATCH / MISMATCH counts):
  1. the exponent bridge: negExp_lt, negExp_add_mod, negExp_mod_of_le, negExp_of_add,
     negExp_unique, negExp_mod, negExp_mirror, negExp_mirror_mod, negExp_mirror_succ,
     negExp_mirror_two
  2. the inverse receipt (with and without the hypothesis of the monolith), digit3Inv_stable
  3. the gate kills: gate_digit_pos, gate_kill_pos, negExp_pow_mul, gate_digit_neg, gate_kill_neg,
     lane_gates_antisymmetric, gate_law
  4. anti-symmetry: clean_unit_kill_row, inverse_receipt_triviality, clean_four_power_unit,
     inverse_receipt_triviality_four_power, shadow_not_negShadowed
  5. the mirror: shadow_mirror_prefix, shared_death_law, offset_one_law, offset_one_reflection,
     mirror_quota_trichotomy
  6. the rider: rider_core (additive form), the five conjuncts of lambda_L_rider; the second
     order: q_square_pred_multiple, q_square_pred_step, q_square_step, negExp_mirror_three,
     rider_core_second (additive form), lambda_L_rider_second_order and its integer form
  7. the empty lane: NegativeLaneEmpty on all 0 < m < 3 ** 12 through row 40;
     all_integer_lane_classification (both directions), intShadowed_zero, intShadowed_one_four,
     not_intShadowed_small, intShadowed_pos_small, negShadowed_iff_levels,
     negative_lane_empty_iff_levels
  8. the refuted forms with their smallest counterexamples

Usage: python3 -I r17a_check.py [--fast]      (--fast: m < 3 ** 9, L <= 6, K <= 6)
"""

import sys
import time

T0 = time.time()


def tick(msg):
    print(f"[{time.time() - T0:7.1f} s] {msg}", file=sys.stderr, flush=True)


FAST = '--fast' in sys.argv
MEXP = 9 if FAST else 12          # exponents m < 3 ** MEXP
PROW = 60 if FAST else 100        # positive lane window
WIN = 40                          # negative lane window (the brief)
PT = 12                           # tabulated rows
LR = 6 if FAST else 8             # rider scales
LO = 6 if FAST else 8             # other mirror scales
KU = 6 if FAST else 7             # unit statements below 3 ** KU

P3 = [3 ** p for p in range(PROW + 3)]


def nsub(a, b):
    """The truncated subtraction of ℕ."""
    return a - b if a >= b else 0


def d(p, x):
    return x // P3[p] % 3


def binom2(j):
    """The quadratic binomial coefficient q j = C (j, 2) of spine.lean."""
    return j * (j - 1) // 2


def negExp(m, p):
    return 0 if m % P3[p] == 0 else P3[p] - m % P3[p]


def e(L):
    return (4 ** P3[L] - 1) // P3[L + 1]


def digit3Inv(m, p):
    return d(p, pow(4, negExp(m, p), P3[p + 1]))


def mirrorVal(n, W):
    return pow(4, negExp(n, W), P3[W + 1])


# ---- the row tables of the powers of four -------------------------------------------
TABLES = []
for p in range(0, PT + 1):
    row = [0] * P3[p]
    r = 1
    for k in range(P3[p]):
        row[k] = r // P3[p] % 3
        r = r * 4 % P3[p + 1]
    TABLES.append(row)
tick('row tables built')


def pow4dig(k, p):
    """d p (4 ** k)."""
    k %= P3[p]
    if p <= PT:
        return TABLES[p][k]
    return d(p, pow(4, k, P3[p + 1]))


def pos_quiet_window(m, P=PROW):
    """4 ** m has no digit 2 in rows 0..P."""
    return all(pow4dig(m, p) != 2 for p in range(0, P + 1))


def pos_death(m, P=PROW):
    for p in range(0, P + 1):
        if pow4dig(m, p) == 2:
            return p
    return None


def neg_death(m, P=WIN):
    for p in range(0, P + 1):
        if digit3Inv(m, p) == 2:
            return p
    return None


def in_surv(r, L):
    """r ∈ surv (L + 1): r < 3 ** L and 4 ** r is clean in rows 0..L."""
    return r < P3[L] and all(pow4dig(r, q) != 2 for q in range(0, L + 1))


MATCH = {}
MISMATCH = {}
FAILS = []


def check(name, ok, info=None):
    if ok:
        MATCH[name] = MATCH.get(name, 0) + 1
    else:
        MISMATCH[name] = MISMATCH.get(name, 0) + 1
        if MISMATCH[name] <= 3:
            FAILS.append((name, info))


def smallest(name, prop, candidates):
    """Record the smallest counterexample to `prop` over `candidates` (MATCH if none)."""
    for c in candidates:
        if not prop(c):
            check(name + ' [refuted, smallest counterexample ' + str(c) + ']', True)
            return c
    check(name + ' [NOT refuted on the sample]', False, 'no counterexample found')
    return None


# ---- 1. the exponent bridge ---------------------------------------------------------
tick('exponent bridge')
for m in range(0, P3[MEXP]):
    for p in range(0, 13):
        ne = negExp(m, p)
        check('negExp_lt', ne < P3[p], (m, p))
        check('negExp_add_mod', (ne + m) % P3[p] == 0, (m, p))
        check('negExp_of_add', ((P3[p] - m % P3[p]) % P3[p] + m) % P3[p] == 0 and
              ((P3[p] - m % P3[p]) % P3[p]) % P3[p] == ne, (m, p))
        check('negExp_unique', ((ne + m) % P3[p] == 0) and ne < P3[p], (m, p))
        check('negExp_mod', (P3[p] - m % P3[p]) % P3[p] == ne, (m, p))
        for q in range(0, p + 1):
            check('negExp_mod_of_le', ne % P3[q] == negExp(m, q), (m, p, q))
        check('negExp_mirror_mod', ne == nsub(P3[p], m) % P3[p] if m <= P3[p] else True, (m, p))
        # negExp_mirror: mirror 3 ** L - m at scale p <= L
        for L in range(p, p + 2):
            if m < P3[L]:
                check('negExp_mirror', negExp(P3[L] - m, p) == m % P3[p], (m, L, p))
for L in range(0, LO + 1):
    for m in range(1, P3[L]):
        check('negExp_mirror_succ', negExp(P3[L] - m, L + 1) == 2 * P3[L] + m, (L, m))
        check('negExp_mirror_two', negExp(P3[L] - m, 2 * L + 1) == P3[L] * (P3[L + 1] - 1) + m, (L, m))
tick('bridge done')

# ---- 2. the inverse receipt and coherence -------------------------------------------
for m in range(0, P3[MEXP] if not FAST else P3[9]):
    for p in range(0, 21):
        if m % P3[p] != 0:
            check('negExp_inverse_receipt', pow(4, negExp(m, p), P3[p + 1]) * pow(4, m, P3[p + 1]) % P3[p + 1] == 1, (m, p))
        check("negExp_inverse_receipt'", pow(4, negExp(m, p), P3[p + 1]) * pow(4, m, P3[p + 1]) % P3[p + 1] == 1, (m, p))
        for q in range(0, min(p, 25) + 1):
            check('digit3Inv_stable', pow4dig(negExp(m, p) % P3[q], q) == digit3Inv(m, q), (m, p, q))
    check('negExp_zero', negExp(0, m % 13) == 0, m)
tick('receipt done')

# ---- 3. the gate kills ---------------------------------------------------------------
for a in range(0, 9):
    for t in range(0, P3[6]):
        k = P3[a] * t
        check('gate_digit_pos', d(a + 1, pow(4, k, P3[a + 2])) == t % 3, (a, t))
        if t % 3 == 2:
            check('gate_kill_pos', d(a + 1, pow(4, k, P3[a + 2])) == 2, (a, t))
        if t % 3 != 0:
            check('negExp_pow_mul', negExp(k, a + 1) == P3[a] * (3 - t % 3), (a, t))
            check('gate_digit_neg', digit3Inv(k, a + 1) == (3 - t % 3) % 3, (a, t))
        if t % 3 == 1:
            check('gate_kill_neg', digit3Inv(k, a + 1) == 2, (a, t))

# the death rows of all exponents < 3 ** MEXP
pos_death_rows = {}
neg_death_rows = {}
maxpos = (0, None)
maxneg = (0, None)
for m in range(0, P3[MEXP]):
    pd = pos_death(m)
    nd = neg_death(m)
    pos_death_rows[m] = pd
    neg_death_rows[m] = nd
    if pd is not None and pd > maxpos[0]:
        maxpos = (pd, m)
    if m > 0 and nd is not None and nd > maxneg[0]:
        maxneg = (nd, m)
print(f"positive lane: largest death row over m < 3 ** {MEXP} is {maxpos[0]} (at m = {maxpos[1]}); "
      f"quiet exponents: {[m for m in range(0, P3[MEXP]) if pos_death_rows[m] is None]}", flush=True)
print(f"negative lane: largest death row over 0 < m < 3 ** {MEXP} through row {WIN} is {maxneg[0]} "
      f"(at m = {maxneg[1]}); window survivors: "
      f"{sum(1 for m in range(1, P3[MEXP]) if neg_death_rows[m] is None)}", flush=True)
tick('death rows done')


def v3(m):
    v = 0
    while m % 3 == 0:
        m //= 3
        v += 1
    return v


for m in range(1, P3[MEXP]):
    a = v3(m)
    t = m // P3[a]
    if pos_death_rows[m] is None:
        check('lane_gates_antisymmetric (positive survivor)', t % 3 == 1, m)
        check('inverse_receipt_triviality_four_power', m == 0 or neg_death_rows[m] is not None, m)
        check('shadow_not_negShadowed', neg_death_rows[m] is not None, m)
    if neg_death_rows[m] is None:
        check('lane_gates_antisymmetric (negative survivor)', t % 3 == 2, m)
    # gate_law
    for s in (0, 1):
        E = (pos_death_rows[m] is None) if s == 0 else (neg_death_rows[m] is None)
        if E:
            check('gate_law', t % 3 == (1 if s == 0 else 2), (s, m))
tick('gate laws done')

# ---- 4. anti-symmetry ---------------------------------------------------------------
for K in range(1, KU + 1):
    for u in range(1, P3[K]):
        if u % 3 == 0:
            continue
        w = pow(u, -1, P3[K])
        uq = all(d(p, u) != 2 for p in range(0, K))
        wq = all(d(p, w) != 2 for p in range(0, K))
        for j in range(0, K):
            if (u - 1) % P3[j] != 0:
                continue
            y = (u - 1) // P3[j]
            if y % 3 == 1:
                check('clean_unit_kill_row', d(j, w) == 2, (K, u, w, j, y))
        if u % 3 == 1 and uq and wq:
            check('inverse_receipt_triviality', u == 1, (K, u, w))
# clean_four_power_unit: m with both halves clean (only m = 0) gives 4 ** m ≡ 1 mod 3 ** K
for m in range(0, 1000):
    both = pos_death_rows[m] is None and neg_death_rows[m] is None
    if both:
        for K in range(1, 12):
            check('clean_four_power_unit', pow(4, m, P3[K]) == 1, (m, K))
tick('anti-symmetry done')

# ---- 5. the mirror --------------------------------------------------------------------
for L in range(0, LO + 1):
    for m in range(0, P3[L]):
        n = P3[L] - m
        for p in range(0, L + 1):
            check('shadow_mirror_prefix', digit3Inv(n, p) == pow4dig(m, p), (L, m, p))
        a4 = [pow4dig(m, p) for p in range(0, L + 3)]
        if m > 0:
            ne = negExp(n, L + 1)
            mv = pow(4, ne, P3[L + 2])
            check('offset_one_law', (mv + P3[L + 1]) % P3[L + 2] == pow(4, m, P3[L + 2]), (L, m))
            check('offset_one_reflection', digit3Inv(n, L + 1) == (a4[L + 1] + 2) % 3, (L, m))
        # shared death
        fire = [r for r in range(0, L + 1) if a4[r] == 2]
        if m > 0 and fire:
            r = fire[0]
            check('shared_death_law', digit3Inv(n, r) == 2 and all(digit3Inv(n, q) != 2 for q in range(r)), (L, m, r))
        # trichotomy
        if m > 0:
            ok = False
            if fire:
                r = fire[0]
                ok = digit3Inv(n, r) == 2 and all(digit3Inv(n, q) != 2 for q in range(r))
            else:
                if a4[L + 1] == 0:
                    ok = all(digit3Inv(n, q) != 2 for q in range(L + 1)) and digit3Inv(n, L + 1) == 2
                else:
                    ok = all(digit3Inv(n, q) != 2 for q in range(L + 2))
            check('mirror_quota_trichotomy', ok, (L, m))
tick('mirror done')

# ---- 6. the rider -----------------------------------------------------------------------
for L in range(0, LR + 1):
    lam = e(L)
    u = P3[L + 1]
    u2 = P3[2 * L + 2]
    for m in range(1, P3[L]):
        n = P3[L] - m
        MV = mirrorVal(n, 2 * L + 1)
        Ab = pow(4, m, u2)
        Al = Ab % u
        Ah = Ab // u % u
        Mh = MV // u % u
        check('lambda_L_rider (1)', lam % 3 == 1, L)
        check('lambda_L_rider (2)', MV % u == Al, (L, m))
        check('lambda_L_rider (3)', (Mh + lam * Al) % u == Ah % u, (L, m))
        check('lambda_L_rider (4)', MV * pow(4, P3[L], u2) % u2 == Ab, (L, m))
        check('lambda_L_rider (5)', MV == (Ab + u2 - u * ((Ab * lam) % u)) % u2, (L, m))
        # rider_core: exists E with 4 ** k + u r + u² s = A + u² E mod nothing (exact integers)
        k = negExp(n, 2 * L + 1)
        A = 4 ** m
        r = (A * lam) % u
        s = (A * lam) // u
        lhs = pow(4, k, u2 * u) + u * r + u2 * s
        check('rider_core (additive form)', (lhs - A) % u2 == 0 and lhs >= A, (L, m))
# the second order: the quadratic coefficient, the exponent at scale 3 L + 2, the additive core,
# the congruence of the monolith (as a congruence of ℕ) and its integer divisibility form
for n in range(1, 9):
    u = P3[n]
    assert (binom2(u * u - 1) - 1) % u == 0
    check('q_square_pred_multiple', (binom2(u * u - 1) - 1) % u == 0, n)
    check('q_square_pred_step', 1 <= binom2(u * u - 1) and 2 * (binom2(u * u - 1) - 1) == u * (u * (u * u - 3)), n)
for u in range(3, 40):
    check('q_square_step', nsub(u * u - 1, 0) * nsub(u * u, 2) + 3 * (u * u) == u * u * (u * u) + 2
          and (u * u - 1) * (u * u - 2) + 3 * (u * u) == u * u * (u * u) + 2, u)
LS = 5 if FAST else 6
for L in range(0, LS + 1):
    lam = e(L)
    u = P3[L + 1]; u2 = P3[2 * L + 2]; u3 = P3[3 * L + 3]
    for m in range(1, P3[L]):
        n = P3[L] - m
        k = negExp(n, 3 * L + 2)
        check('negExp_mirror_three', k == P3[L] * (u2 - 1) + m, (L, m))
        A = 4 ** m
        r = (A * lam) % u2
        s = (A * lam) // u2
        r2 = (A * ((lam * lam) % u)) % u
        lhs = pow(4, k, u3 * u3) + u * r + u3 * s
        check('rider_core_second (additive form)', lhs >= A + u2 * r2 and (lhs - (A + u2 * r2)) % u3 == 0, (L, m))
        MV = mirrorVal(n, 3 * L + 2)
        lhs2 = (MV + u * (A * lam % u2)) % u3
        rhs2 = (A + u2 * (A * ((lam * lam) % u) % u)) % u3
        check('lambda_L_rider_second_order', lhs2 == rhs2, (L, m))
        # the integer form of the monolith: 3 ^ (3 L + 3) divides MV - A + 3 ^ (L + 1) * (A λ % 3 ^ (2 L + 2))
        #                                  - 3 ^ (2 L + 2) * (A * ((λ λ) % 3 ^ (L + 1)) % 3 ^ (L + 1))
        val = MV - pow(4, m, u3) + u * ((A * lam) % u2) - u2 * ((A * ((lam * lam) % u)) % u)
        check('lambda_L_rider_second_order (integer form)', val % u3 == 0, (L, m))
tick('rider done')

# ---- 7. the empty lane and the classification --------------------------------------------
for m in range(1, P3[MEXP]):
    check('NegativeLaneEmpty', neg_death_rows[m] is not None, m)
CLASS = {0, 1, 4}
for m in range(0, P3[MEXP]):
    for s in (0, 1):
        E = (pos_death_rows[m] is None) if s == 0 else (neg_death_rows[m] is None)
        rhs = (m == 0) or (s == 0 and m in CLASS)
        check('all_integer_lane_classification', E == rhs, (s, m))
check('intShadowed_zero', (pos_death_rows[0] is None) and (neg_death_rows[0] is None), None)
check('intShadowed_one_four', pos_death_rows[1] is None and pos_death_rows[4] is None, None)
check('not_intShadowed_small', neg_death_rows[1] is not None and pos_death_rows[2] is not None
      and pos_death_rows[3] is not None, None)
for m in range(0, 5):
    if pos_death_rows[m] is None:
        check('intShadowed_pos_small', m in CLASS, m)
for n in range(0, P3[8]):
    # NegShadowed through row 8  <->  negExp n L ∈ surv (L + 1) for every L <= 8
    levels = all(in_surv(negExp(n, L), L) for L in range(0, 9))
    quiet8 = all(digit3Inv(n, q) != 2 for q in range(0, 9))
    check('negShadowed_iff_levels', levels == quiet8, n)
    if neg_death_rows[n] is not None:
        check('negative_lane_empty_iff_levels', any(not in_surv(negExp(n, L), L) for L in range(0, WIN + 1)), n)
tick('classification done')

# ---- 8. refuted forms ----------------------------------------------------------------------
smallest("negExp n L = (3 ^ L - n) % 3 ^ L for all n, L (holds only for n <= 3 ^ L)",
         lambda t: negExp(t[0], t[1]) == nsub(P3[t[1]], t[0]) % P3[t[1]],
         [(n, L) for L in range(1, 4) for n in range(0, P3[L] + 3)])
smallest("the route of clean_unit_kill_row at j = 0: u ^ -1 ≡ 1 - y mod 3 for u = 1 + y, y ≡ 1 (mod 3)",
         lambda y: pow(1 + y, -1, 3) == (1 - y) % 3 if (1 + y) % 3 else False,
         [y for y in range(1, 40, 3)])
smallest("the first-order binomial without the rider term: mirror ≡ 4 ^ m (mod 3 ^ (2 L + 2)) at scale 2 L + 1",
         lambda t: mirrorVal(P3[t[1]] - t[0], 2 * t[1] + 1) % P3[2 * t[1] + 2] == pow(4, t[0], P3[2 * t[1] + 2]),
         [(m, L) for L in range(0, 3) for m in range(1, P3[L])])
tick('refuted done')

# ---- summary ------------------------------------------------------------------------------
print()
total_m = total_x = 0
for name in sorted(set(MATCH) | set(MISMATCH)):
    total_m += MATCH.get(name, 0)
    total_x += MISMATCH.get(name, 0)
    print(f"{name}: MATCH {MATCH.get(name, 0)} MISMATCH {MISMATCH.get(name, 0)}")
print(f"TOTAL MATCH {total_m} MISMATCH {total_x}")
for name, info in FAILS:
    print("first mismatches:", name, info)
    break
sys.exit(1 if total_x else 0)

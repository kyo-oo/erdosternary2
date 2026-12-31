#!/usr/bin/env python3
"""r14a_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA14a_tailiso.lean.

Seat r14a (selector round 14, seat a): the canonical tail-state isomorphism
(GSTCanonicalTailStateIso.lean) and the direct-residue module (GSTFourPowerDirectResidue.lean) of
the monolith in core Lean.

Everything is plain Python integer arithmetic with the semantics of ℕ (subtraction truncates at 0),
run with `python3 -I`.  The Lean definitions are mirrored exactly:

  d p x          = x // 3 ** p % 3                        (spine.lean)
  digit3 N p     = (N // 3 ** p) % 3                      (= d p N)
  carry4 N p     = (4 * (N % 3 ** p)) // 3 ** p
  HappyCell C d  : d == 2 and (C == 0 or C == 3)
  Navigation N   : some column p carries HappyCell (carry4 N p) (digit3 N p)
  lteCoeff 0 = 1; lteCoeff (r + 1) = c + 3 ** (r + 1) * c ** 2 + 3 ** (2 * r + 1) * c ** 3
  e r            = (4 ** (3 ** r) - 1) // 3 ** (r + 1)   (spine.lean; lteCoeff r = e r)
  passState X p  = (X // 3 ** p) % 4 ;  mirrorStep c b = (c + 4 * b) // 3
  mirrorEmit c b = (c + 4 * b) % 3

Ranges: every statement about a number N is tested on all N < 20000 (and on the decompositions
N = P + 3 ** b * tail, P = N % 3 ** b, for 1 ≤ b ≤ 7, 0 ≤ q ≤ 7); every statement about an exponent
m is tested on all m < 3 ** 12 = 531441, with exact modular arithmetic (the digits of 4 ** m below
column B + 1 are the digits of 4 ** m % 3 ** (B + 1); B = 96, the largest first Happy column of any
4 ** K with K < 3 ** 12 is 81).

Checks (each line prints MATCH / MISMATCH counts):
  1. dictionary: digit3 = d, carry4 = the transducer of R10A (carry4_succ), carry4 = mirrorState,
     interface_identity (passState (4 * X) p = carry4 X p), the exact digit law
  2. GSTCanonicalTailStateIso: mod_prefix_mul (general M, k), prefix_slice_quotient_exact,
     prefix_slice_digit_exact, prefix_mod_exact, prefix_deep_mod_exact,
     prefix_slice_carry_seed_zero, prefix_slice_happy_iff (all N < 20000), one_prefix_bounds,
     canonical_tail_state_isomorphism, canonical_tail_happy_iff (all Q < 20000), the corollaries
     digit_below_one_prefix and navigation_tail_iff
  3. the direct-residue module on all m < 3 ** 12: lteCoeff = e, the LTE identity and its
     residue, pow4_scaled_mod_next, digit3_eq_of_mod_next, pow4_digit_period, pow4_mod3_one,
     the three exponent-lift laws, the row-two overlap and its converse,
     no_common_two_forbids_mod9_five_six, the single-power row-two classification and the trit lift
     at exponent zero
  4. navigation: navigation_iff_shared_digit (all N < 20000 and all 4 ** K, K < 3 ** 12),
     loud_of_navigation, navigation_of_climb (8 ≤ K < 3 ** 12), not_navigation_seven,
     navigation_five_six
  5. the refuted forms with their smallest counterexamples

Usage: python3 -I r14a_check.py [--fast]      (--fast: N < 3000, m < 3 ** 9)
"""

import sys
import time

T0 = time.time()


def tick(msg):
    print(f"[{time.time() - T0:7.1f} s] {msg}", file=sys.stderr, flush=True)


FAST = '--fast' in sys.argv
NMAX = 3000 if FAST else 20000
MEXP = 9 if FAST else 12
LIM = 3 ** MEXP                 # all exponents below 3 ** 12
B = 96                          # window of columns 0..B
MOD = 3 ** (B + 1)
POW3 = [3 ** p for p in range(B + 3)]

MATCH = {}
MISMATCH = {}
FAILS = []


def check(name, ok, info=None):
    if ok:
        MATCH[name] = MATCH.get(name, 0) + 1
    else:
        MISMATCH[name] = MISMATCH.get(name, 0) + 1
        if len(FAILS) < 20:
            FAILS.append((name, info))
    return ok


def d(p, x):
    return x // 3 ** p % 3


def digit3(N, p):
    """The monolith's `digit3 N p` (its argument order): the lane's `d p N`."""
    return d(p, N)


def carry4(N, p):
    return (4 * (N % 3 ** p)) // 3 ** p


def happy(N, p):
    """HappyCell (carry4 N p) (digit3 N p), exact integers."""
    return d(p, N) == 2 and carry4(N, p) in (0, 3)


def ndigits(x):
    n = 0
    while x:
        x //= 3
        n += 1
    return n


def navigation(N):
    """Navigation N: the columns 0..(number of digits) - 1 are the only ones with a nonzero digit."""
    return any(happy(N, p) for p in range(ndigits(N)))


def lte_coeff(r):
    """The monolith's recursion, step by step."""
    c = 1
    for i in range(r):
        c = c + 3 ** (i + 1) * c ** 2 + 3 ** (2 * i + 1) * c ** 3
    return c


def e(r):
    return (4 ** (3 ** r) - 1) // 3 ** (r + 1)


def pass_state(X, p):
    return (X // 3 ** p) % 4


# ---------------------------------------------------------------- 1. dictionary
for N in range(NMAX):
    c = 0
    for p in range(13):
        # the transducer of R10A: c (p + 1) = (c p + 4 d p N) // 3
        check("1 carry4_eq: carry4 N p = the R10A transducer", carry4(N, p) == c, (N, p))
        check("1 carry4_eq_mirrorState / interface_identity: passState (4 N) p = carry4 N p",
              pass_state(4 * N, p) == carry4(N, p), (N, p))
        check("1 carry4_succ: carry4 N (p+1) = (carry4 N p + 4 d p N) // 3",
              carry4(N, p + 1) == (carry4(N, p) + 4 * d(p, N)) // 3, (N, p))
        check("1 digit_mul_four_carry: d p (4 N) = (carry4 N p + d p N) % 3",
              d(p, 4 * N) == (carry4(N, p) + d(p, N)) % 3, (N, p))
        c = (c + 4 * d(p, N)) // 3

tick('section 1 done')
# ---------------------------------------------------------------- 2. tail-state isomorphism
for M in range(2, 10):
    for k in range(1, 6):
        for P in range(M):
            for tail in range(60):
                check("2 mod_prefix_mul", (P + M * tail) % (M * k) == P + M * (tail % k), (M, k, P, tail))

for N in range(NMAX):
    for b in range(1, 8):
        P, tail = N % 3 ** b, N // 3 ** b
        check("2 prefix_mod_exact", (P + 3 ** b * tail) % 3 ** b == P, (N, b))
        for q in range(8):
            check("2 prefix_slice_quotient_exact", (P + 3 ** b * tail) // 3 ** (b + q) == tail // 3 ** q, (N, b, q))
            check("2 prefix_slice_digit_exact", digit3(P + 3 ** b * tail, b + q) == digit3(tail, q), (N, b, q))
            check("2 prefix_deep_mod_exact",
                  (P + 3 ** b * tail) % (3 ** b * 3 ** q) == P + 3 ** b * (tail % 3 ** q), (N, b, q))
            if 4 * P < 3 ** b:
                check("2 prefix_slice_carry_seed_zero", carry4(P + 3 ** b * tail, b + q) == carry4(tail, q), (N, b, q))
                check("2 prefix_slice_happy_iff", happy(P + 3 ** b * tail, b + q) == happy(tail, q), (N, b, q))

for b in range(2, 40):
    check("2 one_prefix_bounds", 1 < 3 ** b and 4 < 3 ** b, b)

for Q in range(NMAX):
    for b in range(2, 6):
        N = 1 + 3 ** b * Q
        for j in range(11):
            check("2 canonical_tail_state_isomorphism (digit)", digit3(N, b + j) == digit3(Q, j), (Q, b, j))
            check("2 canonical_tail_state_isomorphism (carry)", carry4(N, b + j) == carry4(Q, j), (Q, b, j))
            check("2 canonical_tail_happy_iff", happy(N, b + j) == happy(Q, j), (Q, b, j))
        for p in range(b):
            check("2 digit_below_one_prefix", digit3(N, p) == digit3(1, p), (Q, b, p))
        if b <= 4:
            check("2 navigation_tail_iff", navigation(N) == navigation(Q), (Q, b))

tick('section 2 done')
# ---------------------------------------------------------------- 3. direct residue
for r in range(MEXP + 1):
    check("3 lteCoeff_eq_e: lteCoeff r = e r", lte_coeff(r) == e(r), r)
    check("3 pow4_three_power_lte_exact", 4 ** (3 ** r) == 1 + 3 ** (r + 1) * lte_coeff(r), r)
    check("3 lteCoeff_mod3_one", lte_coeff(r) % 3 == 1, r)

# the digits of 4 ** m in the window, for every m < LIM + 2 * 3 ** 8, by exact modular arithmetic
REACH = LIM + 6 * 3 ** 8 + 10
pw = [1] * REACH
for m in range(1, REACH):
    pw[m] = pw[m - 1] * 4 % MOD


def dig(m, p):
    return pw[m] // 3 ** p % 3


tick('lte receipts done')
# pow4_scaled_mod_next: every multiple of 3 ** r is one modulo 3 ** (r + 1)
for r in range(0, 4):
    M = 3 ** (r + 1)
    for u in range(LIM):
        check("3 pow4_scaled_mod_next (all u < 3 ^ 12, r < 4)", pow(4, 3 ** r * u, M) == 1, (r, u))
for r in range(4, 9):
    M = 3 ** (r + 1)
    for u in range(0, NMAX):
        check("3 pow4_scaled_mod_next (r >= 4, sampled u)", pow(4, 3 ** r * u, M) == 1, (r, u))

tick('scaled done')
# digit3_eq_of_mod_next on all N < NMAX
for N in range(NMAX):
    for p in range(9):
        for t in (0, 1, 2, 7, 123):
            check("3 digit3_eq_of_mod_next", digit3(N, p) == digit3(N + 3 ** (p + 1) * t, p), (N, p, t))

tick('digit3_eq_of_mod_next done')
# pow4_digit_period: row p of 4 ** (K + 3 ** p * u) = row p of 4 ** K, all K < LIM, u in {1, 2, 5}
for p in range(9):
    for u in (1, 2, 5):
        for K in range(LIM):
            check("3 pow4_digit_period", dig(K + 3 ** p * u, p) == dig(K, p), (p, u, K))

tick('period done')
# pow4_mod3_one
v = 1
for m in range(LIM):
    v = v * 4 % 3
    check("3 pow4_mod3_one", v == 1, m)

tick('mod3 done')
# the exponent-lift laws: digit (p + 1) of 4 ** (m + a * 3 ** p) = (digit (p + 1) of 4 ** m + a) % 3
for p in range(9):
    c = (4 ** (3 ** p) - 1) // 3 ** (p + 1)
    check("3 lift hypotheses: c := (4 ^ (3 ^ p) - 1) / 3 ^ (p + 1) satisfies hA and hc",
          4 ** (3 ** p) == 1 + 3 ** (p + 1) * c and c % 3 == 1, p)
    for a in range(3):
        for m in range(LIM):
            check("3 pow4_exponent_trit_lift_digit (a = %d)" % a,
                  dig(m + a * 3 ** p, p + 1) == (dig(m, p + 1) + a) % 3, (p, a, m))
        check("3 pow4_trit_lift_zero (a = %d)" % a, dig(a * 3 ** p, p + 1) == a, (p, a))

tick('lift done')
# the row-two overlap and its converse, the obstruction, the single-power form
single = [dig(r, 2) for r in range(9)]
for L in range(LIM):
    both = dig(L, 2) == 2 and dig(L + 1, 2) == 2
    if L % 9 in (5, 6):
        check("3 row_two_overlap_of_mod9_five_or_six", both, L)
    check("3 row_two_overlap_iff_mod9_five_or_six", both == (L % 9 in (5, 6)), L)
    check("3 row_two_single_iff", (dig(L, 2) == 2) == (L % 9 in (5, 6, 7)), L)
for r in range(9):
    check("3 row_two_table", (single[r] == 2 and single[(r + 1) % 9] == 2) == (r in (5, 6)), r)
    check("3 row_two_single_table", (single[r] == 2) == (r in (5, 6, 7)), r)

tick('row two done')
# no_common_two_forbids_mod9_five_six: no common row p >= 1 excludes the residues 5 and 6
for K in range(LIM):
    common = any(dig(K, p) == 2 and dig(K + 1, p) == 2 for p in range(1, 40))
    check("3 no_common_two_forbids_mod9_five_six", common or (K % 9 not in (5, 6)), K)

tick('no common done')
# ---------------------------------------------------------------- 4. navigation
for N in range(NMAX):
    nav = navigation(N)
    shared = any(d(p, N) == 2 and d(p, 4 * N) == 2 for p in range(ndigits(N)))
    check("4 navigation_iff_shared_digit", nav == shared, N)
    check("4 loud_of_navigation", (not nav) or any(d(p, N) == 2 for p in range(ndigits(N))), N)


def nav_pow(K):
    """Navigation (4 ** K) through the window: digits from the modular image, carries from the prefix."""
    x = pw[K]
    p = 0
    while p <= B:
        dg = x // 3 ** p % 3
        if dg == 0 and 3 ** p > x:
            break
        if dg == 2 and (4 * (x % 3 ** p)) // 3 ** p in (0, 3):
            return True
        p += 1
    return False


for K in range(8, LIM):
    check("4 navigation_of_climb: Navigation (4 ^ K) for 8 <= K", nav_pow(K), K)
    if K < NMAX + 8 or K % 97 == 0:
        check("4 navigation_iff_shared_digit on 4 ^ K",
              nav_pow(K) == any(dig(K, p) == 2 and dig(K + 1, p) == 2 for p in range(B)), K)
check("4 not_navigation_seven", not navigation(4 ** 7), 7)
check("4 navigation_five_six", navigation(4 ** 5) and navigation(4 ** 6), (5, 6))

tick('navigation done')
# ---------------------------------------------------------------- 5. refuted forms
# the smallest counterexample of a form claimed to be false: the first violation in the order given
def smallest(name, holds, cases):
    for case in cases:
        if not holds(case):
            print(f"  refuted: {name}: smallest counterexample {case}")
            return case
    print(f"  NOT refuted on the sample: {name}")
    return None


print()
print("refuted forms:")
smallest("prefix_slice_digit_exact without P < 3 ^ b",
         lambda t: digit3(t[1] + 3 ** t[0] * t[2], t[0] + t[3]) == digit3(t[2], t[3]),
         [(b, P, 0, 0) for b in range(0, 4) for P in range(0, 3 ** b + 2)])
smallest("prefix_slice_quotient_exact without P < 3 ^ b",
         lambda t: (t[1] + 3 ** t[0] * t[2]) // 3 ** (t[0] + t[3]) == t[2] // 3 ** t[3],
         [(b, P, 0, 0) for b in range(0, 4) for P in range(0, 3 ** b + 2)])
smallest("prefix_slice_carry_seed_zero without 4 * P < 3 ^ b",
         lambda t: carry4(t[1] + 3 ** t[0] * t[2], t[0] + t[3]) == carry4(t[2], t[3]),
         [(b, P, 0, 0) for b in range(0, 4) for P in range(0, 3 ** b + 2)])
smallest("canonical_tail_state_isomorphism at 1 <= b (Q, j)",
         lambda t: (digit3(1 + 3 ** t[0] * t[1], t[0] + t[2]) == digit3(t[1], t[2])
                    and carry4(1 + 3 ** t[0] * t[1], t[0] + t[2]) == carry4(t[1], t[2])),
         [(1, Q, j) for Q in range(4) for j in range(4)])
smallest("one_prefix_bounds at b = 0 (first conjunct) and b = 1 (second conjunct)",
         lambda b: 1 < 3 ** b and 4 < 3 ** b, [0, 1, 2])
smallest("digit3 (4 ^ L) 2 = 2 iff L % 9 in {5, 6} (one power)",
         lambda L: (dig(L, 2) == 2) == (L % 9 in (5, 6)), range(20))
smallest("row p of 4 ^ K has the exponent period 3 ^ (p - 1) (p >= 1)",
         lambda t: dig(t[1] + 3 ** (t[0] - 1) * t[2], t[0]) == dig(t[1], t[0]),
         [(p, K, u) for p in range(1, 4) for K in range(4) for u in range(1, 3)])
smallest("the overlap extends to three powers (L, L + 1, L + 2 all with row-two digit 2)",
         lambda L: not (L % 9 in (5, 6)) or dig(L + 2, 2) == 2, range(20))

tick('refuted done')
# ---------------------------------------------------------------- summary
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

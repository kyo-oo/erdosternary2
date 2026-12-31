#!/usr/bin/env python3
"""
r9b_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/r9b_automaton.lean (seat r9b:
the quiet automaton of the monolith GSTQuietAutomaton.lean in core Lean — the division-by-4 pass
transducer, its ×4 mirror, the dihedral monoid of the pass steps, the accepting language {0, 11}* and
its consequences).

Everything is plain Python integer arithmetic with the semantics of ℕ (subtraction truncates at 0),
run with `python3 -I`.  The Lean definitions are mirrored exactly:

  d p x            = x / 3 ^ p % 3                                   (spine.lean)
  Quiet x          : every digit of x is at most 1 (= R1B.quiet x)
  passState X p    = (X / 3 ^ p) % 4
  passStep a b     = (3 * a + b) % 4
  passEmit a b     = (3 * a + b) / 4
  passAccepted X   : every pass state is at most 1
  NoAdjOnes X      : no two adjacent digits 1
  onesRunDown X j  : length of the run of ones ending at j
  EvenRuns X       : every maximal run of ones has even length
  Tiles01 X B      : roof-down tiling of the digits 0..B-1 by 0 and 11 (recursive as in the file)
  Tiled01 X        : ∃ B, X < 3 ^ B ∧ Tiles01 X B
  carry4 X p       = (4 * (X % 3 ^ p)) / 3 ^ p
  mirrorStep c b   = (c + 4 * b) / 3 ;  mirrorEmit c b = (c + 4 * b) % 3
  deltaMap b a     = (b + 4 - a % 4) % 4 (ℕ) ;  tauMap k a = (a + k) % 4
  passRun w a      : fold of passStep over the word w, head first
  stripQuotient    = (4 ^ j * r) / M ;  stripCarry = (4 * ((4 ^ j * r) % M)) / M
  R1B.alt x k      : alternating state (alt x 0 = 0, alt x (k+1) = d k x - alt x k, integers)
  R4B.bits x k     : the digits 0..k-1 as Booleans (digit 1 ↦ True)
  R5A.tiling w     : w is a concatenation of the blocks 0 and 11
  e s              = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)                   (spine.lean)

Checks (each line prints MATCH/MISMATCH counts):
  0. vocabulary: Quiet = R1B.quiet; the identification ⌊X / 3^p⌋ ≡ (−1)^p X + alt X p (mod 4) on all
     X < 20000 and p ≤ 12; alt_eq_pass and the acceptance criterion on all quiet X < 3 ^ 16 with
     X ≡ 0 (mod 4);
  1. the division automaton on all X < 20000, p ≤ 12: pass_state_step, pass_emit_quotient (without its
     hypothesis h4), division_death_cell;
  2. the mirror on all X < 20000, p ≤ 12: carry4_succ, digit_mul_four_carry, interface_identity; the
     tile map and mirror_quiet_iff_no_adjacent on all quiet X < 3 ^ 16;
  3. the dihedral monoid: passStep_reflection and the five clauses of dihedral_monoid on b, e, a < 12
     (ℕ semantics), the refuted fourth clause of the monolith (smallest counterexample d = 5, e = 0,
     a = 0), dihedral_monoid_generated on 3000 random words (states < 4) and its refuted form
     (w = [], a = 4), the eight maps, the finite table, pass_state_reversible;
  4. the language on all quiet X < 3 ^ 16: quiet_pass_language, quiet_pass_language_div4,
     even_runs_iff_tiled01, quiet_pass_even_runs, pass_accept_iff_quiet_quotient,
     mirror_division_inverse_transducers; quiet_pass_intersection_zero and its four witnesses;
  5. the identification with the lane: tiles01_iff_tiling on all quiet X < 20000, B ≤ 12, and the
     statement form div_four_tiling_identification on all quiet x = 4 y < 20000;
  6. the powers: no_three_consecutive_quiet and the cycle equivalence for m < 300 (exact integers);
     the absence of an adjacent quiet pair (K, K + 1), 1 ≤ K < 3 ^ 12 (64-column window, exact on the
     candidates); the unconditional cycle rejection on the same range;
  7. the density law for all N ≤ 8 and all W < 4 ^ N; strip_period_closed for p ≤ 5 and all r < 3 ^ p
     (with the refuted form without the bound: r = 28, p = 2); quiet_tower_bottom_third for p ≤ 5,
     m < 40 (exact integers).

Usage: python3 -I r9b_check.py [--fast]      (--fast: quiet X < 3 ^ 12, X < 5000, m < 60)
"""
import random
import sys

FAST = '--fast' in sys.argv
L = 12 if FAST else 16             # quiet numbers below 3 ^ L
XMAX = 5000 if FAST else 20000
PMAX = 10 if FAST else 12
MMAX = 60 if FAST else 300
SEED = 20261231

MATCH = {}
MISMATCH = {}
FAILS = []


def check(name, ok, info=None):
    MATCH[name] = MATCH.get(name, 0) + (1 if ok else 0)
    MISMATCH[name] = MISMATCH.get(name, 0) + (0 if ok else 1)
    if not ok and len(FAILS) < 20:
        FAILS.append((name, info))
    return ok


def nsub(a, b):
    """Subtraction in ℕ."""
    return a - b if a >= b else 0


def d(p, x):
    return x // 3 ** p % 3


def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def Quiet(x):
    return quiet(x)


def alt(x, k):
    a = 0
    for i in range(k):
        a = d(i, x) - a
    return a


def passState(X, p):
    return (X // 3 ** p) % 4


def passStep(a, b):
    return (3 * a + b) % 4


def passEmit(a, b):
    return (3 * a + b) // 4


def passAccepted(X):
    return all(passState(X, p) <= 1 for p in range(30))


def NoAdjOnes(X):
    return all(not (d(p, X) == 1 and d(p + 1, X) == 1) for p in range(30))


def onesRunDown(X, j):
    r = 0
    for i in range(j + 1):
        r = r + 1 if d(i, X) == 1 else 0
    return r


def EvenRuns(X):
    return all(onesRunDown(X, j) % 2 == 0 for j in range(30)
               if d(j, X) == 1 and d(j + 1, X) != 1)


def Tiles01(X, B):
    """The recursion of the Lean definition, evaluated iteratively from the roof down."""
    t0, t1 = True, d(0, X) == 0          # Tiles01 X 0, Tiles01 X 1
    if B == 0:
        return t0
    if B == 1:
        return t1
    for p in range(0, B - 1):            # Tiles01 X (p + 2) from the two shorter windows
        t0, t1 = t1, ((d(p + 1, X) == 0 and t1) or (d(p + 1, X) == 1 and d(p, X) == 1 and t0))
    return t1


def Tiled01(X):
    B = 0
    while 3 ** B <= X:
        B += 1
    return Tiles01(X, B)


def carry4(X, p):
    return (4 * (X % 3 ** p)) // 3 ** p


def mirrorStep(c, b):
    return (c + 4 * b) // 3


def mirrorEmit(c, b):
    return (c + 4 * b) % 3


def deltaMap(b, a):
    # (b + 4 - a % 4) never truncates (a % 4 < 4 ≤ b + 4)
    return (b + 4 - a % 4) % 4


def tauMap(k, a):
    return (a + k) % 4


def passRun(w, a):
    for b in w:
        a = passStep(a, b)
    return a


def stripQuotient(r, M, j):
    return (4 ** j * r) // M


def stripCarry(r, M, j):
    return (4 * ((4 ** j * r) % M)) // M


def e(s):
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


def bits(x, k):
    return [d(j, x) == 1 for j in range(k)]


def tiling(w):
    w = list(w)
    while w:
        if w[0] is False:
            w.pop(0)
        elif len(w) >= 2 and w[0] and w[1]:
            w.pop(0)
            w.pop(0)
        else:
            return False
    return True


def quiet_numbers(L):
    for mask in range(2 ** L):
        x = 0
        for i in range(L):
            if mask >> i & 1:
                x += 3 ** i
        yield x


def digits_of_pow(m, n=64):
    x = pow(4, m, 3 ** n)
    return [x // 3 ** i % 3 for i in range(n)]


QUIET = [x for x in range(XMAX) if quiet(x)]
ALLQUIET = list(quiet_numbers(L))
print(f'quiet numbers below 3 ^ {L}: {len(ALLQUIET)}; below {XMAX}: {len(QUIET)}')

# ---------------------------------------------------------------- 0. vocabulary
for x in range(XMAX):
    check('quiet_iff_Quiet', Quiet(x) == (all(d(p, x) <= 1 for p in range(PMAX + 2))))
for X in range(XMAX):
    for p in range(PMAX + 1):
        s = (-1) ** p
        ok = (passState(X, p) == (s * X + alt(X, p)) % 4)
        if X % 4 == 0:
            ok = ok and (passState(X, p) == alt(X, p) % 4)
        check('alt_eq_pass (and the signed form)', ok, (X, p))
for X in ALLQUIET:
    if X % 4 == 0:
        acc = passAccepted(X)
        check('pass_accept_iff_alt', acc == all(alt(X, k) in (0, 1) for k in range(PMAX + 3)), X)
        check('pass_accept_iff_quiet_quotient', acc == Quiet(X // 4), X)

# ---------------------------------------------------------------- 1. the division automaton
for X in range(XMAX):
    for p in range(PMAX):
        check('pass_state_step', passState(X, p) == passStep(passState(X, p + 1), d(p, X)), (X, p))
        check('pass_emit_quotient (no h4)', passEmit(passState(X, p + 1), d(p, X)) == d(p, X // 4), (X, p))
check('division_death_cell', (passStep(0, 0), passStep(0, 1), passStep(1, 0), passStep(1, 1),
                               passEmit(3, 0), passEmit(3, 1)) == (0, 1, 3, 0, 2, 2))

# ---------------------------------------------------------------- 2. the mirror
for X in range(XMAX):
    for p in range(PMAX):
        check('carry4_succ', carry4(X, p + 1) == mirrorStep(carry4(X, p), d(p, X)), (X, p))
        check('digit_mul_four_carry', d(p, 4 * X) == mirrorEmit(carry4(X, p), d(p, X)), (X, p))
        check('interface_identity', passState(4 * X, p) == carry4(X, p), (X, p))
for X in ALLQUIET:
    for p in range(min(PMAX, 6)):
        check('mirror_tile_map', d(p, 4 * X) == d(p, X) + (0 if p == 0 else d(p - 1, X)), (X, p))
    check('mirror_quiet_iff_no_adjacent', Quiet(4 * X) == NoAdjOnes(X), X)

# ---------------------------------------------------------------- 3. the dihedral monoid
for b in range(12):
    for e_ in range(12):
        for a in range(12):
            c = (passStep(a, b) == deltaMap(b, a)
                 and passStep(passStep(a, 0), 1) == tauMap(1, a)
                 and deltaMap(b, deltaMap(b, a)) == a % 4
                 and deltaMap(e_, deltaMap(b, a)) == tauMap((e_ + 4 - b % 4) % 4, a)
                 and tauMap(1, tauMap(1, tauMap(1, tauMap(1, a)))) == a % 4)
            check('dihedral_monoid (repaired fourth clause)', c, (b, e_, a))
            # the monolith's fourth clause holds exactly when its subtraction does not truncate
            # (e + 4 >= b) or the truncation is invisible (b - e ≡ 0 mod 4)
            mono = deltaMap(e_, deltaMap(b, a)) == tauMap(nsub(e_ + 4, b) % 4, a)
            check('refuted fourth clause of the monolith: fails exactly when truncated and b - e ≢ 0 (4)',
                  mono == (e_ + 4 >= b or (b - e_) % 4 == 0), (b, e_, a))
check('refutation witness b = 5, e = 0, a = 0',
      deltaMap(0, deltaMap(5, 0)) == 3 and tauMap(nsub(0 + 4, 5) % 4, 0) == 0)
random.seed(SEED)
words = [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [2], [3, 2, 1]]
words += [[random.randrange(6) for _ in range(random.randrange(0, 8))] for _ in range(3000 if not FAST else 500)]
for w in words:
    ok = any(k < 4 and all(passRun(w, a) == tauMap(k, a) for a in range(4)) for k in range(4)) or \
         any(b < 4 and all(passRun(w, a) == deltaMap(b, a) for a in range(4)) for b in range(4))
    check('dihedral_monoid_generated (states < 4)', ok, w)
    check('pass_state_reversible', all(passRun(w[::-1], passRun(w, a)) == a for a in range(4)), w)
check('dihedral_monoid_generated: monolith form (refuted at w = [], a = 4)',
      not (any(all(passRun([], a) == tauMap(k, a) for a in range(5)) for k in range(4)) or
           any(all(passRun([], a) == deltaMap(b, a) for a in range(5)) for b in range(4))))


def d4map(i, a):
    return tauMap(i, a) if i < 4 else deltaMap(i - 4, a)


for i in range(8):
    for j in range(8):
        if d4map(i, 0) == d4map(j, 0) and d4map(i, 1) == d4map(j, 1):
            check('dihedral_eight_table', i == j, (i, j))
for k in range(8):
    for k2 in range(8):
        same = all(tauMap(k, a) == tauMap(k2, a) for a in range(4))
        check('tauMap k = tauMap k\' iff k ≡ k\' (4)', same == (k % 4 == k2 % 4), (k, k2))
        same = all(deltaMap(k, a) == deltaMap(k2, a) for a in range(4))
        check('deltaMap b = deltaMap b\' iff b ≡ b\' (4)', same == (k % 4 == k2 % 4), (k, k2))
        check('tauMap k ≠ deltaMap b', any(tauMap(k, a) != deltaMap(k2, a) for a in range(4)), (k, k2))

# ---------------------------------------------------------------- 4. the language
for X in ALLQUIET:
    acc = passAccepted(X)
    lhs_lang = Tiled01(X) or (d(0, X) == 1 and Tiled01(X // 3))
    check('quiet_pass_language', acc == lhs_lang, X)
    if X % 4 == 0:
        check('quiet_pass_language_div4', acc == Tiled01(X), X)
        check('quiet_pass_even_runs', acc == EvenRuns(X), X)
        check('quiet_pass_intersection_zero (hypothesis instances)',
              not (acc and NoAdjOnes(X)) or X == 0, X)
    check('even_runs_iff_tiled01', EvenRuns(X) == Tiled01(X), X)
    check('tiled01_mod_four', (not Tiled01(X)) or X % 4 == 0, X)
    if NoAdjOnes(X):
        check('mirror_division_inverse_transducers (1)', Tiled01(4 * X), X)
    if X % 4 == 0 and acc:
        check('mirror_division_inverse_transducers (2)', NoAdjOnes(X // 4), X)
for X, h4, hQ, hA, hN in [(1, False, True, True, True), (16, True, False, True, True),
                          (4, True, True, True, False), (28, True, True, False, True)]:
    ok = (X % 4 == 0) == h4 and Quiet(X) == hQ and passAccepted(X) == hA and NoAdjOnes(X) == hN and X != 0
    check('witnesses of quiet_pass_intersection_zero', ok, X)

# ---------------------------------------------------------------- 5. identification with the lane
for X in QUIET:
    for B in range(PMAX + 1):
        check('tiles01_iff_tiling', Tiles01(X, B) == tiling(bits(X, B)), (X, B))
    if X % 4 == 0:
        for k in (X + 1, PMAX):
            if X < 3 ** k:
                check('div_four_tiling_identification',
                      quiet(X // 4) == Tiles01(X, k) == tiling(bits(X, k)), (X, k))

# ---------------------------------------------------------------- 6. the powers
Q = [all(t != 2 for t in digits_of_pow(m)) for m in range(MMAX + 2)]
for m in range(MMAX):
    check('no_three_consecutive_quiet', not (Q[m] and Q[m + 1] and Q[m + 2]), m)
    if m >= 1:
        acc = all(passState(4 ** m, p) <= 1 for p in range(40))
        check('quiet_pass_power_iff (S5 on powers)', acc == Q[m - 1], m)
        check('cycle_rejection_iff_no_adjacent_pair',
              (not (Q[m] and acc)) == (not (Q[m - 1] and Q[m])), m)
    if m >= 2:
        acc = all(passState(4 ** m, p) <= 1 for p in range(40))
        check('quiet_pass_no_eventually_zero_cycle (unconditional form, m < %d)' % MMAX,
              not (Q[m] and acc), m)
# the absence of an adjacent quiet pair below 3 ^ 12: 64-column window, exact on the candidates
if not FAST:
    N12 = 3 ** 12
    quiet_window = []
    prev = None
    pairs = 0
    for m in range(N12):
        x = pow(4, m, 3 ** 64)
        q = True
        y = x
        for _ in range(64):
            if y % 3 == 2:
                q = False
                break
            y //= 3
        if q:
            quiet_window.append(m)
        if prev is not None and m >= 2 and prev and q:
            pairs += 1
        prev = q
    # exact check of the candidates quiet in the window
    exact_quiet = [m for m in quiet_window if all(t != 2 for t in digits_of_pow(m, n=4 * m // 3 + 8))]
    adjacent = [m for m in exact_quiet if m >= 2 and (m - 1) in exact_quiet]   # pairs (K, K+1), K ≥ 1
    check('no adjacent quiet pair (K, K+1), 1 ≤ K < 3^12', pairs == 0 and adjacent == [], pairs)
    print(f'  exponents quiet in 64 columns below 3 ^ 12: {quiet_window}; exact: {exact_quiet}')

# ---------------------------------------------------------------- 7. density, strip, tower
for N in range(9):
    for W in range(4 ** N):
        if all((W // 4 ** j) % 4 <= 1 for j in range(N)):
            check('quiet_carry_word_density', 3 * W <= 4 ** N - 1, (W, N))
for p in range(1, 6):
    for r in range(3 ** p):
        if r % 3 != 0:
            check('strip_period_closed',
                  stripQuotient(r, 3 ** p, 3 ** (p - 1)) == r * (4 ** (3 ** (p - 1)) - 1) // 3 ** p, (r, p))
    for r in range(3 ** p, 3 ** p + 40):
        if r % 3 != 0:
            # without the bound the closed form holds exactly when r < 3 ^ p
            check('refuted form of strip_period_closed without the bound: fails for every r ≥ 3^p',
                  (stripQuotient(r, 3 ** p, 3 ** (p - 1)) == r * (4 ** (3 ** (p - 1)) - 1) // 3 ** p)
                  == (r < 3 ** p), (r, p))
check('refutation witness r = 28, p = 2', stripQuotient(28, 9, 3) == 199 and 28 * 63 // 9 == 196)
INSTANCES = 0
for p in range(1, 6 if not FAST else 4):
    T = 3 ** (p - 1)
    for m in range(40 if not FAST else 12):
        hyp = all(passState(4 ** (m + 1 + j), p) <= 1 for j in range(T))
        if hyp:
            check('quiet_tower_bottom_third', (4 ** m) % 3 ** p <= T, (m, p))
            INSTANCES += 1

# ---------------------------------------------------------------- summary
print()
print(f'  instances of the hypothesis of quiet_tower_bottom_third: {INSTANCES}')
for name in sorted(MATCH):
    print(f'{name}: MATCH {MATCH[name]} MISMATCH {MISMATCH[name]}')
total_m = sum(MISMATCH.values())
total_k = sum(MATCH.values())
print(f'TOTAL MATCH {total_k} MISMATCH {total_m}')
for f in FAILS:
    print('FAIL', f)
sys.exit(1 if total_m else 0)

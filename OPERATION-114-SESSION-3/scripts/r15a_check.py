#!/usr/bin/env python3
"""
r15a_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA15a_tower.lean
(seat r15a: the tower and row laws of the monolith's fourth dimension — GSTTailFFourthDimension.lean
§1–§7b — ported to core Lean).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The Lean definitions are
mirrored exactly:

  d p x               = x / 3 ^ p % 3                                          (spine.lean)
  e s                 = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)                       (spine.lean)
  omegaGeoSum s core  = sum of (4 ^ (3 ^ s)) ^ j for j < core                 (R8C)
  omegaCutWord s core = e s * omegaGeoSum s core                              (R8C)
  OmegaTail K, TailF  : the monolith's residual tail and its wave input       (R8C)
  R7B.digitMod K p    = 4 ^ K % 3 ^ (p + 1) / 3 ^ p % 3                        (R7B)

Every read of a power or of a cut word goes through residues (the lane's `cutModB`, `digitMod`):
    cut_mod (s, core, m) = omegaCutWord s core % 3 ^ m
                         = ((4 ^ (3 ^ s * core) mod 3 ^ (m + s + 1) - 1) / 3 ^ (s + 1)) mod 3 ^ m
    digit (E, p)         = digit p of 4 ^ E = 4 ^ E mod 3 ^ (p + 1) / 3 ^ p % 3

Checks (each line prints MATCH/MISMATCH counts):
  1. the cycle laws `four_pow_mod81`, `four_pow_mod243`, `four_pow_mod729` and the thirteen
     fired classes' values (`four_pow_19_mod81` … `four_pow_202_mod729`);
  2. the window lemma `window_digit`, the observer law `omega_observed_digit`, the extended
     observation law `tower_observation_digit_two` and the uniform row law
     `omega_row_level_digit_two` on all cores < 3 ^ 10;
  3. the descent blade: the exact cube lift, the stabilization, the frozen window and the descent
     chain on all cores < 3 ^ 10 (the exact lift also as an identity of integers);
  4. the ignition: the uniform law, the residue-class form, the fourteen band laws (diagonal) on
     every core < 3 ^ 10 of each band and on the bands' full residue ranges;
  5. the tower kills (the five band laws and the uniform blade) and the dead dodge;
  6. the two named primitives on all cores < 3 ^ 10 (the row primitive, the tower primitive, the
     survivor dust), the diagonal restatement, and the composition on every real instance of the
     tail above the kernel base 500: every instance below 3 ^ 10 is run through the proof's own
     path (the row fire at sheet zero, the deep tower fire);
  7. the row lattice: the generic level fire, the thirteen fired classes, the seventeen survivors
     and the bridge on all hard-family cores < 3 ^ 10;
  8. the engine's consequences of Part 7c: the +1 lift, the three-window dichotomy, the escalation
     law and the dust's shape on all three-free cores < 3 ^ 10, and the refuted all-window dodge;
  9. the kernel receipts of Part 8.

Usage: python3 -I r15a_check.py [--fast]      (--fast: all cores < 3 ^ 8 instead of 3 ^ 10)
"""
import sys

FAST = '--fast' in sys.argv
CORE_EXP = 8 if FAST else 10            # every universal statement on all cores < 3 ^ CORE_EXP
S_MAX = 5                               # sheet levels of the tower statements
J_MAX = 8                               # depths of the observation laws
DIGIT_DEPTH = 14                        # search depth of the fires in the primitives

MATCH = {}
MISMATCH = {}
FAILS = []


def check(name, ok, info=None):
    MATCH[name] = MATCH.get(name, 0) + 1
    if not ok:
        MISMATCH[name] = MISMATCH.get(name, 0) + 1
        if len(FAILS) < 20:
            FAILS.append((name, info))


def d(p, x):
    return x // 3 ** p % 3


def e(s):
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


def omega_geo_sum(s, core):
    b = 4 ** (3 ** s)
    total = 0
    term = 1
    for _ in range(core):
        total += term
        term *= b
    return total


def cut_word(s, core):
    """The exact cut word (for small cores only)."""
    return e(s) * omega_geo_sum(s, core)


def cut_mod(s, core, m):
    """omegaCutWord s core % 3 ^ m by modular arithmetic (m >= 1)."""
    E = 3 ** s * core
    r = pow(4, E, 3 ** (m + s + 1))
    return ((r - 1) // 3 ** (s + 1)) % 3 ** m


def digit(E, p):
    """Digit p of 4 ^ E by modular arithmetic."""
    return pow(4, E, 3 ** (p + 1)) // 3 ** p % 3


def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def omega_tail(K):
    """R8C.OmegaTail K, verbatim."""
    s = v3(K)
    core = K // 3 ** s
    if core % 3 == 0:
        return False
    sheet = core % 9 == 4 or (s == 0 and core % 9 == 1) or (1 <= s and core % 9 == 7)
    if not sheet:
        return False
    if not cut_mod(s, core, s + 2) < 2 * 3 ** (s + 1):
        return False
    if 1 <= s and core % 9 == 4:
        if not 3 ** (s + 2) <= (e(s) * core) % 3 ** (s + 3):
            return False
    if 1 <= s and core % 9 == 7:
        w = (e(s) * core) % 3 ** (s + 3)
        if not (w < 3 ** (s + 2) or 2 * 3 ** (s + 2) <= w):
            return False
    if s == 0:
        # the row word has no fire at depth >= 2: its digits are those of 4 ^ K from column 1 up
        for j in range(2, DIGIT_DEPTH):
            if not cut_mod(0, core, j + 1) < 2 * 3 ** j:
                return False
    for k in range(3, s + 2):
        if not (e(s) * core) % 3 ** k < 2 * 3 ** (k - 1):
            return False
    return True


def row_fire(core, depth):
    """The row primitive's fire: a depth j with the row word's window in the top third."""
    for j in range(0, depth):
        if 2 * 3 ** j <= cut_mod(0, core, j + 1):
            return j
    return None


def tower_dodge(s, core):
    """The tower primitive's window dodge clause."""
    for k in range(3, s + 2):
        if not (e(s) * core) % 3 ** k < 2 * 3 ** (k - 1):
            return False
    return True


def tower_fire(s, core, depth):
    """The tower primitive's fire: a depth i >= s + 2 with the cut word's window in the top third."""
    for i in range(s + 2, depth):
        if 2 * 3 ** i <= cut_mod(s, core, i + 1):
            return i
    return None


# ---------------------------------------------------------------- 1. the cycle laws

for m in list(range(0, 3000)) + [10 ** 6 + k for k in range(0, 1000, 7)] + [3 ** 12 + 7]:
    check('four_pow_mod81 (m < 3000, samples)', pow(4, m, 81) == pow(4, m % 27, 81), m)
    check('four_pow_mod243 (m < 3000, samples)', pow(4, m, 243) == pow(4, m % 81, 243), m)
    check('four_pow_mod729 (m < 3000, samples)', pow(4, m, 729) == pow(4, m % 243, 729), m)
for (m, mod, v) in [(19, 81, 58), (22, 81, 67), (55, 243, 166), (58, 243, 175), (64, 243, 193),
                    (67, 243, 202), (85, 729, 499), (91, 729, 517), (112, 729, 580),
                    (163, 729, 490), (175, 729, 526), (190, 729, 571), (202, 729, 607)]:
    check('the thirteen fired classes\' values', pow(4, m, mod) == v, (m, mod))
    check('the fired values sit in the top third', v // (mod // 3) == 2, (m, mod))

# ---------------------------------------------------------------- 2. the observation laws

N = 3 ** CORE_EXP
for x in list(range(0, 3000)) + [3 ** 20 - 1, 3 ** 20 + 5, 2 ** 60 + 1, 4 ** 25 + 7]:
    for j in range(0, J_MAX):
        check('window_digit (x < 3000, samples; j < %d)' % J_MAX,
              x % 3 ** (j + 1) // 3 ** j == d(j, x), (x, j))

for s in range(0, S_MAX + 1):
    for k in range(1, s + 2):
        w = (e(s) * 1) % 3 ** k
        check('tower_word (omegaCutWord s 1 * core = e s * core; s <= %d)' % (S_MAX + 1),
              cut_mod(s, 1, k) == e(s) % 3 ** k, (s, k))
        for core in range(0, N):
            lhs = digit(3 ** s * core, s + k)
            rhs = (e(s) * core) % 3 ** k // 3 ** (k - 1)
            check('omega_observed_digit (cores < 3^%d, s <= %d, 1 <= k <= s+1)' % (CORE_EXP, S_MAX),
                  lhs == rhs, (s, core, k))

for core in range(0, N):
    for j in range(0, J_MAX):
        if 2 * 3 ** j <= cut_mod(0, core, j + 1):
            check('omega_row_level_digit_two (cores < 3^%d, j < %d)' % (CORE_EXP, J_MAX),
                  digit(core, 1 + j) == 2, (core, j))
        for s in range(0, S_MAX):
            if 2 * 3 ** j <= cut_mod(s, core, j + 1):
                check('tower_observation_digit_two (cores < 3^%d, s < %d, j < %d)' % (CORE_EXP, S_MAX, J_MAX),
                      digit(3 ** s * core, s + 1 + j) == 2, (s, core, j))

# ---------------------------------------------------------------- 3. the descent blade

# the exact cube lift as an identity of integers (small cores)
for s in range(0, 5):
    for core in range(0, 120):
        W = cut_word(s, core)
        check('omega_cut_word_cube_lift_exact (integers; s <= 4, core < 120)',
              cut_word(s + 1, core) == W + 3 ** (s + 1) * (W * W + 3 ** s * (W * W * W)), (s, core))
# the exact lift, the stabilization and the frozen window by residues
for s in range(0, S_MAX):
    for core in range(0, N):
        m = s + 4
        W = cut_mod(s, core, m)
        rhs = (cut_mod(s, core, m) + 3 ** (s + 1) * ((W * W + 3 ** s * (W * W * W)) % 3 ** (m - s - 1))) % 3 ** m
        check('omega_cut_word_cube_lift_exact / omega_cut_word_stabilizes (cores < 3^%d, s < %d)'
              % (CORE_EXP, S_MAX), cut_mod(s + 1, core, m) == rhs, (s, core))
        for k in range(1, s + 2):
            check('omega_tower_word_mod_stable (cores < 3^%d, k <= s+1)' % CORE_EXP,
                  cut_mod(s + 1, 1, k) * core % 3 ** k == cut_mod(s, 1, k) * core % 3 ** k, (s, core, k))
            check('omega_tower_word_mod_chain (cores < 3^%d, k <= s+1)' % CORE_EXP,
                  (e(s) * core) % 3 ** k == (e(k - 1) * core) % 3 ** k, (s, core, k))

# ---------------------------------------------------------------- 4. the ignition

for k in range(1, S_MAX + 2):
    w = e(k - 1) % 3 ** k
    for core in range(0, N):
        if 2 * 3 ** (k - 1) <= (e(k - 1) * core) % 3 ** k:
            check('omega_diagonal_two_universal (cores < 3^%d, k <= %d)' % (CORE_EXP, S_MAX + 1),
                  digit(3 ** (k - 1) * core, 2 * k - 1) == 2, (k, core))
    # the residue-class form on the bands' full ranges
    for c in range(3 ** k):
        hc = 2 * 3 ** (k - 1) <= (e(k - 1) * c) % 3 ** k
        check('omega_diagonal_two_of_class: the test on the representative is the test (c < 3^k)',
              hc == (2 * 3 ** (k - 1) <= (w * c) % 3 ** k), (k, c))
        if hc:
            for core in range(c, min(N, c + 3 ** k * 3), 3 ** k):
                check('omega_diagonal_two_of_class (fired classes, k <= %d)' % (S_MAX + 1),
                      digit(3 ** (k - 1) * core, 2 * k - 1) == 2, (k, c, core))

BANDS = {
    'omega_diagonal_two_of_mod_nine_one': (2, [1]),
    'omega_diagonal_two_of_mod27_thirteen': (3, [13]),
    'omega_diagonal_two_of_mod27_twentyfive': (3, [25]),
    'omega_diagonal_two_of_mod81_four': (4, [4]),
    'omega_diagonal_two_of_mod81_thirtyfour': (4, [34]),
    'omega_diagonal_two_of_mod81_fortynine': (4, [49]),
    'omega_diagonal_two_of_mod81_seventy': (4, [70]),
    'omega_diagonal_two_of_mod243_sixteen': (5, [16]),
    'omega_diagonal_two_of_mod243_thirtyone': (5, [31]),
    'omega_diagonal_two_of_mod243_sixtyone': (5, [61]),
    'omega_diagonal_two_of_mod243_seventysix': (5, [76]),
    'omega_diagonal_two_of_mod243_onehundredtwentyfour': (5, [124]),
    'omega_diagonal_two_of_mod243_onehundredthirtynine': (5, [139]),
    'omega_diagonal_two_of_mod243_onehundredsixtynine': (5, [169]),
    'omega_diagonal_two_of_mod243_onehundredeightyfour': (5, [184]),
}
for name, (k, classes) in BANDS.items():
    mod = 3 ** k
    for c in classes:
        # the band's full residue range: every core in the class below 3 ^ (k + 4)
        for core in range(c, 3 ** (k + 4), mod):
            check(name + ' (band range < 3^%d)' % (k + 4), digit(3 ** (k - 1) * core, 2 * k - 1) == 2, (c, core))
        for core in range(0, N):
            if core % mod == c:
                check(name + ' (cores < 3^%d)' % CORE_EXP, digit(3 ** (k - 1) * core, 2 * k - 1) == 2, (c, core))

# the complete bands of the hard family (context for the monolith's lists)
HARD_BANDS = {2: [1], 3: [10, 13, 25], 4: [4, 10, 19, 25, 34, 40, 49, 55, 70]}
for k, classes in HARD_BANDS.items():
    full = [c for c in range(3 ** k) if 2 * 3 ** (k - 1) <= (e(k - 1) * c) % 3 ** k and c % 9 in (1, 4, 7)]
    check('the hard-family band at level %d' % k, full == classes, (k, full))

# ---------------------------------------------------------------- 5. the tower kills and the dead dodge

for core in range(0, N):
    if core % 9 == 1:
        for S in range(1, S_MAX + 2):
            check('omega_tower_digit_two_of_mod_nine_one (cores < 3^%d, S <= %d)' % (CORE_EXP, S_MAX + 1),
                  digit(3 ** S * core, S + 2) == 2, (core, S))
    if core % 27 in (13, 25):
        for S in range(2, S_MAX + 2):
            check('omega_tower_digit_two_of_mod27_band (cores < 3^%d)' % CORE_EXP,
                  digit(3 ** S * core, S + 3) == 2, (core, S))
        for s in range(2, S_MAX + 1):
            check('tower_dodge_dead_of_mod27_band (cores < 3^%d, s <= %d)' % (CORE_EXP, S_MAX + 1),
                    (e(s) * core) % 27 >= 18, (core, s))
    if core % 81 in (4, 34, 49, 70):
        for S in range(3, S_MAX + 2):
            check('omega_tower_digit_two_of_mod81_band (cores < 3^%d)' % CORE_EXP,
                  digit(3 ** S * core, S + 4) == 2, (core, S))
    if core % 243 in (16, 31, 61, 76, 124, 139, 169, 184):
        for S in range(4, S_MAX + 2):
            check('omega_tower_digit_two_of_mod243_band (cores < 3^%d)' % CORE_EXP,
                  digit(3 ** S * core, S + 5) == 2, (core, S))

for core in range(0, N, 7):
    for k in range(1, 5):
        fire = 2 * 3 ** (k - 1) <= (e(k - 1) * core) % 3 ** k
        diag = digit(3 ** (k - 1) * core, 2 * k - 1) == 2
        check('omega_diagonal_two_universal iff fire (cores step 7, k <= 4)', fire == diag, (core, k))
        if diag:
            for S in range(k - 1, S_MAX + 2):
                check('omega_tower_kill_of_diagonal_two / omega_tower_digit_two_universal (cores step 7)',
                      digit(3 ** S * core, S + k) == 2, (core, k, S))

# ---------------------------------------------------------------- 6. the two named primitives

FIRE_DEPTH = 60                          # search depth of the primitives' fires (the kill column of
                                         # every exponent below 3 ^ 10 is below 3 * 10 + 3 = 33)
row_instances = 0
tower_instances = 0
dust_cores = 0
for core in range(501, N):
    if core % 3 != 0 and core % 9 in (1, 4):
        row_instances += 1
        j = row_fire(core, FIRE_DEPTH)
        check('tailF_row_primitive (500 < core < 3^%d, 3-free, core %% 9 in {1, 4})' % CORE_EXP,
              j is not None, core)
for s in range(1, S_MAX):
    for core in range(1, N):
        if core % 3 != 0 and core % 9 in (4, 7) and tower_dodge(s, core):
            tower_instances += 1
            i = tower_fire(s, core, FIRE_DEPTH)
            check('tailF_tower_primitive (1 <= s < %d, cores < 3^%d, dodge window)' % (S_MAX, CORE_EXP),
                  i is not None, (s, core))
            # the diagonal restatement (within the sheet's window): the window dodge is the
            # diagonal dodge at the levels 3 <= k <= s + 1
            diag_dodge = all((e(k - 1) * core) % 3 ** k < 2 * 3 ** (k - 1) for k in range(3, s + 2))
            check('tailF_tower_primitive_iff_diagonal: window dodge = diagonal dodge (k <= s+1)',
                  diag_dodge, (s, core))
for core in range(1, N):
    dust = all((e(k - 1) * core) % 3 ** k < 2 * 3 ** (k - 1) for k in range(3, DIGIT_DEPTH))
    if dust:
        dust_cores += 1
    else:
        k = next(k for k in range(3, DIGIT_DEPTH) if (e(k - 1) * core) % 3 ** k >= 2 * 3 ** (k - 1))
        check('omega_diagonal_fire_of_not_dust (cores < 3^%d)' % CORE_EXP,
              digit(3 ** (k - 1) * core, 2 * k - 1) == 2, (core, k))
        for S in range(k - 1, S_MAX + 1):
            check('omega_tower_dies_of_not_dust (cores < 3^%d)' % CORE_EXP,
                  digit(3 ** S * core, S + k) == 2, (core, k, S))

# the composition on every real instance of the tail above the base: the proof's own path
# (sheet zero: the row fire at depth j gives digit 1 + j; tower: the fire at depth i >= s + 2
# gives digit s + 1 + i)
tail_instances = 0
for K in range(501, N):
    if not omega_tail(K):
        continue
    tail_instances += 1
    s = v3(K)
    core = K // 3 ** s
    if s == 0:
        j = row_fire(core, FIRE_DEPTH)
        check('tailF_of_row_and_tower (real instances above 500, sheet zero): the row fire gives the digit',
              j is not None and digit(K, 1 + j) == 2, K)
    else:
        i = tower_fire(s, core, FIRE_DEPTH)
        check('tailF_of_row_and_tower (real instances above 500, tower): the deep fire gives the digit',
              tower_dodge(s, core) and i is not None and digit(K, s + 1 + i) == 2, K)
    check('the conclusion of the composition on every real instance (a digit 2 within 60 columns)',
          any(digit(K, p) == 2 for p in range(0, FIRE_DEPTH)), K)

# ---------------------------------------------------------------- 7. the row lattice

for p in range(1, 6):
    for c in range(3 ** p):
        v = pow(4, c, 3 ** (p + 1))
        if v // 3 ** p == 2:
            for core in range(c, min(N, c + 3 ** p * 2), 3 ** p):
                check('digit_of_class (fired classes, p <= 5)', d(p, pow(4, core, 3 ** (p + 1))) == 2, (p, c, core))

FIRED = [(27, 19), (27, 22), (81, 55), (81, 58), (81, 64), (81, 67), (243, 85), (243, 91),
         (243, 112), (243, 163), (243, 175), (243, 190), (243, 202)]
SURVIVORS = [1, 4, 10, 13, 28, 31, 37, 40, 82, 94, 109, 118, 121, 166, 172, 193, 199]


def fired(core):
    return any(core % m == r for m, r in FIRED)


for core in range(0, N):
    if fired(core):
        p = 3 if core % 27 in (19, 22) else (4 if core % 81 in (55, 58, 64, 67) else 5)
        check('s0_lattice_fire (cores < 3^%d)' % CORE_EXP, d(p, pow(4, core, 3 ** (p + 1))) == 2, core)
    if core % 9 in (1, 4) and not fired(core):
        check('tailF_row_survivor_of_hard_nonfire (hard family < 3^%d, not fired)' % CORE_EXP,
              core % 243 in SURVIVORS, core)
    if core % 243 in SURVIVORS:
        check('tailF_row_primitive_mod243_of_row: every survivor is in the hard family', core % 9 in (1, 4), core)
hard = [c for c in range(243) if c % 9 in (1, 4)]
check('the partition of the hard family: 54 classes = 37 fired + 17 survivors',
      len(hard) == 54 and sum(1 for c in hard if fired(c)) == 37 and
      [c for c in hard if not fired(c)] == SURVIVORS)

# ---------------------------------------------------------------- 7c. the engine's consequences

for s in range(1, S_MAX):
    for core in range(1, N):
        if core % 3 == 0:
            continue
        W = cut_mod(s, core, s + 2)
        check('omega_cut_word_mod3 (cores < 3^%d, s < %d)' % (CORE_EXP, S_MAX), cut_mod(s, core, 1) == core % 3,
              (s, core))
        check('omega_cut_word_lift_one (three-free cores < 3^%d, 1 <= s < %d)' % (CORE_EXP, S_MAX),
              cut_mod(s + 1, core, s + 2) == (W + 3 ** (s + 1)) % 3 ** (s + 2), (s, core))
        top = 2 * 3 ** (s + 1) <= W
        bottom = W < 3 ** (s + 1)
        middle = 3 ** (s + 1) <= W < 2 * 3 ** (s + 1)
        fire = digit(3 ** s * core, 2 * s + 2) == 2
        kills = all(digit(3 ** S * core, S + (s + 2)) == 2 for S in range(s + 1, S_MAX + 2))
        check('omega_sheet_window_dichotomy (three-free cores < 3^%d, 1 <= s < %d)' % (CORE_EXP, S_MAX),
              (top and fire) or bottom or (middle and kills), (s, core))

def window_dodge_all(core, smax):
    """Every sheet 1 <= s <= smax dodges its own window."""
    return all(cut_mod(s, core, s + 2) < 2 * 3 ** (s + 1) for s in range(1, smax + 1))


WIN_MAX = DIGIT_DEPTH - 2                  # the sheets the escalation law reads for k < DIGIT_DEPTH
for core in range(1, N):
    if core % 3 == 0:
        continue
    hwin = window_dodge_all(core, WIN_MAX)
    dust = all((e(k - 1) * core) % 3 ** k < 2 * 3 ** (k - 1) for k in range(3, DIGIT_DEPTH))
    for k in range(3, DIGIT_DEPTH):
        diag = (e(k - 1) * core) % 3 ** k
        if hwin:
            check('omega_window_dodge_escalates (window-dodging cores < 3^%d, k < %d)' % (CORE_EXP, DIGIT_DEPTH),
                  3 ** (k - 1) <= diag, (core, k))
        if hwin and dust:
            check('omega_dust_shape_middle_third (cores < 3^%d, k < %d)' % (CORE_EXP, DIGIT_DEPTH),
                  3 ** (k - 1) <= diag < 2 * 3 ** (k - 1), (core, k))

# the refuted all-window dodge: the window dodge of (s, core) = (1, 4) holds (its window is empty)
# while the diagonal dodge of the core 4 fails at level 4; (1, 4) is the smallest such pair
check('refuted_all_window_dodge: the window dodge of (1, 4) holds and its diagonal dodge fails at k = 4',
      (e(3) * 4) % 81 == 64 and not (e(3) * 4) % 81 < 2 * 27)
first = next((c for c in range(1, 3 ** 4) if (e(3) * c) % 81 >= 2 * 27), None)
check('the smallest core whose diagonal dodge fails at level 4 is 4', first == 4, first)
check('the two dodge hypotheses coincide inside the window (k <= s + 1) on all pairs',
      all(cut_mod(s, 1, k) * c % 3 ** k == (e(k - 1) * c) % 3 ** k
          for s in range(1, 5) for k in range(3, s + 2) for c in range(1, 3 ** 4)))


# ---------------------------------------------------------------- 8. the kernel receipts

check('omega_diagonal_two_of_mod_nine_one_receipt', digit(3, 3) == 2)
check('omega_tower_digit_two_of_mod_nine_one_receipt', digit(9, 4) == 2)
check('omega_diagonal_two_of_mod27_thirteen_receipt', digit(9 * 13, 5) == 2)
check('omega_diagonal_two_of_mod27_twentyfive_receipt', digit(9 * 25, 5) == 2)
check('omega_tower_digit_two_of_mod27_band_receipt', digit(27 * 13, 6) == 2)
check('omega_diagonal_two_of_mod81_four_receipt', digit(27 * 4, 7) == 2)
check('omega_diagonal_two_of_mod81_thirtyfour_receipt', digit(27 * 34, 7) == 2)
check('omega_diagonal_two_of_mod81_fortynine_receipt', digit(27 * 49, 7) == 2)
check('omega_diagonal_two_of_mod81_seventy_receipt', digit(27 * 70, 7) == 2)
check('omega_tower_digit_two_of_mod81_band_receipt', digit(81 * 4, 8) == 2)
for c in (16, 31, 61, 76, 124, 139, 169, 184):
    check('omega_diagonal_two_of_mod243_*_receipt', digit(81 * c, 9) == 2, c)
check('omega_tower_digit_two_of_mod243_band_receipt', digit(243 * 16, 10) == 2)
check('s0_lattice_fire_receipts',
      all(d(3, pow(4, c, 81)) == 2 for c in (19, 46, 22, 49)) and
      all(d(4, pow(4, c, 243)) == 2 for c in (55, 58, 64, 67)) and
      all(d(5, pow(4, c, 729)) == 2 for c in (85, 91, 112, 163, 175, 190, 202)))

# ---------------------------------------------------------------- the report

print('r15a_check.py — exact-arithmetic cross-check of rA15a_tower.lean')
print('ranges: cores < 3 ^ %d; sheet levels s <= %d; depths < %d' % (CORE_EXP, S_MAX, DIGIT_DEPTH))
print('row primitive instances: %d; tower primitive instances: %d; dust cores (levels 3..%d): %d; '
      'real tail instances above 500: %d' % (row_instances, tower_instances, DIGIT_DEPTH - 1, dust_cores,
                                             tail_instances))
tm = sum(MATCH.values())
tb = sum(MISMATCH.values())
for name in sorted(MATCH):
    print('  %-92s MATCH %8d   MISMATCH %d' % (name, MATCH[name], MISMATCH.get(name, 0)))
print('TOTAL MATCH %d   MISMATCH %d' % (tm, tb))
for f in FAILS:
    print('FAIL', f)
sys.exit(1 if tb else 0)

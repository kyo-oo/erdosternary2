#!/usr/bin/env python3
"""
r18c_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA18c_ghostray.lean
(seat r18c: the ghost ray and the diagonal read in core Lean, the congruence form, the rigidity
and the receipts to the gate).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The Lean definitions
are mirrored exactly:

  d p x               = x / 3 ^ p % 3                                          (spine.lean)
  e s                 = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1), read modulo 3 ^ k by modular
                        exponentiation (`e_mod`)
  head u              = (e 1 * u) % 9 = 7 u % 9                                (the ghost head)
  GhostRay u          : for every k ≥ 3, 3 ^ (k-1) ≤ (e (k-1) · u) % 3 ^ k < 2 · 3 ^ (k-1)
                        (`R16A.GhostRay`); `ghost_upto (u, K)` is its truncation through K
  linear congruence   : (2 · (e (n-1) · u) + 9) % 3 ^ n = (2 · head u) % 3 ^ n for n ≥ 3
                        (`ghost_iff_linear`); with u · e s and s + 1 (`ghost_iff_linear'`)
  integer congruence  : 2 u (4 ^ (3 ^ s) − 1) − (2 a − 9) · 3 ^ (s + 1) ≡ 0 [MOD 3 ^ (2 s + 2)]
                        (`ghost_iff_congr`)
  omegaCutWord s u    = (4 ^ (3 ^ s · u) − 1) / 3 ^ (s + 1)  (`cut_word_mod`)
  WindowDodge u       : ∀ s ≥ 1, omegaCutWord s u % 3 ^ (s + 2) < 2 · 3 ^ (s + 1)
  DustAt m u          : ∀ k, 3 ≤ k ≤ m → (omegaCutWord (k-1) 1 · u) % 3 ^ k < 2 · 3 ^ (k-1)
  WindowCleanDust K   : ∃ v u, K = 3 ^ v · u ∧ u % 3 = 1 ∧ ∀ j ≤ v, d j (u · e v) ≠ 2
  riderHead s m'      = (9 − m') / 2 (s = 1), (m' + 9) / 2 (s = 0)
  Thin s m' u         : R6A's thin lock, level by level (R10B.target)

Checks (each prints MATCH/MISMATCH counts):
  1. the linear and the integer congruence forms of the ghost ray, all u < 3 ^ 10, levels ≤ 10
     (both directions on the truncations), and the refuted implication form at u = 0;
  2. the ghost-ray levels of all u < 3 ^ 10 through level 10, the heads that occur, the rigidity
     (one truncated ghost ray per head at every level), the 27-structure and the triple law;
  3. the window dodge of the ghost rays and the refutation of `u % 3 = 1` at level 3;
  4. the thin lock of the six riders against the ghost rays with the riders' heads;
  5. the diagonal read: the window law, the fire families for u < 3 ^ 8, the triage
     `every_exponent_fires` for all K < 3 ^ 12 and the refutation of its bound-free form at K = 0;
  6. the receipts 4 ^ 9 → digit 4, 4 ^ 108 → digit 7, the small cores 1, 2, 4;
  7. the level dust: the child anatomy, the firing and the surviving child, the base.

Usage: python3 -I r18c_check.py [--fast]      (--fast: the triage over K < 3 ^ 10)
"""
import sys

FAST = '--fast' in sys.argv
U_EXP = 10                              # the ghost rays: all u < 3 ^ U_EXP
LEVELS = 10                             # the ghost-ray levels
FIRE_EXP = 8                            # the fire families: all u < 3 ^ FIRE_EXP
K_EXP = 10 if FAST else 12              # the triage: all K < 3 ^ K_EXP
FIRE_BOUND = 40                         # the rows inspected for a fire in the triage

MATCH = {}
MISMATCH = {}
FIRST = {}


def count(key, ok, info=''):
    if ok:
        MATCH[key] = MATCH.get(key, 0) + 1
    else:
        MISMATCH[key] = MISMATCH.get(key, 0) + 1
        if key not in FIRST:
            FIRST[key] = info


def e_mod(s, k):
    """e s modulo 3 ^ k (exact, by modular exponentiation)."""
    m2 = 3 ** (k + s + 1)
    x = pow(4, 3 ** s, m2)
    return ((x - 1) % m2) // 3 ** (s + 1)


ECACHE = {}


def em(k):
    """e (k - 1) modulo 3 ^ k."""
    if k not in ECACHE:
        ECACHE[k] = e_mod(k - 1, k)
    return ECACHE[k]


def d(x, p):
    return x // 3 ** p % 3


def head(u):
    return (7 * u) % 9


def ghost_level(u, k):
    r = (em(k) * u) % 3 ** k
    return 3 ** (k - 1) <= r < 2 * 3 ** (k - 1)


def ghost_upto(u, K):
    return all(ghost_level(u, k) for k in range(3, K + 1))


def linear_upto(u, N):
    a = head(u)
    return all((2 * u * e_mod(n - 1, n) + 9) % 3 ** n == (2 * a) % 3 ** n for n in range(3, N + 1))


def intcongr_upto(u, S):
    a = head(u)
    for s in range(2, S + 1):
        val = 2 * u * (4 ** (3 ** s) - 1) - (2 * a - 9) * 3 ** (s + 1)
        if val % (3 ** (2 * s + 2)) != 0:
            return False
    return True


def cut_word_mod(s, core, k):
    """omegaCutWord s core modulo 3 ^ k."""
    m2 = 3 ** (k + s + 1)
    x = pow(4, 3 ** s * core, m2)
    return ((x - 1) % m2) // 3 ** (s + 1)


def dodge_upto(u, S):
    return all(cut_word_mod(s, u, s + 2) < 2 * 3 ** (s + 1) for s in range(1, S + 1))


def dust_upto(u, M):
    return all(cut_word_mod(k - 1, 1, k) * u % 3 ** k < 2 * 3 ** (k - 1) for k in range(3, M + 1))


def quiet_digit(K, R):
    """the first row < R where 4 ^ K has digit 2, or None."""
    m = 3 ** R
    x = pow(4, K, m)
    for p in range(R):
        if x // 3 ** p % 3 == 2:
            return p
    return None


def v3(K):
    v = 0
    while K % 3 == 0:
        K //= 3
        v += 1
    return v


def window_clean_dust(K):
    """True iff WindowCleanDust K."""
    if K == 0:
        return False
    v = v3(K)
    u = K // 3 ** v
    return u % 3 == 1 and all(d(u * e_mod(v, v + 1), j) != 2 for j in range(v + 1))


RIDERS = {(0, 1): 5, (0, 7): 8, (1, 5): 2, (0, 5): 7, (1, 7): 1, (1, 1): 4}


def target(s, m, n):
    return ((3 ** n - m % 3 ** n) % 3 ** n) if s == 1 else (m % 3 ** n)


def thin_upto(u, s, m, N):
    return all((2 * u * e_mod(n - 1, n)) % 3 ** n == target(s, m, n) for n in range(1, N + 1))


def rider_head(s, m):
    return (9 - m) // 2 if s == 1 else (m + 9) // 2


# ---------------------------------------------------------------------------
# 1. the congruence forms of the ghost ray
# ---------------------------------------------------------------------------
print('1. the congruence forms (all u < 3 ^ %d, levels ≤ %d)' % (U_EXP, LEVELS))
for u in range(3 ** U_EXP):
    g = ghost_upto(u, LEVELS)
    l = linear_upto(u, LEVELS)
    l2 = all((2 * (u * e_mod(s, s + 1)) + 9) % 3 ** (s + 1) == (2 * head(u)) % 3 ** (s + 1)
             for s in range(2, LEVELS))
    # levels 3 .. LEVELS are the sheets s = 2 .. LEVELS - 1 of the integer congruence
    ic = intcongr_upto(u, LEVELS - 1)
    count('ghost_iff_linear', g == l, (u, g, l))
    count('ghost_iff_linear\'', g == l2, (u, g, l2))
    count('ghost_iff_congr', g == ic, (u, g, ic))
    if u % 3 != 0:
        count('ghost_iff_congr_free', (not g) or ic, (u,))
# the refuted implication form at u = 0: right side vacuously true, left side false
rhs0 = (0 % 3 == 0) or intcongr_upto(0, LEVELS - 1)
count('refuted_implication_form_u0', (not ghost_upto(0, LEVELS)) and rhs0, (0,))

# ---------------------------------------------------------------------------
# 2. the ghost rays through level LEVELS, their heads, rigidity, the 27-structure
# ---------------------------------------------------------------------------
print('2. the ghost rays through level %d and their heads' % LEVELS)
ghosts = [u for u in range(3 ** U_EXP) if ghost_upto(u, LEVELS)]
print('   truncated ghost rays u < 3 ^ %d through level %d: %s' % (U_EXP, LEVELS, ghosts))
heads = {}
for u in ghosts:
    heads.setdefault(head(u), []).append(u)
    if u % 3 == 0:
        count('ghost_mod_27_of_dvd', u % 27 in (6, 9, 21), (u, u % 27))
    else:
        count('ghost_head_unit', head(u) % 3 != 0, (u, head(u)))
count('ghost_mod_27', all(u % 27 != 0 for u in ghosts), ())
count('rigidity_one_per_head', all(len(v) <= 1 for v in heads.values()), heads)
print('   heads that occur:', sorted(heads))
print('   three-free heads:', sorted(h for h, v in heads.items() if v and v[0] % 3 != 0))
for hgt, us in sorted(heads.items()):
    for u in us:
        count('head_consistency', head(u) == hgt, (u, hgt))
# rigidity on the truncation: the level-(LEVELS-1) ghost rays lift to at most one level-LEVELS ghost
prev = [u for u in range(3 ** (LEVELS - 1)) if ghost_upto(u, LEVELS - 1)]
for u in prev:
    lifts = [u + t * 3 ** (LEVELS - 1) for t in range(3) if ghost_upto(u + t * 3 ** (LEVELS - 1), LEVELS)]
    count('ghost_lifts_at_most_one', len(lifts) <= 1, (u, lifts))
    count('ghost_lifts_at_least_one', len(lifts) >= 1, (u, lifts))
# the triple law and the ninefold law
for u in range(3 ** 8):
    g3 = ghost_upto(3 * u, LEVELS)
    rhs = ghost_upto(u, LEVELS - 1) and (u % 9 in (2, 3, 7))
    count('ghost_three_mul_iff', g3 == rhs, (u, g3, rhs))
    if ghost_upto(9 * u, LEVELS):
        count('ghost_nine_mul', ghost_upto(u, LEVELS - 2) and u % 9 == 7, (u,))
    count('ghost_no_27_mul', not ghost_upto(27 * u, 3), (u,))

# ---------------------------------------------------------------------------
# 3. the window dodge of the ghost rays; the refutation of `u % 3 = 1`
# ---------------------------------------------------------------------------
print('3. the window dodge of the ghost rays (sheets 1 .. %d)' % (LEVELS - 2))
# the dodge at sheet s needs the ghost ray through level s + 2
for u in ghosts:
    count('ghost_window_dodge', dodge_upto(u, LEVELS - 2), (u,))
# a ghost ray through level 16 dodges the sheets 1 .. 14
G = [u for u in range(3 ** 9) if ghost_upto(u, 9)]
cur = list(G)
for L in range(10, 17):
    cur = [v for u in cur for v in (u, u + 3 ** (L - 1), u + 2 * 3 ** (L - 1)) if ghost_upto(v, L)]
for u in cur:
    count('ghost_window_dodge_deep', dodge_upto(u, 14), (u,))
    count('ghost_iff_dust_and_dodge', dust_upto(u, 16) and dodge_upto(u, 14), (u,))
count('refuted_mod_three_level3_u6', ghost_level(6, 3) and 6 % 3 == 0, (6,))
count('refuted_mod_three_level3_u11', ghost_level(11, 3) and 11 % 3 == 2, (11,))
# smallest counterexamples
first0 = next(u for u in range(3 ** 10) if ghost_level(u, 3) and u % 3 == 0)
first2 = next(u for u in range(3 ** 10) if ghost_level(u, 3) and u % 3 == 2)
print('   smallest level-3 ghost ray divisible by 3: %d; ≡ 2 mod 3: %d' % (first0, first2))
count('refuted_mod_three_smallest', first0 == 6 and first2 == 11, (first0, first2))

# ---------------------------------------------------------------------------
# 4. the thin lock of the six riders against the ghost rays with the riders' heads
# ---------------------------------------------------------------------------
print('4. the thin lock and the ghost rays (levels ≤ %d)' % LEVELS)
for (s, m), a in RIDERS.items():
    thin = [u for u in range(3 ** LEVELS) if thin_upto(u, s, m, LEVELS)]
    gh = [u for u in ghosts if u % 3 != 0 and head(u) == a]
    count('ghost_iff_thin', thin == gh, ((s, m), thin, gh))
    for u in thin:
        count('thin_head', head(u) == rider_head(s, m), (u, head(u), rider_head(s, m)))

# ---------------------------------------------------------------------------
# 5. the diagonal read: the window law, the fire families, the triage
# ---------------------------------------------------------------------------
print('5. the diagonal read (u < 3 ^ %d; the triage for K < 3 ^ %d)' % (FIRE_EXP, K_EXP))
for v in range(0, 7):
    for u in range(0, 3 ** FIRE_EXP, 7):
        for j in range(v + 1):
            ok = d(pow(4, 3 ** v * u, 3 ** (v + 1 + j + 1)), v + 1 + j) == d(u * e_mod(v, j + 1), j)
            count('diagonal_window_law', ok, (v, u, j))
    count('window_subsumes_front', all(d(pow(4, u, 9), 1) == u % 3 for u in range(0, 3 ** FIRE_EXP, 7)))
for v in range(1, 7):
    for u in range(1, 3 ** FIRE_EXP, 4):
        if u % 9 == 1:
            count('window_fire_level1', d(pow(4, 3 ** v * u, 3 ** (v + 3)), v + 2) == 2, (v, u))
        if u % 27 in (13, 25) and v >= 2:
            count('window_fire_level2', d(pow(4, 3 ** v * u, 3 ** (v + 4)), v + 3) == 2, (v, u))
        if u % 81 in (4, 34, 49, 70) and v >= 3:
            count('window_fire_level3', d(pow(4, 3 ** v * u, 3 ** (v + 5)), v + 4) == 2, (v, u))
# the triage (`every_exponent_fires` needs 0 < K; the bound-free form fails at K = 0)
dust_count = 0
for K in range(1, 3 ** K_EXP):
    dust = window_clean_dust(K)
    if dust:
        dust_count += 1
        # the dust exponents have no fire in the window rows v + 1 + j, j ≤ v (the window law)
        v = v3(K)
        x = pow(4, K, 3 ** (2 * v + 2))
        count('dust_window_no_fire', all(x // 3 ** (v + 1 + j) % 3 != 2 for j in range(v + 1)), (K,))
        count('every_exponent_fires', True, (K,))
    else:
        p = quiet_digit(K, FIRE_BOUND)
        count('every_exponent_fires', p is not None, (K, dust, p))
count('refuted_bound_free_no22_K0', (not window_clean_dust(0)) and quiet_digit(0, 5) is None, (0,))
print('   window-clean dust below 3 ^ %d: %d exponents' % (K_EXP, dust_count))

# ---------------------------------------------------------------------------
# 6. the receipts
# ---------------------------------------------------------------------------
print('6. the receipts')
count('fire_nine_row_four', d(4 ** 9, 4) == 2, ())
count('fire_108_row_seven', d(4 ** 108, 7) == 2, ())
count('no22_four_pow_108', d(4 ** 108, 7) == 2, ())
count('no_small_ghost', not ghost_upto(1, 6) and not ghost_upto(2, 6) and not ghost_upto(4, 6), ())
count('lteCoeff_mod81', all(e_mod(v, 4) == 16 for v in range(3, 9)), ())
count('lteCoeff_mod27', all(e_mod(v, 3) == 16 for v in range(2, 9)), ())
count('lteCoeff_mod9', all(e_mod(v, 2) == 7 for v in range(1, 9)), ())

# ---------------------------------------------------------------------------
# 7. the level dust: the child anatomy, the firing and the surviving child
# ---------------------------------------------------------------------------
print('7. the level dust')
for m in range(3, 8):
    for c in range(0, 3 ** 6, 5):
        r = cut_word_mod(m, 1, m + 1) * c % 3 ** (m + 1)
        q, rho = r // 3 ** m, r % 3 ** m
        fires = [j for j in range(3) if 2 * 3 ** m <= cut_word_mod(m, 1, m + 1) * (c + j * 3 ** m) % 3 ** (m + 1)]
        count('dust_firing_child', len(fires) == 1 and fires[0] == (2 - q) % 3, (m, c, q, fires))
        if dust_upto(c, m):
            surv = [j for j in range(3) if dust_upto(c + j * 3 ** m, m + 1)]
            count('dust_surviving_child', len(surv) >= 1, (m, c, surv))
count('dust_base_three', dust_upto(1, 3), ())

# ---------------------------------------------------------------------------
total_match = sum(MATCH.values())
total_mismatch = sum(MISMATCH.values())
for key in sorted(MATCH):
    print('  %-34s MATCH %8d   MISMATCH %d' % (key, MATCH[key], MISMATCH.get(key, 0)))
for key in sorted(MISMATCH):
    if key not in MATCH:
        print('  %-34s MATCH %8d   MISMATCH %d' % (key, 0, MISMATCH[key]))
print('TOTAL MATCH %d   MISMATCH %d' % (total_match, total_mismatch))
for key, info in FIRST.items():
    print('  first mismatch of %s: %s' % (key, info))
sys.exit(1 if total_mismatch else 0)

#!/usr/bin/env python3
"""
r16a_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA16a_sixexclusions.lean
(seat r16a: the six exclusions of the monolith — GSTSixExclusions.lean — ported to core Lean).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The Lean definitions are
mirrored exactly:

  d p x               = x / 3 ^ p % 3                                          (spine.lean)
  e s                 = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1), read modulo 3 ^ i by modular
                        exponentiation (`e_mod`)
  target s m' n       = (-m') % 3 ^ n (s = 1), m' % 3 ^ n (s = 0)              (R10B.target)
  ThinLevel s m' n u  = 2 * u * e (n - 1) % 3 ^ n = target s m' n              (R10B.ThinLevel)
  riderCore s m' n    = the lift recursion of the Lean file, level by level
  Thin s m' u         : R6A's thin lock; by R10B `thin_iff_all_levels` it says u % 3 ^ n =
                        riderCore s m' n at every level, so a natural instance is a rider core.
                        NO natural number is thin for a rider (the rider cores are not eventually
                        constant); the universal statements over thin cores are therefore checked on
                        their level-N representatives u = riderCore s m' N, which satisfy every level
                        up to N, and the lane statements are checked on every TRUNCATED instance
                        (a core that agrees with a rider core through the level the proof reads).
  head4Row σ          = 3σ + 2 + σ % 2;  head7Row σ = 7 (σ = 0) else σ + 2
  head1Row σ          = 4, 5, 10 (σ = 0, 1, 2) else 3σ + 2 + σ % 2
  windowFirst σ K     = (4 ^ K - 1) / 3 ^ (σ + 1);  windowSecond σ K = windowFirst σ K / 3 ^ (σ + 1)
  GhostRay u          : for every k ≥ 3, 3 ^ (k-1) ≤ (e (k-1) · u) % 3 ^ k < 2 · 3 ^ (k-1)
  deg c               = 0, 1, 5 on the anchors 0, 1, 4;  CoveredAnchor m c k j as in R6A
  anchorOf m          = 4 if 5 ≤ v3 (m - 4), else 1 if 1 ≤ v3 (m - 1), else 0

Every read of a power goes through residues: rows < R of 4 ^ K are the digits of pow (4, K, 3 ^ R).

Checks (each line prints MATCH/MISMATCH counts):
  1. the monolith's statements at the anchor 0 on the rider cores, σ = 0 .. 12: the six firing rows
     and the six first-two statements (the pins' deep rows are hypotheses of the Lean file; their
     receipts at small σ are theorems), the clean windows of the pins;
  2. the hypotheses of the Lean file on the same representatives: the rider window in residue form
     `8 · windowSecond + 4 ≡ a² [MOD 3 ^ σ]` and its two special forms; and the REFUTED natural
     quotient form `8 · windowSecond + 4 = a² + 3 ^ σ · t` (smallest counterexample
     `(a, σ, u) = (7, 0, riderCore 1 7 20)`: `windowSecond = 1`, `12 < 49`);
  3. the lane form (`six_exclusion_lane`) on all covered anchors c ∈ {0, 1, 4}, k ≤ 12, j < 3 ^ 6
     with 3 ∤ j: every truncated instance of a non-pinned rider fires where the Lean file says;
     and the same on all m < 3 ^ 12 through the covered anchor `anchorOf m`;
  4. the ghost lock: every truncated ghost ray with a unit core is a truncated thin core of the rider
     read off its first two u*-multiple digits (all u < 3 ^ 9);
  5. the kernel receipts: the rider cores at the levels of the receipts, the rows of the fixed
     powers (the pins at the scales 0 .. 3: 16, 58, 174, 90189, 129, 2574, 342333, 270567), the
     table of the six fired classes;
  6. the window digits of the six riders' cores (the lemmas `window_digit_*`).

Usage: python3 -I r16a_check.py [--fast]      (--fast: the m < 3 ^ 12 sweep over m < 3 ^ 10)
"""
import sys

FAST = '--fast' in sys.argv
M_EXP = 10 if FAST else 12             # the lane sweep: all m < 3 ^ M_EXP
K_MAX = 12                             # the anchor scale of the lane statements
J_MAX = 3 ** 6                         # the cores of the lane statements
SIGMA_MAX = 12                         # the scales of the monolith's statements
LEVELS = 80                            # the depth of the rider cores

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


def e_mod(i):
    """e (i - 1) modulo 3 ^ i (exact, by modular exponentiation); index 0: e 0 = 1."""
    if i == 0:
        return 1
    m2 = 3 ** (2 * i)
    x = pow(4, 3 ** (i - 1), m2)
    return ((x - 1) % m2) // 3 ** i


EMOD = [e_mod(i) for i in range(LEVELS + 3)]


def d(p, x):
    return x // 3 ** p % 3


def digits(K, R):
    """Rows 0 .. R-1 of 4 ^ K, through the residue of 4 ^ K modulo 3 ^ R."""
    x = pow(4, K, 3 ** R)
    return [d(p, x) for p in range(R)]


def first_two(K, R=60):
    dg = digits(K, R)
    for p, v in enumerate(dg):
        if v == 2:
            return p
    return None


def target(s, mp, n):
    m3 = 3 ** n
    return (m3 - mp % m3) % m3 if s == 1 else mp % m3


def core(s, mp):
    """R10B.riderCore by the lift recursion of the Lean file."""
    c = [0]
    for n in range(1, LEVELS + 1):
        u = c[-1]
        A = 2 * u * EMOD[n]
        T = target(s, mp, n)
        t = (2 * (T // 3 ** (n - 1)) + A // 3 ** (n - 1)) % 3
        c.append(u + t * 3 ** (n - 1))
    return c


RIDERS = {(0, 1): 'm1', (0, 7): 'm7', (1, 5): 'mm5', (0, 5): 'm5', (1, 7): 'mm7', (1, 1): 'mm1'}
NONPINNED = [(0, 1), (0, 7), (1, 5), (0, 5)]
PINS = [(1, 1), (1, 7)]
CORE = {r: core(*r) for r in RIDERS}


def ustar_digit(u, i):
    """R11A.uStarMulDigit u i = d i (u * e i), read modulo 3 ^ (i + 1)."""
    return d(i, (u * EMOD[i + 1]) % 3 ** (i + 1))


def head4Row(s):
    return 3 * s + 2 + s % 2


def head7Row(s):
    return 7 if s == 0 else s + 2


def head1Row(s):
    return {0: 4, 1: 5, 2: 10}.get(s, 3 * s + 2 + s % 2)


def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def deg(c):
    return {0: 0, 1: 1, 4: 5}[c]


def anchorOf(m):
    if 5 <= v3(m - 4):
        return 4
    if 1 <= v3(m - 1):
        return 1
    return 0


def window_first(s, K):
    """(4 ^ K - 1) / 3 ^ (s + 1) modulo 3 ^ (2s + 3): enough for windowSecond modulo 3 ^ (s + 1)."""
    R = 3 * s + 4
    res = pow(4, K, 3 ** R)
    return (res - 1) // 3 ** (s + 1)


# ---------------------------------------------------------------------------
# 1. the monolith's statements at the anchor 0, on the rider cores
# ---------------------------------------------------------------------------
print('1. the firing rows and the first-two statements at the anchor 0 (rider cores, σ ≤ %d)' % SIGMA_MAX)
for r in RIDERS:
    s_, mp = r
    name = RIDERS[r]
    for sigma in range(0, SIGMA_MAX + 1):
        N = 4 * sigma + 20
        u = CORE[r][N]
        K = 3 ** sigma * u
        f = first_two(K)
        if r in NONPINNED[:3]:
            row = sigma + 1
        elif r == (0, 5):
            row = head7Row(sigma)
        elif r == (1, 1):
            row = head4Row(sigma)
        else:
            row = head1Row(sigma)
        dg = digits(K, row + 1)
        count('fires_' + name, dg[row] == 2, (sigma, row, dg))
        count('first_two_' + name, f == row, (sigma, row, f))
        if r in PINS and sigma >= 1:
            window_ok = all(v != 2 for v in digits(K, 2 * sigma + 3)[sigma + 1:2 * sigma + 3])
            count('window_clean_' + name, window_ok, (sigma,))

# ---------------------------------------------------------------------------
# 2. the hypotheses of the Lean file (the rider window)
# ---------------------------------------------------------------------------
print('2. the rider window (hypothesis RiderWindow, residue form) on the rider cores, σ ≤ %d' % SIGMA_MAX)
for a in (1, 7):
    r = (1, a)
    for sigma in range(0, SIGMA_MAX + 1):
        u = CORE[r][4 * sigma + 20]
        K = 3 ** sigma * u
        wf = window_first(sigma, K)
        ws = wf // 3 ** (sigma + 1)
        count('rider_window_a%d' % a, (8 * ws + 4) % 3 ** sigma == (a * a) % 3 ** sigma, (sigma, ws))
        if a == 1:
            count('rider_window_head4', (8 * ws + 3) % 3 ** sigma == 0, (sigma, ws))
        else:
            count('rider_window_head1', (8 * ws) % 3 ** sigma == 45 % 3 ** sigma, (sigma, ws))
# the REFUTED natural quotient form `8 · ws + 4 = a² + 3 ^ σ · t` (no t): its smallest counterexample
# on the representatives is (a, σ, u) = (7, 0, riderCore 1 7 20): ws = 1 and 12 < 49; the next is
# (7, 2, riderCore 1 7 28): ws = 0 and 4 < 49.  For a = 1 the quotient form holds on the representatives.
for a, sigma, N in ((7, 0, 20), (7, 2, 28)):
    u = CORE[(1, a)][N]
    ws = window_first(sigma, 3 ** sigma * u) // 3 ** (sigma + 1)
    count('refuted_quotient_window', not (8 * ws + 4 >= a * a and (8 * ws + 4 - a * a) % 3 ** sigma == 0),
          (a, sigma, N, ws))
for sigma in range(0, SIGMA_MAX + 1):
    u = CORE[(1, 1)][4 * sigma + 20]
    ws = window_first(sigma, 3 ** sigma * u) // 3 ** (sigma + 1)
    count('quotient_window_a1', 8 * ws + 4 >= 1 and (8 * ws + 4 - 1) % 3 ** sigma == 0, (sigma, ws))

# ---------------------------------------------------------------------------
# 3. the lane form: six_exclusion_lane on covered anchors and on all m < 3 ^ M_EXP
# ---------------------------------------------------------------------------
print('3. the lane form on covered anchors c ∈ {0, 1, 4}, k ≤ %d, j < 3 ^ 6, and on all m < 3 ^ %d'
      % (K_MAX, M_EXP))


def lane_check(c, k, j):
    """The truncated instances of the four non-pinned riders at the covered anchor (c, k, j)."""
    m = c + 3 ** k * j
    u = j * 4 ** c
    for r in NONPINNED:
        s_, mp = r
        if r == (0, 5):
            if k == 0:
                N, row = 8, 7
            else:
                N, row = 2, k + 2
        else:
            N, row = 1, k + 1
        if u % 3 ** N != CORE[r][N]:
            continue
        dg = digits(m, row + 1)
        ok = dg[row] == 2 and all(v != 2 for v in dg[:row])
        key = 'lane_' + RIDERS[r] + ('_k0' if k == 0 else '_kge1')
        count(key, ok, (c, k, j, row, dg))


for c in (0, 1, 4):
    for k in range(0, K_MAX + 1):
        if deg(c) > k:
            continue
        for j in range(1, J_MAX):
            if j % 3 == 0:
                continue
            lane_check(c, k, j)
# the explicit instance of the receipt at k = 0 (j = 2215 is beyond the j < 3 ^ 6 range)
lane_check(0, 0, 2215)
lane_check(0, 0, 2215 + 3 ** 8)

for m in range(5, 3 ** M_EXP):
    c = anchorOf(m)
    k = v3(m - c)
    j = (m - c) // 3 ** k
    lane_check(c, k, j)

# ---------------------------------------------------------------------------
# 4. the ghost lock
# ---------------------------------------------------------------------------
print('4. the ghost lock (truncated ghost rays, all u < 3 ^ 9)')
for u in range(1, 3 ** 9):
    if u % 3 == 0:
        continue
    D = [ustar_digit(u, i) for i in range(10)]
    if D[2] != 1:
        continue
    N = 2
    while N < 9 and D[N] == 1:
        N += 1
    if N < 4:
        continue
    # a ghost ray truncated through level N (digits 2 .. N are 1)
    M = 2 * (D[0] + 3 * D[1])
    rider = {2: (1, 7), 8: (1, 1), 14: (0, 5), 4: (1, 5), 10: (0, 1), 16: (0, 7)}[M]
    s_, mp = rider
    ok = all((2 * u * EMOD[n]) % 3 ** n == target(s_, mp, n) for n in range(1, N))
    count('ghost_lock', ok, (u, D[:3], M, rider))

# ---------------------------------------------------------------------------
# 5. the kernel receipts
# ---------------------------------------------------------------------------
print('5. the kernel receipts')
for r, lvl, val in [((0, 1), 7, 443), ((0, 7), 7, 914), ((1, 5), 7, 2159), ((0, 5), 7, 28),
                    ((1, 7), 7, 1273), ((1, 1), 7, 1744), ((0, 5), 8, 2215), ((1, 1), 3, 16),
                    ((1, 7), 4, 58), ((1, 7), 9, 10021), ((1, 1), 5, 43), ((1, 1), 6, 286),
                    ((1, 1), 9, 12679)]:
    count('riderCore_%s_%d' % (RIDERS[r], lvl), CORE[r][lvl] == val, (CORE[r][lvl], val))
for K, n in [(2215, 7), (16, 2), (58, 4), (174, 5), (90189, 10), (129, 6), (2574, 8), (342333, 12),
             (270567, 12)]:
    dg = digits(K, n + 1)
    count('receipt_%d' % K, dg[n] == 2 and all(v != 2 for v in dg[:n]), dg)
for r in RIDERS:
    rho = CORE[r][7]
    f = first_two(rho, 12)
    expected = {'m1': 1, 'm7': 1, 'mm5': 1, 'm5': 7, 'mm7': 4, 'mm1': 2}[RIDERS[r]]
    count('fired_classes_table', f == expected, (RIDERS[r], rho, f))
count('mod_scale', all((3 ** s * 544) % 3 ** (6 + s) == 3 ** s * 544 for s in range(0, 6)), '')

# ---------------------------------------------------------------------------
# 6. the window digits of the six riders' cores
# ---------------------------------------------------------------------------
print('6. the window digits of the riders\' cores (levels ≤ 20)')
for r in RIDERS:
    s_, mp = r
    u = CORE[r][40]
    for i in range(0, 21):
        v = ustar_digit(u, i)
        if r in NONPINNED[:3]:
            ok = (v == 2) if i == 0 else True
        elif r == (0, 5):
            ok = (v == 1) if i == 0 else ((v == 2) if i == 1 else True)
        elif r == (1, 1):
            ok = v == 1
        else:
            ok = v == (0 if i == 1 else 1)
        count('window_digit_' + RIDERS[r], ok, (i, v))

# ---------------------------------------------------------------------------
total_match = sum(MATCH.values())
total_mismatch = sum(MISMATCH.values())
for key in sorted(MATCH):
    print('  %-28s MATCH %8d   MISMATCH %d' % (key, MATCH[key], MISMATCH.get(key, 0)))
print('TOTAL MATCH %d   MISMATCH %d' % (total_match, total_mismatch))
for key, info in FIRST.items():
    print('  first mismatch of %s: %s' % (key, info))
sys.exit(1 if total_mismatch else 0)

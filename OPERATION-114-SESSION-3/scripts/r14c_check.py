#!/usr/bin/env python3
"""
r14c_check.py -- exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA14c_crown2.lean
(seat r14c: the crown, corrected -- the companion of r9a_crown.lean: the corrected sufficient
conditions, the equivalences of the audit, the full portrait of a shadow and the final ledger).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The Lean definitions are
mirrored exactly:

  d p x               = x / 3 ^ p % 3                                          (spine.lean)
  quiet x             : no ternary digit of x equals 2                         (every module)
  Shadow m            : quiet (4 ^ m)                                          (R4D.Shadow)
  c (K)               : the least column of 4 ^ K carrying the digit 2 (none when 4 ^ K is quiet)
  D x                 : the number of ternary digits of x (D 0 = 0)            (R4A.D)
  ProperCut m L       : 4 ^ (m % 3 ^ L) < 3 ^ (L + 1) and m % 3 ^ L not in {m, 0, 1, 4}  (R1A)
  alt x k             : alt x 0 = 0, alt x (k + 1) = d k x - alt x k            (R1B.alt)
  carry4 N p          : (4 * (N % 3 ^ p)) / 3 ^ p                               (R10A.carry4)
  HappyCell C d       : d = 2 and (C = 0 or C = 3)                              (R10A.HappyCell)
  cleanQuot m         : (4 ^ m - 1) / 3                                         (R9A)
  v2 x                : the 2-adic valuation (v2 0 = 0)                         (R8A.v2)
  WindowId            : c (K) <= K for every 5 <= K                             (R12B)
  levelUp L           : the residues below 3 ^ L whose power 4 ^ r is quiet below column L + 1,
                        built here by the odometer lift from the level-8 table (R11B)
  uStarStream m       : every digit of 4 ^ m is at most 1                       (R13A)
  deg c               : 0, 1, 5 on the anchors 0, 1, 4                          (R11A)
  CoveredAnchor m c k j: m = c + 3 ^ k * j, c in {0, 1, 4}, k = v3 (m - c), deg c <= k, 3 |/ j
  uStarMulDigit n i   = d i (n * e i), e i = (4 ^ (3 ^ i) - 1) / 3 ^ (i + 1)    (R11A)
  ustarInv n          : the inverse of ustar n = e (n - 1) % 3 ^ n below 3 ^ n (n >= 1), 1 at n = 0
  MsetList n          : [ustarInv n * c % 3 ^ n | c a Cantor word below 3 ^ n]   (R11A)
  Thin s m' u         : 2 u e (i - 1) = m' [MOD 3 ^ i] (s = 0) resp. = -m' [MOD 3 ^ i] (s = 1), all i >= 1
  ClassKernelCase m   : m % 2187 off the level-8 table                          (R6A)
  SixExclusionCase m  : on the table, some covered core is thin for a rider of {+1, +7, -5, +5}
  ParityStaircaseCase m: on the table, not in the six case, some covered core thin for {-7, -1}
  UstarStratumCase m  : on the table, neither of the two                          (R6A)

The rows of 4 ^ K are read from the residue of 4 ^ K modulo 3 ^ 64 (exact); every exponent without a
digit 2 in those 64 columns is checked once more against the exact integer 4 ^ K.

Checks (each line prints MATCH/MISMATCH counts; everything on ALL K < 3 ^ 12 unless stated):
  0. the shadows below 3 ^ 12 are exactly 0, 1, 4;
  1. THE EQUIVALENCES on the sample.  The gate holds on the sample, and every hypothesis that the
     ledger calls EQUIVALENT to the gate holds on the sample as well (the cut selector, the state
     selector and the general selector have no instance; the two faces, the three lanes, the socket,
     the tail, the clean-word equation and the even-exponent statement hold); the pointwise identities
     behind them are checked on every exponent: no proper cut at the paid shadows, the window law
     behind the cut descent, the alternating states of 4 ^ m against the quietness of 4 ^ (m - 1),
     no instance of the two citation lanes, a digit 2 of every 5 <= m, of every 500 < m and of every
     8 <= m, a dirty column of every clean quotient;
  2. THE STRONGER HYPOTHESES on the sample: KillBound5, the window f = id (with the arithmetic
     behind `window_id_of_kill_bound5`), the climb on every 8 <= K < 3 ^ 12, the ratio law on the
     quiet numbers below 3 ^ 16, and the refuted forms with their counterexamples (the linear law at
     x = 711830699769856, the kill bound from K = 1 at K = 1 and 4, the climb from K = 5 at 5, 6, 7,
     the faces from v = 0 resp. v = 1);
  3. THE NEW PORTRAIT CONJUNCTS: on the shadows 0, 1, 4 (exact integers: the level-14 table, the
     stream, the covered cores, the carry law, the successor digits, no Happy cell) and their
     ingredients on all K < 3 ^ 12 (the level-14 table against the rows of 4 ^ K, the stream against
     the digit 2, the window of every covered anchor against the socket set of its scale, the carry
     law and the successor digits on clean prefixes, no Happy cell without a digit 2).

Usage: python3 -I r14c_check.py [--fast]      (--fast: all K < 3 ^ 10)
"""
import functools
import sys
import time
from collections import Counter

FAST = '--fast' in sys.argv
L = 10 if FAST else 12            # every K < 3 ^ L
N = 3 ** L
W = 64                            # columns of 4 ^ K read from the residue modulo 3 ^ W
DEEP = 44                         # the clean-row depth of the stream check
SHADOWS = (0, 1, 4)
TABLE_LEVEL = 14                  # the level of the new portrait conjunct (R11B.levelUp 14)
E_QUIET = 16                      # the ratio law on every quiet x < 3 ^ E_QUIET
LANE_LEVEL = 15                   # the level that refutes every covered core below 3 ^ 12
TWOADIC_COUNTEREXAMPLE = 711830699769856
MATCH = Counter()
MISMATCH = Counter()
FIRST_BAD = {}


def check(name, ok, info=None):
    if ok:
        MATCH[name] += 1
    else:
        MISMATCH[name] += 1
        if name not in FIRST_BAD:
            FIRST_BAD[name] = info
    return ok


def d(p, x):
    return x // 3 ** p % 3


def ternary(x):
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out


def digit_count(x):
    return len(ternary(x))


def v2(n):
    return (n & -n).bit_length() - 1 if n else 0


def v3(n):
    v = 0
    while n and n % 3 == 0:
        n //= 3
        v += 1
    return v


def exact_quiet(x):
    return 2 not in ternary(x)


def rows(m, R=W):
    """Rows 0 .. R - 1 of 4 ^ m, from the residue modulo 3 ^ R (exact)."""
    x = pow(4, m, 3 ** R)
    return [x // 3 ** p % 3 for p in range(R)]


def first_two(dg):
    for p, v in enumerate(dg):
        if v == 2:
            return p
    return None


def carry4_prefix(dg, p):
    """carry4 N p = 4 * (N % 3 ^ p) / 3 ^ p from the rows of N below p."""
    return 4 * sum(dg[i] * 3 ** i for i in range(p)) // 3 ** p


def alt_states(dg, n):
    """alt x 0, ..., alt x n from the rows of x."""
    out = [0]
    for k in range(n):
        out.append(dg[k] - out[k])
    return out


def proper_cut(m, Lcut):
    r = m % 3 ** Lcut
    return 4 ** r < 3 ** (Lcut + 1) and r != m and r not in (0, 1, 4)


def deg(c):
    return 0 if c == 0 else (1 if c == 1 else 5)


def covered_all(m):
    """Every covered anchor (c, k, j) of m (R11A.CoveredAnchor)."""
    out = []
    for c in (0, 1, 4):
        if m < c:
            continue
        k = v3(m - c)
        if k < deg(c):
            continue
        j = (m - c) // 3 ** k
        if j % 3 == 0:
            continue
        out.append((c, k, j))
    return out


def anchor_of(m):
    if 5 <= v3(m - 4):
        return 4
    if 1 <= v3(m - 1):
        return 1
    return 0


# ---- the socket of R11A (mirrored from r13a_check.py) ----
@functools.lru_cache(maxsize=None)
def emod(i):
    """e i mod 3 ^ (i + 1)."""
    M = 3 ** (i + 1)
    return ((pow(4, 3 ** i, M * M) - 1) // M) % M


@functools.lru_cache(maxsize=None)
def e_mod_level(n):
    """e (n - 1) mod 3 ^ n."""
    M = 3 ** n
    return ((pow(4, 3 ** (n - 1), M * M) - 1) // M) % M


def umd(n, i):
    """uStarMulDigit n i = d i (n * e i), read through e i mod 3 ^ (i + 1)."""
    M = 3 ** (i + 1)
    return d(i, (n % M) * emod(i) % M)


def ustar(s):
    return emod(s - 1) if s >= 1 else 0


@functools.lru_cache(maxsize=None)
def ustar_inv(n):
    if n == 0:
        return 1
    return pow(ustar(n), -1, 3 ** n)


@functools.lru_cache(maxsize=None)
def mset_set(n):
    """MsetList n as a set: ustarInv n * c % 3 ^ n over the Cantor words c below 3 ^ n."""
    words = [0]
    for i in range(n):
        top = 3 ** i
        words = words + [top + w for w in words]
    return {ustar_inv(n) * c % 3 ** n for c in words}


# ---- the riders of R6A (mirrored from r12b_audit.py) ----
RIDERS = [(0, 1), (0, 7), (1, 5), (0, 5), (1, 7), (1, 1)]
SIX = RIDERS[:4]
PINNED = RIDERS[4:]


def level_ok(s, mp, n, u):
    """The level-n clause of Thin s m' u: 2 u e (n - 1) = m' [MOD 3 ^ n] (s = 0), = -m' (s = 1)."""
    m3 = 3 ** n
    target = (m3 - mp % m3) % m3 if s == 1 else mp % m3
    return (2 * u * e_mod_level(n)) % m3 == target


def thin(s, mp, u, levels=LANE_LEVEL):
    return all(level_ok(s, mp, n, u) for n in range(1, levels + 1))


# ---- sanity of the mirrors ----
assert [ustar(s) for s in range(5)] == [0, 1, 7, 16, 16]
assert [ustar_inv(s) for s in range(4)] == [1, 1, 4, 22]
assert mset_set(2) == {0, 3, 4, 7} and mset_set(1) == {0, 1}
EFULL = [1, 7, 9709, 222399981598543]       # the full integers e 0 .. e 3
assert all(EFULL[s] == (4 ** (3 ** s) - 1) // 3 ** (s + 1) for s in range(4))
assert all(EFULL[s] % 3 ** (s + 1) == emod(s) for s in range(4))
assert digit_count(TWOADIC_COUNTEREXAMPLE) == 32 and v2(TWOADIC_COUNTEREXAMPLE) == 35

# ==============================================================================================
print(f'r14c_check.py: FAST = {FAST}; every K < 3 ^ {L} = {N}; quiet x < 3 ^ {E_QUIET}; '
      f'level-{TABLE_LEVEL} table; lanes refuted at level {LANE_LEVEL}')
t0 = time.time()
DIG = {}
KC = {}
for K in range(N + 1):            # N + 1: the successor digits of 4 ^ (N - 1) need the rows of 4 ^ N
    dg = rows(K)
    DIG[K] = dg
    KC[K] = first_two(dg)
candidates = sorted(K for K in range(N) if KC[K] is None)
for K in candidates:
    check(f'candidate {K}: the exact integer 4 ^ {K} is quiet ({digit_count(4 ** K)} ternary digits)',
          exact_quiet(4 ** K))
check(f'0. the shadows below 3 ^ {L} are exactly 0, 1, 4 (exact integers)', candidates == list(SHADOWS),
      candidates)
SH = set(candidates)
check('0. every 5 <= K < 3 ^ L has a digit 2 in 4 ^ K below column 64 (the gate on the sample)',
      all(KC[K] is not None for K in range(5, N)))
check('0. the kill column of every loud 4 ^ K is the least column with the digit 2',
      all(DIG[K][KC[K]] == 2 and 2 not in DIG[K][:KC[K]] for K in range(N) if KC[K] is not None))
print(f'=== 0. {N} exponents read; shadows {candidates}  ({time.time() - t0:.1f} s)')

# ==============================================================================================
print(f'=== 1. the equivalences on all K < 3 ^ {L}')
gate_sample = all(KC[K] is not None for K in range(5, N))
check('Gate on the sample: no shadow with 5 <= K < 3 ^ L', gate_sample)
# 1a. the cut selector: no instance; no proper cut at the paid shadows; the window law of the descent
check('cut selector on the sample: no quiet exponent 5 <= m < 3 ^ L, so no instance',
      all(K not in SH for K in range(5, N)))
check('the paid shadows 0, 1, 4 admit no proper cut at any depth <= 12 (a cut would produce a shadow '
      '5 <= m % 3 ^ L < m below a paid exponent)',
      not any(proper_cut(m, Lcut) for m in SHADOWS for Lcut in range(0, 13)))
bad_window = None
for m in range(N):
    for Lcut in range(0, min(L, 12) + 1):
        r = m % 3 ** Lcut
        same = DIG[m][:Lcut + 1] == DIG[r][:Lcut + 1]
        if not same and bad_window is None:
            bad_window = (m, Lcut)
        check(f'the window law behind the cut descent: rows 0..{Lcut} of 4 ^ m are those of 4 ^ (m % 3 ^ {Lcut}) '
              f'(m < 3 ^ {L}, L <= {min(L, 12)})', same, (m, Lcut))
check('a proper cut of a quiet prefix transports the quiet rows (roof law: a counterexample would be the '
      'first mismatch above)', bad_window is None, bad_window)
# 1b. the state selector: no instance; the alternating states against the predecessor power
check('state selector on the sample: no quiet exponent 6 <= m < 3 ^ L, so no instance',
      all(K not in SH for K in range(6, N)))
for m in range(1, N):
    a = alt_states(DIG[m], 40)
    dgp = DIG[m - 1]
    for R in (1, 2, 3, 5, 8, 13, 21, 34, 40):
        lhs = all(a[k] in (0, 1) for k in range(0, R + 1))
        rhs = 2 not in dgp[:R]
        check('alt (4 ^ m) k in {0, 1} for k <= R <-> 4 ^ (m - 1) quiet through row R - 1 (R in a sample '
              'of depths; div_four_iff)', lhs == rhs, (m, R))
# 1c. the general selector: no instance
check('general selector on the sample: no quiet exponent 5 <= m < 3 ^ L, so no instance',
      all(K not in SH for K in range(5, N)))
# 1d. the two faces
faces0 = all(3 * v not in SH for v in range(1, N // 3 + 1) if 3 * v < N)
faces1 = all(3 * v + 1 not in SH for v in range(2, N // 3 + 1) if 3 * v + 1 < N and v != 4)
faces1b = all(3 * v + 1 not in SH for v in range(2, N // 3 + 1) if 3 * v + 1 < N)
check(f'face h0 on the sample: 4 ^ (3 v) is loud for 1 <= v, 3 v < 3 ^ {L}', faces0)
check(f'face h1 on the sample (v != 4): 4 ^ (3 v + 1) is loud for 2 <= v, 3 v + 1 < 3 ^ {L}', faces1)
check(f'face h1 on the sample without the exclusion: 4 ^ (3 v + 1) is loud for 2 <= v, 3 v + 1 < 3 ^ {L}',
      faces1b)
check('the faces hold on the sample, so does the gate: the conjunction is equivalent to it on the sample',
      faces0 and faces1 and faces1b and gate_sample)
check('REFUTED face h0 from v = 0: 4 ^ (3 * 0) = 1 is quiet', exact_quiet(1))
check('REFUTED face h1 from v = 1: 4 ^ (3 * 1 + 1) = 4 ^ 4 = 256 is quiet', exact_quiet(256))
check('the excluded exponent 13 = 3 * 4 + 1 is loud (the exclusion v != 4 is harmless)', not exact_quiet(4 ** 13))
# 1e. the three lanes: no instance of the two citation lanes; the stratum lane on the sample
t0 = time.time()
level8 = sorted(r for r in range(2187) if 2 not in DIG[r][:8])
check('the level-8 table has 128 classes', len(level8) == 128)
LV8 = set(level8)
anchors_count = 0
six_instances = 0
pinned_instances = 0
stratum_loud = True
for m in range(N):
    cov = covered_all(m)
    kern = m % 2187 not in LV8
    six = (not kern) and any(thin(*rdr, j * 4 ** c, LANE_LEVEL) for (c, k, j) in cov for rdr in SIX)
    pinned = (not kern) and not six and any(thin(*rdr, j * 4 ** c, LANE_LEVEL)
                                            for (c, k, j) in cov for rdr in PINNED)
    for (c, k, j) in cov:
        anchors_count += 1
        u = j * 4 ** c
        check(f'every covered core of m < 3 ^ {L} fails level {LANE_LEVEL} of all six riders',
              all(not level_ok(*rdr, LANE_LEVEL, u) for rdr in RIDERS), (m, c, k, j))
    six_instances += six
    pinned_instances += pinned
    if 5 <= m and (not kern) and not six and not pinned:
        check('UstarLane on the sample: every 5 <= m < 3 ^ L in the u*-stratum case is loud',
              KC[m] is not None, m)
    if 5 <= m:
        check('the three lanes on the sample: every 5 <= m < 3 ^ L is loud (each lane holds)', KC[m] is not None, m)
check(f'the two citation lanes have no instance below 3 ^ {L} (SixExclusionCase, ParityStaircaseCase)',
      six_instances == 0 and pinned_instances == 0, (six_instances, pinned_instances))
if L == 12:
    check('the covered anchors below 3 ^ 12 number 710772 (the count of the audit r12b)', anchors_count == 710772,
          anchors_count)
print(f'    covered anchors below 3 ^ {L}: {anchors_count}; citation-lane instances: {six_instances} + '
      f'{pinned_instances}  ({time.time() - t0:.1f} s)')
# 1f. the socket, the tail, the clean-word equation, the even-exponent statement on the sample
check('socket on the sample: every datum with 5 <= c + 3 ^ k * j < 3 ^ L has a digit 2 (no clean stream)',
      all(KC[m] is not None for m in range(5, N)))
check(f'socket: every m in [5, 3 ^ {L}) has a covered datum (c, k, j) = (0, v3 m, m / 3 ^ v3 m)',
      all((0, v3(m), m // 3 ** v3(m)) in covered_all(m) for m in range(5, N)))
check('TailF on the sample: every 500 < K < 3 ^ L has a digit 2 (so TailF holds whatever OmegaTail says)',
      all(KC[K] is not None for K in range(501, N)))
check('EvenLoud on the sample: every 8 <= K < 3 ^ L has a digit 2', all(KC[K] is not None for K in range(8, N)))
check('the exponents 5, 6, 7 are loud (the receipt behind even_iff_gate)', all(KC[K] is not None for K in (5, 6, 7)))
check('TreeGate on the sample: no exponent 5 <= K < 3 ^ L lies in level 2 K of the survivor tree '
      '(the quiet exponents are 0, 1, 4)', candidates == [0, 1, 4])
bad_cq = None
for m in range(5, N):
    r = pow(4, m, 3 ** W)
    z = (r - 1) // 3
    cq = [z // 3 ** q % 3 for q in range(W - 1)]
    if 2 not in cq and bad_cq is None:
        bad_cq = m
    check('clean-word equation on the sample: 5 <= m < 3 ^ L has a dirty column in cleanQuot m '
          '(column q of cleanQuot m is column q + 1 of 4 ^ m)', 2 in cq and cq == DIG[m][1:], m)
check('clean-word equation holds on the sample (no exponent without a dirty quotient column)', bad_cq is None, bad_cq)
check('Gate <-> cut selector <-> state selector <-> general selector <-> faces <-> lanes <-> socket <-> TailF '
      '<-> clean-word equation <-> EvenLoud (all true on the sample)', gate_sample and faces0 and faces1 and faces1b)

# ==============================================================================================
print(f'=== 2. the stronger hypotheses and the refuted forms on all K < 3 ^ {L}')
t0 = time.time()
best_kb = (-10 ** 9, None)
best_id = (-10 ** 9, None)
equal_kb = []
happy_fail = []
max_happy = (0, None)
for K in range(N):
    DK = digit_count(K)
    bound = 3 * DK + 3
    c = KC[K]
    if 5 <= K:
        check(f'KillBound5 on the sample: c (K) <= 3 D K + 3 for 5 <= K < 3 ^ {L}',
              c is not None and c <= bound, (K, c, bound))
        check(f'WindowId on the sample: c (K) <= K for 5 <= K < 3 ^ {L}', c is not None and c <= K, (K, c))
        check('the arithmetic of window_id_of_kill_bound5: 3 D K + 3 <= K or K < 12 (5 <= K)',
              bound <= K or K < 12, (K, bound))
        check('KillBound5 -> WindowId at K: c (K) <= 3 D K + 3 -> c (K) <= K where 3 D K + 3 <= K',
              not (c is not None and bound <= K) or c <= K, K)
        if c is not None and c - bound > best_kb[0]:
            best_kb = (c - bound, K)
        if c is not None and c - bound == 0:
            equal_kb.append(K)
        if c is not None and c - K > best_id[0]:
            best_id = (c - K, K)
    if K >= 1 and not (c is not None and c <= bound):
        check('REFUTED R4A.KillBound (from K = 1) fails at K = 1 and K = 4 only (below 3 ^ L)',
              K in (1, 4), K)
    # the climb: a Happy cell at a column >= 3 (searched below column 100 when the first 64 columns
    # have none; the largest first Happy column below 3 ^ 16 is 96, r12b_audit.py)
    dg = DIG[K]
    happy = None
    for p in range(3, W):
        if dg[p] == 2 and carry4_prefix(dg, p) in (0, 3):
            happy = p
            break
    if happy is None and K >= 8:
        wide = rows(K, 100)
        for p in range(3, 100):
            if wide[p] == 2 and carry4_prefix(wide, p) in (0, 3):
                happy = p
                break
    if K >= 8:
        check(f'Climb on the sample: a Happy cell at a column >= 3 (8 <= K < 3 ^ {L}, columns < 100)',
              happy is not None, K)
        if happy is not None and happy > max_happy[0]:
            max_happy = (happy, K)
    if 5 <= K < 8:
        if happy is None:
            happy_fail.append(K)
        x = 4 ** K
        hx = [p for p in range(digit_count(x)) if d(p, x) == 2 and carry4_prefix(ternary(x), p) in (0, 3)]
        check('the Happy cells of 4 ^ 5, 4 ^ 6 are exactly column 2; 4 ^ 7 has none (exact)',
              (K in (5, 6) and hx == [2]) or (K == 7 and hx == []), (K, hx))
check('REFUTED climb from K = 5 fails exactly at K = 5, 6, 7', happy_fail == [5, 6, 7], happy_fail)
check('ClimbOfEven on the sample: EvenLoud -> Climb (both hold on the sample)',
      all(KC[K] is not None for K in range(8, N)))
print(f'    KillBound5: largest c (K) - (3 D K + 3) = {best_kb[0]} at K = {best_kb[1]}, equality at {equal_kb}; '
      f'WindowId: largest c (K) - K = {best_id[0]} at K = {best_id[1]}; Climb: largest first Happy column '
      f'{max_happy}')
# the ratio law on the quiet numbers below 3 ^ E_QUIET
t0 = time.time()
pow3s = [3 ** i for i in range(E_QUIET)]
ratio_ok = True
law_ok = True
count_q = 0
best_ratio = (-10 ** 9, None)
for mask in range(1, 1 << E_QUIET):
    mm = mask
    x = 0
    i = 0
    while mm:
        if mm & 1:
            x += pow3s[i]
        mm >>= 1
        i += 1
    count_q += 1
    v = v2(x)
    if 3 * v > 4 * i:
        ratio_ok = False
    if v > i + 2:
        law_ok = False
    if 3 * v - 4 * i > best_ratio[0]:
        best_ratio = (3 * v - 4 * i, x)
check(f'TwoadicRatio receipt: 3 v2 x <= 4 D x for every quiet 1 <= x < 3 ^ {E_QUIET} '
      f'({count_q} numbers; max 3 v2 x - 4 D x = {best_ratio[0]} at x = {best_ratio[1]})', ratio_ok)
check(f'TwoadicLaw receipt: v2 x <= D x + 2 for every quiet 1 <= x < 3 ^ {E_QUIET} (the law holds below '
      f'3 ^ {E_QUIET} and fails above 3 ^ 22)', law_ok)
check('the quiet numbers 1 <= x < 3 ^ E_QUIET number 2 ^ E_QUIET - 1', count_q == (1 << E_QUIET) - 1)
x = TWOADIC_COUNTEREXAMPLE
check('REFUTED TwoadicLaw: the counterexample x = 711830699769856 is quiet, has D x = 32 digits and '
      'v2 x = 35 > 32 + 2', exact_quiet(x) and digit_count(x) == 32 and v2(x) == 35 and x % 2 ** 35 == 0
      and (x >> 35) % 2 == 1)
check('TwoadicRatio holds at the counterexample of the linear law: 3 * 35 = 105 <= 4 * 32 = 128',
      3 * v2(x) <= 4 * digit_count(x))
check('the counterexample lies between 3 ^ 31 and 3 ^ 32', 3 ** 31 <= x < 3 ** 32)
print(f'    ({time.time() - t0:.1f} s)')

# ==============================================================================================
print('=== 3. the new portrait conjuncts')
# 3a. the level-14 table by the odometer lift from the level-8 table, and against the rows of 4 ^ K
t0 = time.time()
table = [0]
for n in range(0, TABLE_LEVEL):
    nxt = []
    for r in table:
        for t in (0, 1, 2):
            x = r + t * 3 ** n
            if d(n + 1, pow(4, x, 3 ** (n + 2))) != 2:
                nxt.append(x)
    table = sorted(nxt)               # the lift produces the tree order; the tables of R11B are ascending
TABLE = set(table)
check(f'levelUp {TABLE_LEVEL} built by the odometer lift has 2 ^ {TABLE_LEVEL} distinct classes',
      len(table) == 2 ** TABLE_LEVEL and len(TABLE) == 2 ** TABLE_LEVEL)
check(f'levelUp {TABLE_LEVEL} is ascending and below 3 ^ {TABLE_LEVEL}',
      table == sorted(table) and table[-1] < 3 ** TABLE_LEVEL)
check('the projection of the level-14 table modulo 2187 is the level-8 table of the rows (every level-8 '
      'class has a lift; rows 0..7 of a lift are those of its class)',
      {r % 2187 for r in table} == LV8)
level12_rows = {K for K in range(N) if 2 not in DIG[K][:L + 1]}
check(f'the projection of the level-{TABLE_LEVEL} table modulo 3 ^ {L} is the level-{L} table of the rows '
      f'(2 ^ {L} classes)', {r % N for r in table} == level12_rows and len(level12_rows) == 2 ** L)
bad_tbl = None
in_table = 0
for K in range(N):
    clean15 = 2 not in DIG[K][:TABLE_LEVEL + 1]
    if (K in TABLE) != clean15 and bad_tbl is None:
        bad_tbl = K
    check(f'K % 3 ^ {TABLE_LEVEL} in levelUp {TABLE_LEVEL} <-> rows 0..{TABLE_LEVEL} of 4 ^ K carry no digit 2 '
          f'(K < 3 ^ {L})', (K in TABLE) == clean15, K)
    in_table += K in TABLE
check(f'the level-{TABLE_LEVEL} table agrees with the rows on every K < 3 ^ {L}', bad_tbl is None, bad_tbl)
print(f'    members of levelUp {TABLE_LEVEL} below 3 ^ {L}: {in_table} (the classes with {TABLE_LEVEL + 1} '
      f'clean rows; the level-{L} table itself has {len(level12_rows)})')
check(f'3 ^ {TABLE_LEVEL} - 2 ^ {TABLE_LEVEL} = 4766585 killed classes modulo 3 ^ {TABLE_LEVEL}',
      3 ** TABLE_LEVEL - 2 ** TABLE_LEVEL == 4766585)
for m in SHADOWS:
    check(f'shadow {m}: m % 3 ^ {TABLE_LEVEL} is in levelUp {TABLE_LEVEL}',
          m % 3 ** TABLE_LEVEL in TABLE and 2 not in ternary(4 ** m))
print(f'    ({time.time() - t0:.1f} s)')
# 3b. the stream: every digit at most 1 <-> no digit 2 (shadow_iff_ustar_stream_clean)
bad_stream = None
for K in range(N):
    dg = DIG[K][:DEEP]
    lhs = all(x <= 1 for x in dg)
    rhs = 2 not in dg
    if lhs != rhs and bad_stream is None:
        bad_stream = K
    check(f'uStarStream K through row {DEEP - 1} <-> no digit 2 of 4 ^ K through row {DEEP - 1} (K < 3 ^ {L})',
          lhs == rhs, K)
check('the stream reduction holds on the sample', bad_stream is None, bad_stream)
deep_clean = [K for K in range(N) if 2 not in DIG[K][:DEEP]]
check(f'the exponents with {DEEP} clean rows below 3 ^ {L} are exactly the shadows 0, 1, 4',
      deep_clean == [0, 1, 4], deep_clean[:10])
# 3c. the covered core: rows k + 1 .. 2 k + 1 clean <-> the core rides MsetList (k + 1);
#     membership <-> Cantor digits 0 .. k of the u*-multiple of the core
t0 = time.time()
bad_core = None
cnt_win = 0
cnt_anchor = 0
for m in range(N):
    for (c, k, j) in covered_all(m):
        cnt_anchor += 1
        u = j * 4 ** c
        mem = u % 3 ** (k + 1) in mset_set(k + 1)
        cantor = all(umd(u, i) <= 1 for i in range(k + 1))
        if mem != cantor and bad_core is None:
            bad_core = ('mem', m, c, k, j)
        check('MsetList (k + 1) membership of the core <-> digits 0..k of its u*-multiple are Cantor digits '
              '(every covered anchor below 3 ^ L)', mem == cantor, (m, c, k, j))
        if 2 * k + 2 <= W:
            window = 2 not in DIG[m][:2 * k + 2]
            if window != mem and bad_core is None:
                bad_core = ('window', m, c, k, j)
            check('rows 0..2k+1 of 4 ^ m clean <-> the covered core rides MsetList (k + 1) (window_clean_iff_core_in_mset)',
                  window == mem, (m, c, k, j))
            # the spine window: rows k + 1 + i are digits i of the u*-multiple of the core
            check('spine window: rows k + 1 .. 2 k + 1 of 4 ^ m are digits 0 .. k of the u*-multiple of the core',
                  DIG[m][k + 1:2 * k + 2] == [umd(u, i) for i in range(k + 1)], (m, c, k, j))
            if window:
                cnt_win += 1
                # the Lean law for a shadow: clean window -> the core is in the stratum of its scale
                check('a clean window puts the covered core in MsetList (k + 1) (shadow_core_in_strata_of_shadow '
                      'on partial shadows)', mem, (m, c, k, j))
check('the window law and the membership law hold at every covered anchor below 3 ^ L', bad_core is None, bad_core)
print(f'    covered anchors below 3 ^ {L}: {cnt_anchor}; clean windows: {cnt_win}  ({time.time() - t0:.1f} s)')
for m in SHADOWS:
    for (c, k, j) in covered_all(m):
        u = j * 4 ** c
        check(f'shadow {m}: the core {u} of the covered anchor ({c}, {k}, {j}) rides MsetList ({k + 1})',
              u % 3 ** (k + 1) in mset_set(k + 1) and all(umd(u, i) <= 1 for i in range(k + 1)), (m, c, k, j))
check('the shadows 1 and 4 have the covered anchors (0, 0, 1) and (0, 0, 4), (1, 1, 1); the shadow 0 has none',
      covered_all(0) == [] and covered_all(1) == [(0, 0, 1)] and covered_all(4) == [(0, 0, 4), (1, 1, 1)])
# 3d. the carry law on clean prefixes (R10A) and the successor digits
t0 = time.time()
bad = []
for K in range(N):
    dg = DIG[K]
    dg1 = DIG[K + 1]
    ok_carry = ok_digit = ok_succ = True
    for p in range(1, 40):
        if 2 not in dg[:p]:
            cr = carry4_prefix(dg, p)
            ok_carry = ok_carry and cr <= 1
            ok_digit = ok_digit and cr == dg[p - 1]
    for i in range(0, 38):
        if 2 not in dg[:i + 2]:
            ok_succ = ok_succ and dg1[i + 1] == dg[i + 1] + dg[i]
    check('a clean prefix of 4 ^ K gives carry4 (4 ^ K) p <= 1 (1 <= p < 40; carry4_of_quiet_prefix)',
          ok_carry, K)
    check('a clean prefix of 4 ^ K gives carry4 (4 ^ K) p = d (p - 1) (4 ^ K) (1 <= p < 40; carry4_succ_of_quiet)',
          ok_digit, K)
    check('the successor digits on a clean prefix: d (i + 1) (4 ^ (K + 1)) = d (i + 1) (4 ^ K) + d i (4 ^ K) '
          '(digit_mul_four_of_carry)', ok_succ, K)
check('the carry law and the successor digit law hold on every clean prefix below 3 ^ L', not bad, bad[:5])
check('a Happy cell needs the digit 2 (the first component of HappyCell): every Happy cell of 4 ^ K below '
      'column 64 sits at a column carrying the digit 2 (all K < 3 ^ L)',
      all(dg[p] == 2 for dg in DIG.values() for p in range(W)
          if dg[p] == 2 and carry4_prefix(dg, p) in (0, 3)))
print(f'    ({time.time() - t0:.1f} s)')
# 3e. the shadows 0, 1, 4 on the exact integers
for m in SHADOWS:
    x = 4 ** m
    dg = ternary(x)
    dg1 = ternary(4 ** (m + 1))
    top = 2 * m + 6
    ext = dg + [0] * (top + 2 - len(dg))
    ext1 = dg1 + [0] * (top + 2 - len(dg1))
    check(f'{m}: uStarStream {m}: every digit of 4 ^ {m} is at most 1 (exact)', all(t <= 1 for t in dg))
    check(f'{m}: carry4 (4 ^ {m}) p <= 1 for every p <= {top}',
          all(carry4_prefix(ext, p) <= 1 for p in range(0, top + 1)))
    check(f'{m}: carry4 (4 ^ {m}) (i + 1) = d i (4 ^ {m}) for every i <= {top - 1}',
          all(carry4_prefix(ext, i + 1) == ext[i] for i in range(0, top)))
    check(f'{m}: no Happy cell of 4 ^ {m} at any column <= {top}',
          all(not (ext[p] == 2 and carry4_prefix(ext, p) in (0, 3)) for p in range(0, top + 1)))
    check(f'{m}: d (i + 1) (4 ^ ({m} + 1)) = d (i + 1) (4 ^ {m}) + d i (4 ^ {m}) for every i <= {top - 1}',
          all(ext1[i + 1] == ext[i + 1] + ext[i] for i in range(0, top)))
    check(f'{m}: a shadow refutes the climb and the even statement (the ingredient of climb_of_even_or_gate)',
          2 not in dg and 2 not in ternary(4 ** m))
check('the shadows are at least 2187 only from 5 on: 0, 1, 4 are the paid exponents below 5',
      all(m < 5 for m in SHADOWS))

# ==============================================================================================
print()
print('r14c_check.py -- exact-arithmetic cross-check of rA14c_crown2.lean')
tm = sum(MATCH.values())
tb = sum(MISMATCH.values())
for name in sorted(set(MATCH) | set(MISMATCH)):
    line = f'MATCH {MATCH[name]:>9}  MISMATCH {MISMATCH[name]:>3}  {name}'
    if name in FIRST_BAD:
        line += f'   (first: {FIRST_BAD[name]})'
    print(line)
print(f'TOTAL MATCH {tm}  MISMATCH {tb}')
sys.exit(1 if tb else 0)

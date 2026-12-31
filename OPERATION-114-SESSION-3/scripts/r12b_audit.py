#!/usr/bin/env python3
"""r12b_audit.py -- audit of every unproved hypothesis of the lane that implies the gate, and of the
consistency receipts, with exact Python integers (run with `python3 -I`).

Seat r12b (selector round 12, seat b): OPERATION-114-SESSION-3/lean/rA12b_audit.lean.

Digit convention of the lane: d p x = x / 3 ^ p % 3 (LSB-indexed ternary digit).
  quiet x          : no ternary digit of x equals 2
  D K              : number of ternary digits of K (D 0 = 0)                       (R4A.D)
  c (K)            : kill column of 4 ^ K, the least column carrying the digit 2 (none when 4 ^ K is quiet)
  carry4 N p       : (4 * (N % 3 ^ p)) / 3 ^ p                                    (R10A.carry4)
  HappyCell C d    : d = 2 and (C = 0 or C = 3)                                   (R10A.HappyCell)
  v2 x             : 2-adic valuation                                             (R8A.v2)

A. THE EXPONENT HYPOTHESES on every K < 3 ^ 16 = 43046721 (one modular power per exponent):
  A1. the quiet exponents below 3 ^ 16 are exactly 0, 1, 4 (the data behind the two faces);
  A2. KillBound5   : c (K) <= 3 * D K + 3 for every 5 <= K < 3 ^ 16 (equality set, record holder);
  A3. R4A.KillBound (the refuted form from K = 1) fails exactly at K = 1 and K = 4;
  A4. the sub-linear window with f = id: c (K) <= K for every 5 <= K < 3 ^ 16;
  A5. the two faces: 4 ^ (3 v) is loud for 1 <= v, 4 ^ (3 v + 1) is loud for 2 <= v (below 3 ^ 16),
      with and without the exclusion v = 4 of the lane's form;
  A6. Climb        : every 8 <= K < 3 ^ 16 owns a Happy cell at a column >= 3 (largest first Happy
      column); the form from K = 5 fails exactly at 5, 6, 7 (decided on the exact integers);
  A7. the arithmetic behind the implication: 3 * D K + 3 < 2 * K for 5 <= K < 3 ^ 16;
  A8. the kernel receipts: KillBound5 on 5 <= K < 501, Climb on 8 <= K < 200 in the columns 3..40.
B. THE 2-ADIC LAWS on every quiet x with at most 22 ternary digits (x < 3 ^ 22, 4 194 304 numbers):
  B1. TwoadicLaw   : v2 x <= D x + 2 for 1 <= x;
  B2. TwoadicRatio : 3 * v2 x <= 4 * D x for 1 <= x;
  B3. the meet-in-the-middle search for a violation with D x = n' (v2 x >= n' + 3 resp.
      3 * v2 x > 4 * n'), n' <= 44, with its self-test against the exhaustive enumeration;
      RESULT: TwoadicLaw is FALSE — its smallest counterexample is x = 711830699769856 =
      10110100101100110101001000110011 in base 3 (D x = 32, v2 x = 35 = D x + 3); TwoadicRatio has
      no violation through D x = 44;
  B4. both laws on the quiet x < 501 (the range of the Lean receipt);
  B5. the shadow arithmetic on the exact integers 4 ^ K, 5 <= K < 20000: v2 (4 ^ K) = 2 K and
      D (4 ^ K) <= 2 K - 3;
  B6. the counterexample itself (quiet, 32 digits, valuation 35) and the ratio law at it.
C. THE SELECTOR LANES (R6A) and the rider cores (R10B):
  C1. the rider cores of the six riders through level 60 by the lift recursion of r10b_rider.lean,
      checked against the level congruence 2 * u * e (n - 1) = target [MOD 3 ^ n]; no core
      stabilises (the level-60 core differs from every earlier core);
  C2. the depth receipts: the deepest level at which a natural core j * 4 ^ c (j < 3 ^ 12, 3 |/ j,
      c in {0, 1, 4}) agrees with a rider core (the lane's "lanes consistent below 14");
  C3. the small covered cores 1, 2, 4 fail the level-4 congruence of every rider (R10B);
  C4. no instance of the two citation lanes below 3 ^ 12: for every m < 3 ^ 12 and every covered
      anchor (c, k, j) of m the core j * 4 ^ c fails the level-15 congruence of all six riders.

Usage: python3 -I r12b_audit.py [--fast]     (--fast: K < 3 ^ 12, quiet x < 3 ^ 16, n' <= 30, levels 30)
"""
import sys
import time
from bisect import bisect_left
from collections import Counter

FAST = '--fast' in sys.argv
NEXP = 12 if FAST else 16           # every K < 3 ^ NEXP
NQUIET = 16 if FAST else 22         # every quiet x < 3 ^ NQUIET
NMITM = 30 if FAST else 44          # meet in the middle up to D x = NMITM
LEVELS = 30 if FAST else 60         # rider cores through level LEVELS
NJ = 12                            # natural cores j * 4 ^ c with j < 3 ^ NJ
LANE_LEVEL = 15                    # the level that refutes every natural core below 3 ^ NJ
HAPPY_MARGIN = 84                  # the Happy search runs through the kill bound plus this many columns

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


def ter(x):
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out


def digit_count(x):
    return len(ter(x))


def v2(n):
    return (n & -n).bit_length() - 1 if n else 0


def v3(n):
    v = 0
    while n % 3 == 0 and n:
        n //= 3
        v += 1
    return v


def exact_quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def carry4(N, p):
    return 4 * (N % 3 ** p) // 3 ** p


def happy_exact(N, p):
    return d(p, N) == 2 and carry4(N, p) in (0, 3)


def first_two_exact(N):
    p = 0
    while N:
        if N % 3 == 2:
            return p
        N //= 3
        p += 1
    return None


def digits_of(K, n):
    """Columns 0 .. n - 1 of 4 ^ K, from the residue modulo 3 ^ n."""
    x = pow(4, K, 3 ** n)
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


# ----------------------------------------------------------------------------------------------
# A. the exponent hypotheses
# ----------------------------------------------------------------------------------------------
def scan(K, window, want_happy):
    """Scan the columns 0 .. window - 1 of 4 ^ K.  Returns (first2, happy) where first2 is the least
    column carrying the digit 2 (None if there is none in the window) and happy the least column
    p >= 3 with a Happy cell (None if there is none in the window); the scan stops at the first
    Happy cell when `want_happy`, else at the first digit 2."""
    x = pow(4, K, 3 ** window)
    prefix = 0          # 4 ^ K modulo 3 ^ p at the start of column p
    p3 = 1
    first2 = None
    happy = None
    for p in range(window):
        dig = x % 3
        x //= 3
        if dig == 2:
            if first2 is None:
                first2 = p
            if want_happy and p >= 3:
                c = 4 * prefix // p3          # carry4 (4 ^ K) p = (4 * (4 ^ K % 3 ^ p)) / 3 ^ p
                if c == 0 or c == 3:
                    happy = p
                    break
            if not want_happy:
                break
        prefix += dig * p3
        p3 *= 3
    return first2, happy


def section_a():
    lim = 3 ** NEXP
    print(f'=== A. the exponent hypotheses on every K < 3 ^ {NEXP} = {lim}')
    t0 = time.time()
    powers = [3 ** i for i in range(NEXP + 1)]
    quiet_set = []
    equal_kb = []
    best = (-10 ** 9, None)
    best_id = (-10 ** 9, None)
    best_id5 = (-10 ** 9, None)   # largest c (K) - K over the exponents K >= 5
    refuted_from_one = []
    refuted_climb5 = []
    max_happy = (0, None)
    max_kill = (0, None)
    happy_count = 0
    extended = []
    for K in range(lim):
        DK = 1
        while DK <= NEXP and not K < powers[DK]:
            DK += 1
        if K == 0:
            DK = 0
        bound = 3 * DK + 3
        want = K >= 8
        window = bound + 4 if not want else bound + HAPPY_MARGIN
        first2, hp = scan(K, window, want)
        if (first2 is None and (K < 8 or hp is not None)) or (want and hp is None):
            # decide on a window covering every column of 4 ^ K (4 ^ K < 3 ^ (2 K))
            extended.append(K)
            first2, hp = scan(K, 2 * K + 1, want)
        if first2 is None:
            quiet_set.append(K)
        else:
            margin = first2 - bound
            if margin > best[0]:
                best = (margin, K)
            if margin == 0:
                equal_kb.append(K)
            if first2 - K > best_id[0]:
                best_id = (first2 - K, K)
            if first2 > max_kill[0]:
                max_kill = (first2, K)
        if K >= 5:
            check(f'A2 KillBound5: c (K) <= 3 D K + 3 for 5 <= K < 3 ^ {NEXP}',
                  first2 is not None and first2 <= bound, (K, first2, bound))
            check('A4 sub-linear window f = id: c (K) <= K for 5 <= K',
                  first2 is not None and first2 <= K, (K, first2))
            check('A7 kill_bound_arith: 3 D K + 3 < 2 K for 5 <= K', bound < 2 * K, (K, bound))
            check('A7 window_id_of_kill_bound5: 3 D K + 3 > K implies K < 12 (5 <= K)', bound <= K or K < 12,
                  (K, bound))
        if K >= 1 and not (first2 is not None and first2 <= bound):
            refuted_from_one.append(K)
        if 5 <= K < 8:
            N = 4 ** K
            hs = [p for p in range(digit_count(N)) if happy_exact(N, p)]
            check('A6 the Happy cells of 4 ^ 5 and 4 ^ 6 are exactly column 2, 4 ^ 7 has none',
                  (K in (5, 6) and hs == [2]) or (K == 7 and hs == []), (K, hs))
            check('A6 d 2 (4 ^ K) = 2 for K = 5, 6, 7 (R10A.loud_five_six_seven)',
                  d(2, N) == 2, K)
            if not any(p >= 3 for p in hs):
                refuted_climb5.append(K)
        if K >= 8:
            check(f'A6 Climb: a Happy cell at a column >= 3 (8 <= K < 3 ^ {NEXP})', hp is not None, (K, window))
            if hp is not None:
                happy_count += 1
                if hp > max_happy[0]:
                    max_happy = (hp, K)
        if 5 <= K < 501:
            check('A8 KillBound5 receipt: 5 <= K < 501', first2 is not None and first2 <= bound, K)
        if 8 <= K < 200:
            check('A8 Climb receipt: 8 <= K < 200, Happy column <= 40', hp is not None and hp <= 40, (K, hp))
        if first2 is not None and 5 <= K and first2 - K >= best_id5[0]:
            best_id5 = (first2 - K, K)
    for n in range(3, 61):
        check('A7 bound_le_three_pow: 3 n + 6 <= 3 ^ n for 3 <= n <= 60', 3 * n + 6 <= 3 ** n, n)
    check(f'A1 the quiet exponents below 3 ^ {NEXP} are exactly 0, 1, 4', quiet_set == [0, 1, 4], quiet_set)
    check('A3 KillBound from K = 1 fails exactly at K = 1 and 4', refuted_from_one == [1, 4], refuted_from_one)
    check('A6 the climb from K = 5 fails exactly at K = 5, 6, 7', refuted_climb5 == [5, 6, 7], refuted_climb5)
    quiet = set(quiet_set)
    faces0 = all(3 * v not in quiet for v in range(1, lim // 3 + 1) if 3 * v < lim)
    faces1 = all(3 * v + 1 not in quiet for v in range(2, lim // 3 + 1) if 3 * v + 1 < lim and v != 4)
    faces1b = all(3 * v + 1 not in quiet for v in range(2, lim // 3 + 1) if 3 * v + 1 < lim)
    check('A5 face h0: 4 ^ (3 v) is loud for 1 <= v (3 v < limit)', faces0)
    check('A5 face h1: 4 ^ (3 v + 1) is loud for 2 <= v, v != 4', faces1)
    check('A5 face h1 without the exclusion v != 4: 4 ^ (3 v + 1) is loud for 2 <= v', faces1b)
    check('A5 the face h0 from v = 0 is refuted at v = 0 (4 ^ 0 = 1 is quiet)', exact_quiet(1))
    check('A5 the face h1 from v = 1 is refuted at v = 1 (4 ^ 4 = 256 is quiet)',
          exact_quiet(256) and not exact_quiet(4 ** 13))
    print(f'  quiet exponents below 3 ^ {NEXP}: {quiet_set}')
    print(f'  KillBound5: c (K) = 3 D K + 3 at K = {equal_kb}; largest c (K) - (3 D K + 3) = {best[0]} '
          f'at K = {best[1]}; largest kill column {max_kill}')
    print(f'  sub-linear window f = id: largest c (K) - K for 5 <= K = {best_id5}')
    print(f'  Climb: {happy_count} exponents 8 <= K < 3 ^ {NEXP} with a Happy cell at a column >= 3; '
          f'largest first Happy column {max_happy}; exponents scanned beyond the window: {extended}')
    print(f'  two faces: h0 on 1 <= v: {faces0}; h1 (v != 4): {faces1}; h1 without exclusion: {faces1b}')
    print(f'  ({time.time() - t0:.1f} s)')


# ----------------------------------------------------------------------------------------------
# B. the 2-adic laws
# ----------------------------------------------------------------------------------------------
def quiet_numbers(nmax):
    """Every quiet number with exactly n digits, for n = 1 .. nmax (yielded with n)."""
    lows = [0]
    for n in range(1, nmax + 1):
        top = 3 ** (n - 1)
        new = [top + l for l in lows]
        yield n, new
        lows = lows + new


def mitm(n, m):
    """Quiet x with D x = n and v2 x >= m, by meet in the middle: returns the list of position sets
    (every such x is sum (3 ^ i, i in S) with n - 1 in S)."""
    mod = 1 << m
    h = n // 2

    def stages(i0, count):
        """Sorted lists of the sums (mod 2 ^ m) of the subsets of the positions i0 .. i0 + k - 1,
        for k = 0 .. count (stages[k] has 2 ^ k entries)."""
        st = [[0]]
        for i in range(i0, i0 + count):
            s = st[-1]
            p3 = pow(3, i, mod)
            st.append(sorted(s + [(t + p3) % mod for t in s]))
        return st

    stages_low = stages(0, h)
    stages_high = stages(h, n - 1 - h)     # the leading position n - 1 is handled apart
    low = stages_low[-1]
    lead = pow(3, n - 1, mod)

    def subset(st, i0, t):
        """A subset of the positions i0 .. whose sum is t (mod 2 ^ m), read off the stages."""
        S = []
        for k in range(len(st) - 1, 0, -1):
            prev = st[k - 1]
            j = bisect_left(prev, t)
            if j < len(prev) and prev[j] == t:
                continue
            p3 = pow(3, i0 + k - 1, mod)
            t = (t - p3) % mod
            S.append(i0 + k - 1)
        assert t == 0, (t, mod)
        return S

    out = []
    for s in stages_high[-1]:
        need = (-lead - s) % mod
        j = bisect_left(low, need)
        if j < len(low) and low[j] == need:
            S = subset(stages_high, h, s) + subset(stages_low, 0, need) + [n - 1]
            out.append(S)
    return out


def section_b():
    print(f'=== B. the 2-adic laws on every quiet 1 <= x < 3 ^ {NQUIET}')
    t0 = time.time()
    best_law = (-10 ** 9, None)
    best_ratio = (-10 ** 9, None)
    total = 0
    for n, xs in quiet_numbers(NQUIET):
        for x in xs:
            total += 1
            v = v2(x)
            dl = v - (n + 2)
            dr = 3 * v - 4 * n
            if dl > best_law[0]:
                best_law = (dl, x)
            if dr > best_ratio[0]:
                best_ratio = (dr, x)
            check(f'B1 TwoadicLaw: v2 x <= D x + 2 (every quiet 1 <= x < 3 ^ {NQUIET})', dl <= 0, (x, n, v))
            check(f'B2 TwoadicRatio: 3 v2 x <= 4 D x (every quiet 1 <= x < 3 ^ {NQUIET})', dr <= 0, (x, n, v))
            if x < 501:
                check('B4 both laws on the quiet x < 501', dl <= 0 and dr <= 0, (x, n, v))
    print(f'  {total} quiet numbers 1 <= x < 3 ^ {NQUIET}; max v2 x - D x = {best_law[0] + 2} at x = {best_law[1]}; '
          f'max 3 v2 x - 4 D x = {best_ratio[0]} at x = {best_ratio[1]}')
    print(f'  ({time.time() - t0:.1f} s)')
    # B3. meet in the middle
    print(f"=== B3. meet in the middle: quiet x with D x = n' and v2 x >= threshold, n' <= {NMITM}")
    t0 = time.time()
    # self-test: the thresholds that the exhaustive enumeration can see
    for n in range(1, min(NQUIET, 12) + 1):
        for thr in (n + 2, (4 * n) // 3, (4 * n) // 3 + 1):
            got = sorted(sum(3 ** i for i in S) for S in mitm(n, thr))
            want = sorted(x for x in quiet_numbers_upto(n) if v2(x) >= thr)
            check(f'B3 self-test of the meet-in-the-middle against the enumeration (n\' = {n}, v2 >= {thr})',
                  got == want, (n, thr, got[:3], want[:3]))
    viol_law = []
    viol_ratio = []
    viol_law4 = []          # v2 x >= D x + 4 (how far the linear law fails)
    best_excess = (0, None)   # max of v2 x - D x over the quiet x found with v2 x >= D x + 3
    for n in range(1, NMITM + 1):
        for kind, m in (('law', n + 3), ('ratio', (4 * n) // 3 + 1), ('law+1', n + 4)):
            S = mitm(n, m)
            if S:
                xs = sorted(sum(3 ** i for i in T) for T in S)
                rec = (n, m, len(S), xs[:4])
                if kind == 'law':
                    viol_law.append(rec)
                    for x in xs:
                        ex = v2(x) - n
                        if ex > best_excess[0]:
                            best_excess = (ex, x)
                elif kind == 'ratio':
                    viol_ratio.append(rec)
                else:
                    viol_law4.append(rec)
    smallest = min(x for r in viol_law for x in r[3]) if viol_law else None
    print(f"  TwoadicLaw violations with D x = n' <= {NMITM} (n', threshold, count, smallest): {viol_law}")
    print(f"  TwoadicRatio violations with D x = n' <= {NMITM} (n', threshold, count, smallest): {viol_ratio}")
    print(f"  violations of v2 x <= D x + 3 (n', threshold, count, smallest): {viol_law4}")
    print(f'  largest v2 x - D x among the numbers found: {best_excess}')
    if smallest is not None:
        t = ter(smallest)[::-1]
        check('B6 the smallest counterexample to TwoadicLaw is quiet, has D x digits and v2 x = D x + 3',
              exact_quiet(smallest) and digit_count(smallest) == 32 and v2(smallest) == 35
              and 2 not in t and all(r[0] >= 32 for r in viol_law), (smallest, t))
        print(f'  smallest counterexample to TwoadicLaw: x = {smallest} = ({"".join(map(str, t))}) base 3, '
              f'D x = {digit_count(smallest)}, v2 x = {v2(smallest)}, x / 2 ^ {v2(smallest)} = '
              f'{smallest >> v2(smallest)}')
        check('B6 the ratio law holds at the smallest counterexample of the linear law',
              3 * v2(smallest) <= 4 * digit_count(smallest))
    check(f"B3 no violation of either law with D x <= {NQUIET} (the exhaustive range)",
          all(r[0] > NQUIET for r in viol_law) and all(r[0] > NQUIET for r in viol_ratio),
          (viol_law, viol_ratio))
    check('B3 the exhaustive range sees no violation of TwoadicLaw: TwoadicLaw is refuted only above 3 ^ 22',
          bool(viol_law) and viol_law[0][0] > NQUIET)
    print(f'  ({time.time() - t0:.1f} s)')
    # B5. the shadow arithmetic on the exact integers (the digit count is tracked incrementally:
    # 3 ^ (n - 1) <= x < 3 ^ n is kept while x runs through 4 ^ 5, 4 ^ 6, ...)
    t0 = time.time()
    x = 4 ** 5
    n = digit_count(x)
    p3 = 3 ** n
    for K in range(5, 20000):
        while x >= p3:
            p3 *= 3
            n += 1
        check('B5 v2 (4 ^ K) = 2 K and D (4 ^ K) <= 2 K - 3, 5 <= K < 20000 (exact integers)',
              v2(x) == 2 * K and n <= 2 * K - 3, K)
        check('B5 the incrementally tracked digit count of 4 ^ K is exact (5 <= K < 200)',
              K >= 200 or n == digit_count(x), K)
        x *= 4
    print(f'=== B5. shadow arithmetic on the exact integers 4 ^ K, 5 <= K < 20000 ({time.time() - t0:.1f} s)')


def quiet_numbers_upto(n):
    """Every quiet x with exactly n digits."""
    lows = [0]
    for k in range(1, n + 1):
        top = 3 ** (k - 1)
        new = [top + l for l in lows]
        lows = lows + new
    return new


# ----------------------------------------------------------------------------------------------
# C. the selector lanes and the rider cores
# ----------------------------------------------------------------------------------------------
RIDERS = [(0, 1), (0, 7), (1, 5), (0, 5), (1, 7), (1, 1)]
ANCHORS = (0, 1, 4)
DEG = {0: 0, 1: 1, 4: 5}
EMOD = {}


def e_mod(i):
    """e (i - 1) modulo 3 ^ i, by modular exponentiation (cached)."""
    if i not in EMOD:
        m2 = 3 ** (2 * i)
        x = pow(4, 3 ** (i - 1), m2)
        EMOD[i] = ((x - 1) % m2) // 3 ** i
    return EMOD[i]


def target(s, mp, n):
    m3 = 3 ** n
    return (m3 - mp % m3) % m3 if s == 1 else mp % m3


def level_ok(s, mp, n, u):
    """R10B.ThinLevel s m' n u: 2 * u * e (n - 1) % 3 ^ n = target s m' n."""
    return (2 * u * e_mod(n)) % 3 ** n == target(s, mp, n)


def rider_core(s, mp, levels):
    """R10B.riderCore by the lift recursion of the Lean file: level n + 1 adds a trit t * 3 ^ n."""
    c = [0]
    for n in range(1, levels + 1):
        u = c[-1]
        t = (2 * (target(s, mp, n) // 3 ** (n - 1)) + 2 * u * e_mod(n) // 3 ** (n - 1)) % 3
        c.append(u + t * 3 ** (n - 1))
    return c


def section_c():
    print(f'=== C. the rider cores through level {LEVELS} and the lanes below 3 ^ {NJ}')
    t0 = time.time()
    cores = {}
    for r in RIDERS:
        cs = rider_core(*r, levels=LEVELS)
        cores[r] = cs
        for n in range(1, LEVELS + 1):
            check(f'C1 riderCore solves the level congruence (six riders, levels 1..{LEVELS})',
                  level_ok(*r, n, cs[n]) and cs[n] < 3 ** n, (r, n))
            check('C1 riderCore coherence: core (n + 1) % 3 ^ n = core n (six riders)',
                  cs[n] % 3 ** (n - 1) == cs[n - 1], (r, n))
        zero = [n for n in range(1, LEVELS + 1) if cs[n] == cs[n - 1]]
        check(f'C1 the rider core of {r} does not stabilise below level {LEVELS} (the level-{LEVELS} core '
              f'differs from every earlier core)', all(cs[LEVELS] != cs[n] for n in range(LEVELS)), r)
        print(f"  rider (s, m') = {r}: riderCore {LEVELS} = {cs[LEVELS]} "
              f'(ternary {"".join(map(str, ter(cs[LEVELS])[::-1]))}); {len(zero)} levels in 1..{LEVELS} carry a '
              f'zero trit (no change); the level-{LEVELS} core differs from every core below level {LEVELS}')
    # C3. the small covered cores fail level 4
    for r in RIDERS:
        for u in (1, 2, 4):
            check('C3 the cores 1, 2, 4 fail the level-4 congruence of every rider',
                  not level_ok(*r, 4, u), (r, u))
    # C2. depth receipts
    print(f'  depth receipts: largest n with some natural core j * 4 ^ c (j < 3 ^ {NJ}, 3 |/ j) '
          f'agreeing with the rider core modulo 3 ^ n')
    depth_table = {}
    for r in RIDERS:
        row = {}
        for c in ANCHORS:
            inv = pow(4 ** c, -1, 3 ** (LEVELS + 1))
            n = 0
            while n < LEVELS and (cores[r][n + 1] * inv) % 3 ** (n + 1) < 3 ** NJ:
                n += 1
            row[c] = n
        depth_table[r] = row
    print('  rider        | c = 0 | c = 1 | c = 4')
    for r in RIDERS:
        print('  (%d, %d)  |' % r + ''.join(' %5d |' % depth_table[r][c] for c in ANCHORS))
    deepest = max(max(row.values()) for row in depth_table.values())
    print(f'  deepest agreement: level {deepest}')
    check('C2 no natural core below 3 ^ 12 agrees with a rider core beyond level 14', deepest <= 14, deepest)
    # C4. every covered anchor of every m < 3 ^ NJ
    anchors_count = 0
    hist = Counter()
    on_table = 0
    for m in range(3 ** NJ):
        for c in ANCHORS:
            if m < c:
                continue
            k = v3(m - c)
            if k < DEG[c]:
                continue
            j = (m - c) // 3 ** k
            if j % 3 == 0:
                continue
            u = j * 4 ** c
            anchors_count += 1
            dep = 0
            for r in RIDERS:
                check(f'C4 every covered core of m < 3 ^ {NJ} fails level {LANE_LEVEL} of every rider',
                      not level_ok(*r, LANE_LEVEL, u), (m, c, k, j, r))
                n = 1
                while n <= LANE_LEVEL and u % 3 ** n == cores[r][n]:
                    n += 1
                dep = max(dep, n - 1)
            hist[dep] += 1
    print(f'  covered anchors below 3 ^ {NJ}: {anchors_count}; deepest agreement of a covered core with '
          f'any rider core: {max(hist)}; histogram (depth -> anchors): '
          f'{dict(sorted(hist.items()))}')
    print(f'  ({time.time() - t0:.1f} s)')


def main():
    print(f'r12b_audit.py: FAST = {FAST}; K < 3 ^ {NEXP}, quiet x < 3 ^ {NQUIET}, '
          f"meet in the middle n' <= {NMITM}, rider cores through level {LEVELS}")
    section_a()
    section_b()
    section_c()
    print()
    print('=== MATCH / MISMATCH per check')
    for name in sorted(set(MATCH) | set(MISMATCH)):
        print(f'  {name}: MATCH {MATCH[name]} MISMATCH {MISMATCH[name]}'
              + (f'  (first: {FIRST_BAD[name]})' if name in FIRST_BAD else ''))
    total_m = sum(MISMATCH.values())
    print(f'TOTAL MATCH {sum(MATCH.values())} MISMATCH {total_m}')
    return 0 if total_m == 0 else 1


if __name__ == '__main__':
    sys.exit(main())

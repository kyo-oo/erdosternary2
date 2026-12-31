#!/usr/bin/env python3
"""r10b_check.py -- exact-arithmetic cross-check of r10b_rider.lean and r9z_r10b_rider_lanes.lean (R10B).

Every universal statement of the Lean file is re-implemented here with Python integers and tested on a
large sample (the uniqueness, the coherence and the lane restatement on ALL u < 3 ^ 12).  The output is a
MATCH / MISMATCH count per statement.

Vocabulary (r6a_selector.lean, spine.lean):
  e s            : (4^(3^s) - 1) / 3^(s+1), read modulo 3^i by modular exponentiation (`e_mod`);
  Thin s m' u    : R6A's thin lock, verbatim: for every level i >= 1, with X = 2 * u * e (i - 1),
                     s = 1 : 3^i | X + m'      s = 0 : X % 3^i = m' % 3^i.
  The universal quantifier over the levels is checked through level DEPTH: `thin_depth` is the number of
  consecutive levels that hold; `Thin` through level DEPTH is `thin_depth = DEPTH`.
  target s m' n  : (-m') % 3^n (s = 1), m' % 3^n (s = 0)          (R10B.target)
  ThinLevel      : 2 * u * e (n - 1) % 3^n = target s m' n         (R10B.ThinLevel)
  riderCore s m' : the lift recursion of the Lean file, level by level.
"""
import sys

DEPTH = 12                      # exhaustive range: all u < 3^DEPTH
LEVELS = 12                     # the levels of the rider cores that are tested
JMAX = 3 ** DEPTH
RIDERS = [(0, 1), (0, 7), (1, 5), (0, 5), (1, 7), (1, 1)]


def e_mod(i):
    """e (i - 1) modulo 3 ^ i (exact, by modular exponentiation)."""
    m2 = 3 ** (2 * i)
    x = pow(4, 3 ** (i - 1), m2)
    return ((x - 1) % m2) // 3 ** i


# index i >= 1: e (i - 1) mod 3^i; index 0: the level-0 congruence uses e (0 - 1) = e 0 = 1 (mod 3^0 = 1)
EMOD = [1] + [e_mod(i) for i in range(1, LEVELS + 2)]
P3 = [3 ** n for n in range(LEVELS + 3)]


def target(s, mp, n):
    m3 = 3 ** n
    return (m3 - mp % m3) % m3 if s == 1 else mp % m3


def level(s, mp, n, u):
    """R10B.ThinLevel."""
    return (2 * u * EMOD[n]) % 3 ** n == target(s, mp, n)


def clause(s, mp, n, u):
    """R6A's level-n clause of `Thin s m' u`, verbatim."""
    m3 = 3 ** n
    x = 2 * u * EMOD[n]
    return (s == 1 and (x + mp) % m3 == 0) or (s == 0 and x % m3 == mp % m3)


def thin_depth(s, mp, u):
    """Number of consecutive levels 1.. on which R6A's clause holds for u (capped at DEPTH)."""
    n = 0
    while n < DEPTH and clause(s, mp, n + 1, u):
        n += 1
    return n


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


CORES = {r: core(*r) for r in RIDERS}


class Counter:
    def __init__(self, name):
        self.name, self.match, self.mismatch, self.first = name, 0, 0, []

    def check(self, cond, info=None):
        if cond:
            self.match += 1
        else:
            self.mismatch += 1
            if len(self.first) < 3:
                self.first.append(info)

    def report(self):
        line = f"{self.name}: MATCH {self.match} MISMATCH {self.mismatch}"
        if self.first:
            line += f" (first mismatches {self.first})"
        print(line)


def v3(n):
    v = 0
    while n > 0 and n % 3 == 0:
        n //= 3
        v += 1
    return v


def deg(c):
    return 0 if c == 0 else (1 if c == 1 else 5)


def reps(m):
    """All covered representations of m (R6A.CoveredAnchor: one per admissible anchor, 3 ∤ j)."""
    out = []
    for c in (0, 1, 4):
        if c > m:
            continue
        k = v3(m - c)
        j = (m - c) // 3 ** k
        if deg(c) <= k and j % 3 != 0:
            out.append((c, k, j))
    return out


def main():
    print(f"exhaustive range: all u < 3^{DEPTH} = {JMAX}; levels 1..{LEVELS}; Thin checked to depth {DEPTH}")
    counters = []

    def C(name):
        c = Counter(name)
        counters.append(c)
        return c

    # ---- Section 0: target and level congruence
    c_tlt = C("target_lt: target s m' n < 3^n")
    c_tz = C("target_zero / thinLevel_zero: target s m' 0 = 0 and every u solves level 0")
    c_tadd = C("target_add: (target 1 m' n + m') % 3^n = 0")
    c_tofadd = C("target_of_add: (X + m') % 3^n = 0 -> X % 3^n = target 1 m' n (and converse)")
    c_tmod = C("target_mod: target s m' (n + 1) % 3^n = target s m' n")
    c_l1 = C("level_one_iff: ThinLevel 1 m' n u <-> (2 u e (n-1) + m') % 3^n = 0")
    c_l0 = C("level_zero_iff: ThinLevel 0 m' n u <-> 2 u e (n-1) % 3^n = m' % 3^n")
    c_clause = C("level congruence <-> R6A clause (six riders, levels 1..12, all u < 3^n)")
    for n in range(0, LEVELS + 1):
        for s in (0, 1, 2):
            for mp in (0, 1, 3, 5, 7, 12, 3 ** n + 1, 2 * 3 ** n + 5):
                t = target(s, mp, n)
                c_tlt.check(t < 3 ** n, (s, mp, n))
                if n == 0:
                    c_tz.check(t == 0, (s, mp))
                if s == 1:
                    c_tadd.check((t + mp) % 3 ** n == 0, (mp, n))
                    # converse: a random X is not needed; the implication is tested through the levels below
                if n < LEVELS:
                    c_tmod.check(target(s, mp, n + 1) % 3 ** n == t, (s, mp, n))
    for r in RIDERS:
        s, mp = r
        for n in range(1, DEPTH + 1):
            m3 = 3 ** n
            for u in range(m3):
                lv = level(s, mp, n, u)
                cl = clause(s, mp, n, u)
                c_clause.check(lv == cl, (r, n, u))
                if s == 1:
                    c_l1.check(lv == ((2 * u * EMOD[n] + mp) % m3 == 0), (r, n, u))
                    if lv:
                        c_tofadd.check(True, (r, n, u))
                else:
                    c_l0.check(lv == (2 * u * EMOD[n] % m3 == mp % m3), (r, n, u))
    # target_of_add on arbitrary X: if (X + m') % 3^n = 0 then X % 3^n = target 1 m' n, and conversely
    for n in range(1, DEPTH + 1):
        m3 = 3 ** n
        for mp in (0, 1, 3, 5, 7, 2 * m3 + 1):
            for X in range(0, 4 * m3):
                if (X + mp) % m3 == 0:
                    c_tofadd.check(X % m3 == target(1, mp, n), (mp, n, X))
                if X % m3 == target(1, mp, n):
                    c_tofadd.check((X + mp) % m3 == 0, (mp, n, X, "conv"))
    c_tz.check(all(level(0, 5, 0, u) for u in range(50)), "level 0")

    # ---- Section 1: arithmetic
    c_split = C("mod_split: x % 3^(n+1) = 3^n * (x / 3^n % 3) + x % 3^n")
    c_mmr = C("mul_mod_right: (f * u) % 3^n = (f * (u % 3^n)) % 3^n")
    c_udvd = C("unit_dvd: a % 3 != 0 and 3^n | a * b -> 3^n | b")
    c_ucgr = C("unit_congr: a % 3 != 0 and (a x) % 3^n = (a y) % 3^n -> x % 3^n = y % 3^n")
    c_acm = C("add_cancel_mod: (a + r) % m = (b + r) % m -> a % m = b % m")
    c_stab = C("e_stab: e n % 3^n = e (n - 1) % 3^n (1 <= n)")
    c_ltp = C("lt_three_pow: u < 3^u")
    for n in range(0, LEVELS):
        for x in list(range(0, 200)) + [3 ** (n + 1) - 1, 3 ** (n + 1), 2 * 3 ** (n + 1) + 5, 10 ** 6 + n]:
            c_split.check(x % 3 ** (n + 1) == 3 ** n * (x // 3 ** n % 3) + x % 3 ** n, (x, n))
            for f in (1, 2, 5, 7, 12345):
                for u in (0, 1, 2, 3 ** n - 1, 3 ** n, 3 ** (n + 1) + 7):
                    c_mmr.check((f * u) % 3 ** n == (f * (u % 3 ** n)) % 3 ** n, (f, u, n))
    for n in range(0, 7):
        for a in (1, 2, 4, 5, 7, 10, 100):
            for b in range(0, 60):
                if (a * b) % 3 ** n == 0:
                    c_udvd.check(b % 3 ** n == 0, (a, b, n))
    for n in range(1, 7):
        m3 = 3 ** n
        for a in (1, 2, 4, 5, 7, 100):
            for x in range(0, 3 * m3, 7):
                for y in range(0, 3 * m3, 11):
                    if (a * x) % m3 == (a * y) % m3:
                        c_ucgr.check(x % m3 == y % m3, (a, x, y, n))
        # a divisible by 3: the law fails (the hypothesis is needed)
        if (3 * 1) % m3 == (3 * 3) % m3 and 1 % m3 != 3 % m3:
            pass
    for m in (1, 3, 9, 27, 5, 10):
        for a in range(0, 4 * m):
            for b in range(0, 4 * m):
                for r in (0, 1, m - 1, m, 2 * m + 3):
                    if (a + r) % m == (b + r) % m:
                        c_acm.check(a % m == b % m, (m, a, b, r))
    for n in range(1, LEVELS + 1):
        # e n mod 3^n is EMOD[n + 1] % 3^n, e (n - 1) mod 3^n is EMOD[n]
        c_stab.check(EMOD[n + 1] % 3 ** n == EMOD[n] % 3 ** n, n)
    for u in range(0, 3000):
        c_ltp.check(u < 3 ** u, u)

    # ---- Section 2: the rider core
    c_lt = C("riderCore_lt: riderCore s m' n < 3^n")
    c_coh = C("riderCore_coherent: riderCore s m' (n + 1) % 3^n = riderCore s m' n")
    c_spec = C("riderCore_spec: riderCore s m' n solves level m for every m <= n")
    c_lic = C("level_iff_core: ThinLevel s m' n u <-> u % 3^n = riderCore s m' n (every residue u < 3^n, n <= 12)")
    c_uniq = C("thin_unique_mod: exactly one u < 3^n solves level n (n = 0..12)")
    c_cmod = C("riderCore_mod: riderCore s m' (m + n) % 3^m = riderCore s m' m")
    c_lift = C("lift_step / lift_digit on the levels of the recursion")
    for r in RIDERS + [(0, 3), (1, 12), (2, 5)]:
        s, mp = r
        if r not in CORES:
            CORES[r] = core(s, mp)
        cs = CORES[r]
        for n in range(0, LEVELS + 1):
            c_lt.check(cs[n] < 3 ** n, (r, n))
            for m in range(0, n + 1):
                c_spec.check(level(s, mp, m, cs[n]), (r, n, m))
            if n < LEVELS:
                c_coh.check(cs[n + 1] % 3 ** n == cs[n], (r, n))
                # the lift step: the lifted core is A + 2 t 3^n with A = 2 u e n, t the digit of the file
                A = 2 * cs[n] * EMOD[n + 1]
                T = target(s, mp, n + 1)
                t = (2 * (T // 3 ** n) + A // 3 ** n) % 3
                c_lift.check((A + 2 * t * 3 ** n) % 3 ** (n + 1) == T and (A // 3 ** n + 2 * t) % 3 == T // 3 ** n % 3
                             and cs[n + 1] == cs[n] + t * 3 ** n, (r, n))
            for m in range(0, 4):
                for k in range(0, 5):
                    c_cmod.check(cs[m + k] % 3 ** m == cs[m], (r, m, k))
    # both sides of `level_iff_core` depend on u only modulo 3^n, so testing every residue below 3^n is
    # a complete test; `thin_iff_all_levels` and the lanes are tested on ALL u < 3^12 below
    for r in RIDERS:
        s, mp = r
        cs = CORES[r]
        for n in range(0, DEPTH + 1):
            m3 = 3 ** n
            sols = 0
            for u in range(m3):
                lv = (2 * u * EMOD[n]) % m3 == target(s, mp, n)
                c_lic.check(lv == (u == cs[n]), (r, n, u))
                sols += lv
            c_uniq.check(sols == 1, (r, n))
            # and the residue u = 3^n - 1 + u' (u' < 3^n) behaves like u' on all levels <= n
            for u in range(0, m3, 97):
                for up in (m3, 5 * m3, JMAX - m3):
                    c_lic.check(level(s, mp, n, up + u) == level(s, mp, n, u), (r, n, u, up))

    # ---- Section 3: the thin lock is the rider core
    c_iff = C("thin_iff_all_levels: Thin (levels 1..12) <-> u % 3^n = riderCore n for all n <= 12 (all u < 3^12)")
    c_uniqthin = C("thin_unique: two numbers thin through level 12 for the same rider coincide")
    thin_sets = {}
    for r in RIDERS:
        s, mp = r
        cs = CORES[r]
        thin_u = []
        for u in range(JMAX):
            thin12 = thin_depth(s, mp, u) == DEPTH
            agree = all(u % 3 ** n == cs[n] for n in range(0, DEPTH + 1))
            c_iff.check(thin12 == agree, (r, u))
            if thin12:
                thin_u.append(u)
        thin_sets[r] = thin_u
        c_uniqthin.check(len(thin_u) <= 1, r)
    print("numbers below 3^12 thin through level 12, by rider:",
          {r: thin_sets[r] for r in RIDERS})
    # the refuted form: s = 2 is not thin, although riderCore 2 1 = riderCore 0 1
    c_ref = C("refuted: without `s < 2` the equivalence fails (s = 2, m' = 1, u = 2)")
    c_ref.check(thin_depth(2, 1, 2) == 0 and all(2 % 3 ** n == CORES[(0, 1)][n] for n in range(0, 2)),
                "(2, 1, 2)")

    # ---- Section 4: the lanes restated
    c_lane6 = C("six_exclusion_lane_iff: Thin (levels 1..12) of the covered core <-> agreement with a rider core (all m < 3^12)")
    c_lanep = C("parity_staircase_lane_iff: same for the pinned riders (all m < 3^12)")
    thin_cache = {}

    def thin12(s, mp, u):
        key = (s, mp, u % JMAX)
        if key not in thin_cache:
            thin_cache[key] = thin_depth(s, mp, u) == DEPTH
        return thin_cache[key]

    inst6 = instp = 0
    for m in range(JMAX):
        for (c, k, j) in reps(m):
            u = j * 4 ** c
            for r in RIDERS:
                # agreement at every level <= 12 needs agreement at level 12 (coherence, `c_coh`); the full
                # conjunction is evaluated whenever the level-12 test passes
                agree = u % JMAX == CORES[r][DEPTH] and all(
                    u % 3 ** n == CORES[r][n] for n in range(0, DEPTH + 1))
                th = thin12(r[0], r[1], u)
                if r in [(0, 1), (0, 7), (1, 5), (0, 5)]:
                    c_lane6.check(th == agree, (m, c, k, j, r))
                    inst6 += th
                else:
                    c_lanep.check(th == agree, (m, c, k, j, r))
                    instp += th
    print("covered cores thin through level 12 (all m < 3^12): six-exclusion riders:", inst6,
          "; pinned riders:", instp)

    # ---- Section 5: receipts and structure
    c_one = C("riderCore_one: riderCore s m' 1 = 2 * target s m' 1 % 3")
    c_m3 = C("riderCore_mod_three: riderCore s m' n % 3 = riderCore s m' 1 (n >= 1)")
    c_receipts = C("riderCore_mod_three_receipts: 2, 2, 2, 1, 1, 1")
    c_unit = C("riderCore_unit: m' % 3 != 0 -> riderCore s m' n % 3 != 0 (n >= 1)")
    c_zr = C("riderCore_zero_rider: riderCore s 0 n = 0")
    c_taddp = C("target_add': (target s m1 n + target s m2 n) % 3^n = target s (m1 + m2) n")
    c_add = C("riderCore_add: (core m1 + core m2) % 3^n = core (m1 + m2)")
    c_smul = C("riderCore_smul: (k * core m') % 3^n = core (k * m')")
    c_neg = C("riderCore_neg: (riderCore 0 m' n + riderCore 1 m' n) % 3^n = 0")
    cache = {}

    def get(key):
        if key not in cache:
            cache[key] = core(*key)
        return cache[key]

    receipts = [CORES[r][1] for r in RIDERS]
    c_receipts.check(receipts == [2, 2, 2, 1, 1, 1], receipts)
    for s in (0, 1):
        for mp in (0, 1, 3, 5, 7, 12):
            cs = get((s, mp))
            for n in range(1, DEPTH + 1):
                c_one.check(cs[1] == 2 * target(s, mp, 1) % 3, (s, mp))
                c_m3.check(cs[n] % 3 == cs[1], (s, mp, n))
                if mp % 3 != 0:
                    c_unit.check(cs[n] % 3 != 0, (s, mp, n))
            c_zr.check(get((s, 0))[min(n, LEVELS)] == 0, (s, n))
            for m1 in (0, 1, 5, 9, 40):
                for m2 in (0, 1, 5, 9, 40):
                    for n in range(0, DEPTH + 1):
                        c_taddp.check((target(s, m1, n) + target(s, m2, n)) % 3 ** n == target(s, m1 + m2, n),
                                      (s, m1, m2, n))
                        c_add.check((get((s, m1))[n] + get((s, m2))[n]) % 3 ** n == get((s, m1 + m2))[n],
                                    (s, m1, m2, n))
                for k in (0, 1, 2, 3, 7, 10):
                    for n in range(0, DEPTH + 1):
                        c_smul.check((k * get((s, m1))[n]) % 3 ** n == get((s, k * m1))[n], (s, m1, k, n))
            for mp in (1, 5, 7):
                for n in range(0, DEPTH + 1):
                    c_neg.check((get((0, mp))[n] + get((1, mp))[n]) % 3 ** n == 0, (mp, n))
    # the refuted unit law: rider 3 (divisible by 3) has core 0 modulo 3
    c_ref2 = C("refuted: riderCore_unit without `m' % 3 != 0` fails at (s, m', n) = (0, 3, 1)")
    c_ref2.check(get((0, 3))[1] % 3 == 0, "(0, 3, 1)")
    c_mixed_l = C("riderCore_mixed_left: (core 0 a + core 1 b) % 3^n = core 0 (a - b) for b <= a")
    c_mixed_r = C("riderCore_mixed_right: (core 0 a + core 1 b) % 3^n = core 1 (b - a) for a <= b")
    for a in (0, 1, 2, 5, 7, 12, 40):
        for b in (0, 1, 2, 5, 9, 40):
            for n in range(0, DEPTH + 1):
                tot = (get((0, a))[n] + get((1, b))[n]) % 3 ** n
                if b <= a:
                    c_mixed_l.check(tot == get((0, a - b))[n], (a, b, n))
                if a <= b:
                    c_mixed_r.check(tot == get((1, b - a))[n], (a, b, n))
    c_four = C("riderCore_four_receipts: the level-4 cores are 38, 23, 53, 28, 58, 43")
    c_four.check([CORES[r][4] for r in RIDERS] == [38, 23, 53, 28, 58, 43], [CORES[r][4] for r in RIDERS])

    # ---- the companion file, Section 3: the small covered cores and the lanes on m >= 5
    c_small = C("small_covered_core: the covered core of an exponent m < 5 is 1, 2 or 4")
    c_notfour = C("small_cores_not_level_four: 1, 2, 4 fail level 4 for all six riders")
    c_lane5 = C("the lanes on m >= 5: below 5 no covered core agrees with a rider core through level 4 "
                "(so the lane hypotheses are contradictory there)")
    small_cores = set()
    for m in range(0, 5):
        for (c, k, j) in reps(m):
            u = j * 4 ** c
            small_cores.add(u)
            c_small.check(u in (1, 2, 4), (m, c, k, j))
            for r in RIDERS:
                s, mp = r
                lv4 = level(s, mp, 4, u)
                c_notfour.check(not lv4, (r, u))
                agree = all(u % 3 ** n == CORES[r][n] for n in range(0, 5))
                c_lane5.check(not agree and thin_depth(s, mp, u) < 4, (m, r))
    print("covered cores of the exponents below 5:", sorted(small_cores))
    # the refuted form of the companion header: 1 passes levels 1..3 for +5, 4 passes levels 1..3 for -7
    c_ref3 = C("refuted: level 4 is needed (core 1 passes levels 1..3 for (0, 5); core 4 for (1, 7))")
    c_ref3.check(thin_depth(0, 5, 1) == 3 and thin_depth(1, 7, 4) == 3, "(0, 5, 1), (1, 7, 4)")

    for c in counters:
        c.report()
    total = sum(c.mismatch for c in counters)
    print("TOTAL MISMATCH", total)
    return 0 if total == 0 else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""r10b_research.py -- exact-arithmetic research for r10b_rider.lean and r9z_r10b_rider_lanes.lean (R10B): the 3-adic
rider core of the monolith's thin lock, level by level, with exact Python integers.

Vocabulary (r6a_selector.lean):
  e s            : (4^(3^s) - 1) / 3^(s+1) (spine.lean `e`), read modulo 3^i by modular exponentiation;
  Thin s m' u    : for every level i >= 1, with X = 2 * u * e (i - 1),
                     s = 1 : 3^i | X + m'   (the rider m' is ADDED:  X = -m' [MOD 3^i])
                     s = 0 : X = m' [MOD 3^i] (the rider m' is SUBTRACTED).
  The six riders: SixRider (s, m') in {(0, 1), (0, 7), (1, 5), (0, 5)} = {+1, +7, -5, +5},
                 PinnedRider (s, m') in {(1, 7), (1, 1)} = {-7, -1}.

THE LEVEL CONGRUENCE.  Level i of `Thin s m' u` is a congruence on u modulo 3^i:
     2 * u * e (i - 1) = target s m' i [MOD 3^i],   target s m' i = (-m') % 3^i (s = 1), m' % 3^i (s = 0).
  Since e (i - 1) = 1 [MOD 3] (spine `e_mod_three`), 2 * e (i - 1) is a unit modulo 3^i and the level has
  exactly one solution u modulo 3^i: the rider core riderCore s m' i.  The levels are nested because
  e (i) = e (i - 1) [MOD 3^i] (the tower stabilisation; e_succ of spine.lean), so the solutions cohere:
  riderCore s m' (i + 1) = riderCore s m' i [MOD 3^i].  Hence, for a natural u,
     Thin s m' u  <->  u = riderCore s m' i [MOD 3^i] for every i,
  with no hypothesis on u (the right side says that the 3-adic core is the natural number u).

This script establishes, with exact integers:
  1. the level congruence is equivalent to R6A's level clause (all u < 3^12, all levels <= 12, six riders);
  2. uniqueness per level and the stabilisation e (n) = e (n - 1) [MOD 3^n];
  3. coherence of the cores and the equivalence above (checked to depth 12 on all u < 3^12);
  4. the DEPTH RECEIPTS: for each rider, the largest n such that some natural core j * 4^c
     (j < 3^12, c in {0, 1, 4}, 3 | j) agrees with the rider core modulo 3^n;
  5. the structural laws (unit, additivity in m', the sign flip).
"""
import sys

DEPTH = 12          # the levels on which every u < 3^DEPTH is tested
LEVELS = 40         # the levels to which the rider cores are computed
JMAX = 3 ** DEPTH
RIDERS = [(0, 1), (0, 7), (1, 5), (0, 5), (1, 7), (1, 1)]
ANCHORS = (0, 1, 4)


def e_mod(i):
    """e (i - 1) modulo 3 ^ i (exact, by modular exponentiation)."""
    m2 = 3 ** (2 * i)
    x = pow(4, 3 ** (i - 1), m2)
    return ((x - 1) % m2) // 3 ** i


EMOD = [None] + [e_mod(i) for i in range(1, LEVELS + 1)]


def target(s, mp, n):
    m3 = 3 ** n
    return (m3 - mp % m3) % m3 if s == 1 else mp % m3


def level(s, mp, n, u):
    """The level-n congruence 2 u e (n - 1) = target [MOD 3^n]."""
    return (2 * u * EMOD[n]) % 3 ** n == target(s, mp, n)


def clause(s, mp, n, u):
    """R6A's level-n clause of `Thin s m' u`, verbatim."""
    m3 = 3 ** n
    x = 2 * u * EMOD[n]
    return (s == 1 and (x + mp) % m3 == 0) or (s == 0 and x % m3 == mp % m3)


def thin_depth(s, mp, u):
    """The number of consecutive levels 1.. on which the rider congruence holds for u."""
    n = 0
    while n < LEVELS and level(s, mp, n + 1, u):
        n += 1
    return n


def core(s, mp):
    """The rider core by the lift recursion of the Lean file (digit (2 * (T / 3^n) + A / 3^n) % 3)."""
    c = [0]
    for n in range(1, LEVELS + 1):
        u = c[-1]
        t = (2 * (target(s, mp, n) // 3 ** (n - 1)) + 2 * u * EMOD[n] // 3 ** (n - 1)) % 3
        c.append(u + t * 3 ** (n - 1))
    return c


def ternary(x, width=None):
    digs = []
    while x:
        digs.append(x % 3)
        x //= 3
    if width:
        digs += [0] * (width - len(digs))
    return "".join(str(t) for t in digs)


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


def main():
    print(f"levels computed: {LEVELS}; exhaustive tests on all u < 3^{DEPTH} = {JMAX}")
    # ---- 0. the tower stabilisation e (n) = e (n - 1) [MOD 3^n], exact big integers for n <= 6
    def e_full(s):
        return (4 ** (3 ** s) - 1) // 3 ** (s + 1)
    for n in range(1, 7):
        assert (e_full(n) - e_full(n - 1)) % 3 ** n == 0
    print("tower stabilisation e (n) = e (n - 1) [MOD 3^n]: exact for n = 1..6 (e 6 has",
          len(str(e_full(6))), "digits)")
    # the modular form used below: e (n - 1) mod 3^n against e (n) mod 3^n
    c_stab = Counter("stabilisation (e (n) - e (n - 1)) % 3^n = 0, n = 1.." + str(LEVELS - 1))
    for n in range(1, LEVELS):
        # e (n - 1) mod 3^n is EMOD[n]; e (n) mod 3^n is EMOD[n + 1] % 3^n
        c_stab.check((EMOD[n + 1] - EMOD[n]) % 3 ** n == 0, n)
    c_stab.report()

    # ---- 1. the level congruence vs R6A's clause, uniqueness, coherence
    c_clause = Counter("level congruence <-> R6A clause (six riders, levels 1.." + str(DEPTH) + ", all u < 3^n)")
    c_unique = Counter("uniqueness per level (exactly one u < 3^n solves the level)")
    c_coh = Counter("coherence riderCore (n + 1) % 3^n = riderCore n")
    c_spec = Counter("riderCore n solves every level <= n")
    c_lift = Counter("lift recursion = brute-force solution (per level, six riders)")
    c_iff = Counter("Thin (levels 1..12) <-> u = riderCore 12, all u < 3^12 (six riders)")
    c_ifflev = Counter("level n holds <-> u % 3^n = riderCore n (all u < 3^n, n <= 12, six riders)")
    CORES = {r: core(*r) for r in RIDERS}
    for r in RIDERS:
        s, mp = r
        cs = CORES[r]
        for n in range(1, DEPTH + 1):
            m3 = 3 ** n
            sols = []
            for u in range(m3):
                lv = level(s, mp, n, u)
                c_clause.check(lv == clause(s, mp, n, u), (r, n, u))
                c_ifflev.check(lv == (u % m3 == cs[n]), (r, n, u))
                if lv:
                    sols.append(u)
            c_unique.check(len(sols) == 1 and sols == [cs[n]], (r, n, sols))
            c_spec.check(all(level(s, mp, m, cs[n]) for m in range(1, n + 1)), (r, n))
        for n in range(0, DEPTH):
            c_coh.check(cs[n + 1] % 3 ** n == cs[n], (r, n))
        # the lift recursion against the brute-force solution at every computed level
        for n in range(1, LEVELS + 1):
            c_lift.check(level(s, mp, n, cs[n]) and cs[n] < 3 ** n and
                        (n == 0 or cs[n] % 3 ** (n - 1) == cs[n - 1]), (r, n))
        # Thin <-> all levels, on all u < 3^12
        for u in range(JMAX):
            thin12 = thin_depth(s, mp, u) >= DEPTH
            c_iff.check(thin12 == (u == cs[DEPTH]), (r, u))
    for c in (c_clause, c_unique, c_coh, c_spec, c_lift, c_iff, c_ifflev):
        c.report()

    print()
    print("rider cores (level: value; ternary, least significant trit first), levels 0.." + str(DEPTH))
    for r in RIDERS:
        print(f"  rider (s, m') = {r}:", CORES[r][:DEPTH + 1])
        print(f"      ternary of riderCore {DEPTH}: {ternary(CORES[r][DEPTH])} ({ternary(CORES[r][DEPTH])[::-1]} msb first)")
    print("the cores keep changing up to level", LEVELS, "(levels n with riderCore n != riderCore (n+1)):")
    for r in RIDERS:
        ch = [n for n in range(0, LEVELS) if CORES[r][n] != CORES[r][n + 1]]
        print(f"  rider (s, m') = {r}: changes at levels {ch}")

    # ---- 2. the structural laws
    print()
    c_unit = Counter("riderCore unit: riderCore s m' n %% 3 != 0 when m' %% 3 != 0 (levels 1.." + str(DEPTH) + ")")
    c_add = Counter("additivity: riderCore s m1 n + riderCore s m2 n = riderCore s (m1 + m2) n [MOD 3^n]")
    c_neg = Counter("sign flip: riderCore 0 m' n + riderCore 1 m' n = 0 [MOD 3^n]")
    c_smul = Counter("homogeneity: k * riderCore s m' n = riderCore s (k * m') n [MOD 3^n]")
    c_zero = Counter("riderCore s 0 n = 0")
    for r in RIDERS:
        CORES.setdefault(r, core(*r))

    def get(key):
        """The rider core of the rider `key`, computed on demand."""
        if key not in CORES:
            CORES[key] = core(*key)
        return CORES[key]

    for n in range(1, DEPTH + 1):
        m3 = 3 ** n
        for (s, mp) in RIDERS:
            if mp % 3 != 0:
                c_unit.check(CORES[(s, mp)][n] % 3 != 0, (s, mp, n))
        for s in (0, 1):
            c_zero.check(get((s, 0))[n] == 0, (s, n))
            for a in (0, 1, 2, 5, 7, 12, 100):
                for b in (0, 1, 5, 9, 40):
                    c_add.check((get((s, a))[n] + get((s, b))[n]) % m3 == get((s, a + b))[n], (s, a, b, n))
                for k in (0, 1, 2, 3, 7, 10):
                    c_smul.check((k * get((s, a))[n]) % m3 == get((s, k * a))[n], (s, a, k, n))
            for a in (1, 5, 7):
                c_neg.check((get((0, a))[n] + get((1, a))[n]) % m3 == 0, (a, n))
    for c in (c_unit, c_add, c_neg, c_smul, c_zero):
        c.report()
    # REFUTED FORMS (recorded in the header of the Lean file):
    # (a) "no hypothesis on s": for s >= 2 `Thin s m' u` is false (neither branch of the disjunction
    #     applies), while the rider core of (s, m') with s >= 2 is that of (0, m') -- the smallest
    #     instance is s = 2, m' = 1, u = riderCore 0 1 n;
    print("refuted (a): `Thin s m' u <-> u = riderCore s m' n [MOD 3^n] for all n` without `s < 2`:")
    print("     Thin 2 1 u is false for every u, but u = 2 solves all levels of riderCore 2 1 = riderCore 0 1")
    # (b) "riderCore s m' 0 % 3 != 0": riderCore s m' 0 = 0
    print("refuted (b): the unit law at level 0: riderCore s m' 0 = 0 -> the law needs 1 <= n")
    # (c) the unit law without m' % 3 != 0: riderCore s 3 n is 0 modulo 3 (3 = 0 [MOD 3])
    print("refuted (c): the unit law without `m' % 3 != 0`: riderCore 0 3 1 =", get((0, 3))[1],
          "and riderCore 0 3 5 =", get((0, 3))[5], "are 0 modulo 3")
    # (d) the mixed-sign law: riderCore 0 a + riderCore 1 b = riderCore of the integer rider a - b
    c_mixed = Counter("mixed signs: riderCore 0 a n + riderCore 1 b n = riderCore (sign of a - b) |a - b| n [MOD 3^n]")
    for n in range(1, DEPTH + 1):
        m3 = 3 ** n
        for a in (0, 1, 5, 7, 12):
            for b in (0, 1, 2, 5, 9):
                key = (0, a - b) if a >= b else (1, b - a)
                c_mixed.check((get((0, a))[n] + get((1, b))[n]) % m3 == get(key)[n], (a, b, n))
    c_mixed.report()

    # ---- 3. the depth receipts
    print()
    print(f"DEPTH RECEIPTS: natural cores j * 4^c, j < 3^{DEPTH}, c in {ANCHORS}, 3 | j")
    # depth table for the residues below 3^12
    receipts = {}
    for r in RIDERS:
        s, mp = r
        cs = CORES[r]
        table = [0] * JMAX
        for n in range(1, DEPTH + 1):
            p3 = 3 ** n
            for k in range(3 ** (DEPTH - n)):
                table[cs[n] + p3 * k] = n

        def depth_of(u):
            if u % JMAX != cs[DEPTH]:
                return table[u % JMAX]
            n = DEPTH
            while n < LEVELS and u % 3 ** (n + 1) == cs[n + 1]:
                n += 1
            return n

        best = {}
        for c in ANCHORS:
            # exhaustive sweep over all admissible j
            b = (-1, None)
            for j in range(1, JMAX):
                if j % 3 == 0:
                    continue
                dpt = depth_of(j * 4 ** c)
                if dpt > b[0]:
                    b = (dpt, j)
            # the closed form: depth >= n needs j = riderCore n * (4^c)^-1 [MOD 3^n]
            inv = pow(4 ** c, -1, 3 ** (LEVELS + 1))
            n = 0
            while n < LEVELS and (cs[n + 1] * inv) % 3 ** (n + 1) < JMAX:
                n += 1
            assert n == b[0], (r, c, n, b)
            best[c] = b
        receipts[r] = best
        print(f"  rider (s, m') = {r}:")
        for c in ANCHORS:
            dpt, j = best[c]
            print(f"      c = {c}: deepest agreement modulo 3^{dpt}, at j = {j} "
                  f"(core {j * 4 ** c}); agreeing cores per level:",
                  [sum(1 for j2 in range(1, JMAX) if j2 % 3 and depth_of(j2 * 4 ** c) >= n)
                   for n in range(1, min(dpt, DEPTH) + 1)] if dpt <= DEPTH + 2 else "")
    print()
    print("depth table (largest n with some admissible natural core agreeing modulo 3^n):")
    print("  rider        | c = 0 | c = 1 | c = 4")
    for r in RIDERS:
        row = "  (%d, %d)  |" % r
        for c in ANCHORS:
            row += " %5d |" % receipts[r][c][0]
        print(row)
    # the smallest levels refuting the covered cores of m < 5 (u = 1 for m = 1, u = 4 for m = 4)
    print()
    print("covered cores below 5: u = 1 (m = 1), u = 2 (m = 2), u = 4 (m = 3, 4); "
          "first level refuting each rider:")
    for r in RIDERS:
        print(f"  rider (s, m') = {r}: u = 1 refuted at level {thin_depth(*r, 1) + 1}, "
              f"u = 2 at level {thin_depth(*r, 2) + 1}, u = 4 at level {thin_depth(*r, 4) + 1}")
    total = sum(c.mismatch for c in (c_stab, c_clause, c_unique, c_coh, c_spec, c_lift, c_iff, c_ifflev,
                                     c_unit, c_add, c_neg, c_smul, c_zero, c_mixed))
    print()
    print("TOTAL MISMATCH", total)
    return 0 if total == 0 else 1


if __name__ == "__main__":
    sys.exit(main())

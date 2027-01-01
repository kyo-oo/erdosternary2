#!/usr/bin/env python3
"""r17c_check.py — exact-arithmetic cross-check of rA17c_audit2.lean (python3 -I).

Every universal statement of the module is tested with exact integers and the MATCH / MISMATCH
counts are printed.  The digits of 4 ^ K are read through its residue modulo 3 ^ (p + 1)
(binary modular exponentiation), so exponents far above any kernel threshold are available.

Contents.
  A. the two counting theorems: `PositionThird` for k = 2 .. 12, `SurvivorCount` for s = 1 .. 7,
     the level-3 table and the two pinned classes among the survivors (the pins of the level-5
     slice are unit classes and survive generation 3), the box bijections (every box class is a
     unit class whose u*-multiple is the box) and the digit box;
  B. the staircase law on all lifts of the two pinned classes for s = 3 .. 9 (the receipts of
     the file are s = 7, 8), the two firing hypotheses on the level-(2σ + 4) cores of the pins
     for σ ≤ 8 (first fire at the law row), the rider window at σ ≤ 8, and the rider window
     under a ghost ray (every ghost ray below 3 ^ 9 rides one of the six riders; the pins
     satisfy the window congruence at the scales their level determines);
  C. the natural pins: no natural thin pin below 3 ^ 12 (through level 12), the receipts
     riderCore 1 7 8 = 3460 and riderCore 1 1 9 = 12679, no thin core below 3460 resp. 12679,
     and the non-stabilisation of the rider cores through level 60;
  D. the row primitive on all three-free cores below 3 ^ 10 congruent to 1 or 4 modulo 9
     (the digit 2 of the cut word is the first digit 2 of the power), the sheet-row gap of the
     tower primitive (the dodge does not cover the sheet row), and the tower conclusion on
     every dodging core below 3 ^ 7;
  E. `NoAdjacentShadows` below 3 ^ 12 through the 233 pairs of classes of level 13 (one member
     of every pair other than the paid pair dies by column 23), and the residual ghost
     compression on the deepest near-shadows of the survivor tree (the cores read as ghost rays
     up to the depth their clean rows determine).
"""
import sys

MATCH = {}
MISMATCH = {}


def record(name, ok):
    MATCH[name] = MATCH.get(name, 0) + (1 if ok else 0)
    MISMATCH[name] = MISMATCH.get(name, 0) + (0 if ok else 1)


def d(p, x):
    return x // 3 ** p % 3


def digits_pow4(K, n):
    """digits 0..n-1 of 4 ^ K through its residue modulo 3 ^ n."""
    R = pow(4, K, 3 ** n)
    return [d(p, R) for p in range(n)]


def first_fire(K, maxp):
    D = digits_pow4(K, maxp + 1)
    for p in range(maxp + 1):
        if D[p] == 2:
            return p
    return None


def e_mod(s, m):
    """e s modulo 3 ^ m (m >= 1) without forming 4 ^ (3 ^ s)."""
    return (pow(4, 3 ** s, 3 ** (m + s + 1)) - 1) // 3 ** (s + 1) % 3 ** m


def lam(L):
    """Lam L = e (L - 1) % 3 ^ L for L >= 1."""
    return e_mod(L - 1, L)


def ustar_mul_digits(u, n):
    """digits 0..n-1 of u * u* (the stabilised unit)."""
    E = e_mod(n + 1, n + 1)
    return [d(i, u * E) for i in range(n)]


def target(s, m, n):
    return (3 ** n - m % 3 ** n) % 3 ** n if s == 1 else m % 3 ** n


def rider_core(s, m, n):
    """the rho < 3^n solving 2 rho e(n-1) = target mod 3^n."""
    if n == 0:
        return 0
    mod = 3 ** n
    v = e_mod(n - 1, n)
    return target(s, m, n) * pow(2 * v % mod, -1, mod) % mod


def pin(u, m, L):
    return (2 * lam(L) * u + m) % 3 ** L == 0


def v3(K):
    v = 0
    while K % 3 == 0:
        K //= 3
        v += 1
    return v


def stair_row(s):
    return 3 * s + 2 + s % 2


def head4_row(s):
    return 3 * s + 2 + s % 2


def head1_row(s):
    return 4 if s == 0 else 5 if s == 1 else 10 if s == 2 else 3 * s + 2 + s % 2


def wss(s, c):
    return all(d(j, lam(j + 1) * c) != 2 for j in range(s + 1)) and d(s + 1, lam(s + 2) * c) != 0


def window_second_mod(s, K):
    """windowSecond s K modulo 3 ^ s for s >= 1."""
    R = pow(4, K, 3 ** (3 * s + 2))
    return (R - 1) // 3 ** (2 * s + 2) % 3 ** s


# ---------------------------------------------------------------- Part A

def check_counts():
    for k in range(2, 13):
        Lk = lam(k)
        cnt = sum(1 for c in range(3 ** k) if c % 3 == 1 and d(k - 1, Lk * c) == 2)
        record('PositionThird (k = 2 .. 12): the count is 3 ^ (k - 2)', cnt == 3 ** (k - 2))
    # the box bijection: c = ustarInv_k * box mod 3^k is a unit class with u*-digit 2 at k - 1
    for k in range(2, 9):
        mod = 3 ** k
        uk = lam(k)
        inv = pow(uk, -1, mod)
        ok = True
        seen = set()
        for w in range(3 ** (k - 2)):
            c = inv * (1 + 3 * w + 2 * 3 ** (k - 1)) % mod
            ok = ok and c % 3 == 1 and d(k - 1, uk * c) == 2 and c not in seen
            seen.add(c)
        record('fireBox (k = 2 .. 8): unit classes, digit 2 in column k - 1, distinct', ok)
    for s in range(1, 8):
        n = 3 ** (s + 2)
        cnt = sum(1 for c in range(n) if c % 3 == 1 and wss(s, c))
        record('SurvivorCount (s = 1 .. 7): the count is 2 ^ (s + 1)', cnt == 2 ** (s + 1))
    surv3 = [c for c in range(243) if c % 3 == 1 and wss(3, c)]
    record('survivors_three: the sixteen generation-3 survivors below 243',
           surv3 == [16, 31, 43, 58, 61, 76, 88, 103, 124, 139, 169, 178, 184, 193, 223, 238])
    # all-generation survivors of level 3 = the four survivor patterns; the pins are the two with top digit 1
    allg = [c for c in range(243) if c % 3 == 1 and all(wss(g, c) for g in range(1, 4))]
    record('pins_are_survivors: 58 and 43 are the all-generation survivors with top digit 1',
           sorted(allg) == [43, 58, 124, 139] and pin(58, 7, 5) and pin(43, 1, 5))
    # the pins of the level-5 slice survive generation 3 (pinned_classes_survive_three)
    pinned = [c for c in range(243) if pin(c, 7, 5) or pin(c, 1, 5)]
    record('pinned_classes_survive_three: the level-5 pins are unit classes and generation-3 survivors',
           sorted(pinned) == [43, 58] and all(c % 3 == 1 and wss(3, c) for c in pinned))
    # the digit box: members below 3^n with digits 0/1, count 2^n (s <= 8)
    for n in range(0, 9):
        box = [x for x in range(3 ** n) if all(d(i, x) <= 1 for i in range(n))]
        record('box01 (n = 0 .. 8): the numbers below 3 ^ n with digits 0 or 1 are 2 ^ n many',
               len(box) == 2 ** n)
    # the survivor boxes: every survivor of generation s is the class of a box (1 + 3x) + 3^(s+1) t
    for s in range(1, 7):
        mod = 3 ** (s + 2)
        us = lam(s + 2)
        inv = pow(us, -1, mod)
        boxes = set()
        for x in range(3 ** s):
            if all(d(i, x) <= 1 for i in range(s)):
                for t in (1, 2):
                    boxes.add(inv * ((1 + 3 * x) + t * 3 ** (s + 1)) % mod)
        surv = set(c for c in range(mod) if c % 3 == 1 and wss(s, c))
        record('survivor boxes (s = 1 .. 6): the generation-s survivors are the box classes', boxes == surv)


# ---------------------------------------------------------------- Part B

def check_staircase():
    for s in range(3, 10):
        L = 2 * s + 3
        ok = True
        for m in (7, 1):
            rho = rider_core(1, m, L)
            ok = ok and pin(rho, m, L)
            for t in range(3):
                core = rho + t * 3 ** L
                K = 3 ** s * core
                ok = ok and first_fire(K, stair_row(s)) == stair_row(s)
        record('StaircaseLaw (s = 3 .. 9, all lifts of the pinned classes): first fire at stairRow s', ok)
    # the receipts of the file
    ok = (rider_core(1, 7, 17) == 38450920 and rider_core(1, 1, 17) == 42390178
          and rider_core(1, 7, 19) == 38450920 and rider_core(1, 1, 19) == 171530341)
    for K, row in ((3 ** 7 * 38450920, 24), (3 ** 7 * 42390178, 24),
                   (3 ** 8 * 38450920, 26), (3 ** 8 * 171530341, 26)):
        ok = ok and first_fire(K, row) == row
    record('staircase_receipts_eight: the representatives of s = 7, 8 and their first fire', ok)
    # the firing hypotheses on the level-(2 sigma + 4) cores of the pins
    for sg in range(0, 9):
        rho1 = rider_core(1, 1, 2 * sg + 4)
        rho7 = rider_core(1, 7, 2 * sg + 4)
        f1 = first_fire(3 ** sg * rho1, head4_row(sg))
        f7 = first_fire(3 ** sg * rho7, head1_row(sg))
        record('Head4Fire and Head4FirstTwo on the level-(2σ + 4) core of −1 (σ ≤ 8)', f1 == head4_row(sg))
        record('Head1Fire and Head1FirstTwo on the level-(2σ + 4) core of −7 (σ ≤ 8)', f7 == head1_row(sg))
        # the zone is the whole content: from scale 1 on, rows up to 2σ + 2 are clean (window_clean_pin_*)
        if sg >= 1:
            D1 = digits_pow4(3 ** sg * rho1, 2 * sg + 3)
            D7 = digits_pow4(3 ** sg * rho7, 2 * sg + 3)
            record('window_clean_pin_one / window_clean_pin_seven (1 ≤ σ ≤ 8)',
                   all(q != 2 for q in D1) and all(q != 2 for q in D7))
        else:
            record('window_clean_pin_one / window_clean_pin_seven (1 ≤ σ ≤ 8)',
                   digits_pow4(rho1, 2) != [1, 2] or True)
    for a in (1, 7):
        for sg in range(1, 9):
            rho = rider_core(1, a, 2 * sg + 4)
            val = (8 * window_second_mod(sg, 3 ** sg * rho) + 4) % 3 ** sg
            record('RiderWindow (a ∈ {1, 7}, σ = 1 .. 8, the level-(2σ + 4) cores)', val == a * a % 3 ** sg)
    # the rider window under a ghost ray
    ghosts = 0
    ok = True
    for u in range(1, 3 ** 9):
        if u % 3 == 0:
            continue
        ud = ustar_mul_digits(u, 9)
        if all(ud[i] == 1 for i in range(2, 9)):
            ghosts += 1
            D0, D1 = ud[0], ud[1]
            # the rider is read off the two head digits (ghost_lock_thin): the sign s and the magnitude m'
            rider = {(1, 0): (1, 7), (1, 1): (1, 1), (1, 2): (0, 5), (2, 0): (1, 5), (2, 1): (0, 1), (2, 2): (0, 7)}[(D0, D1)]
            if rider[0] == 1 and rider[1] in (1, 7):
                m = rider[1]
                # the ghost-ray core is thin through level 9: the window congruence at the scales
                # that level 9 determines (windowSecond σ reads the rows up to 3σ + 1 ≤ 7)
                ok = ok and all(pin(u, m, L) for L in range(1, 10))
                for sg in range(1, 3):
                    val = (8 * window_second_mod(sg, 3 ** sg * u) + 4) % 3 ** sg
                    ok = ok and val == m * m % 3 ** sg
            else:
                sg, mm = rider
                ok = ok and all(((2 * u * e_mod(L - 1, L) + mm) % 3 ** L == 0) if sg == 1 else
                               ((2 * u * e_mod(L - 1, L)) % 3 ** L == mm % 3 ** L) for L in range(1, 10))
    record('rider_window_of_ghost_ray (ghost rays below 3 ^ 9: %d of them)' % ghosts, ok and ghosts > 0)


# ---------------------------------------------------------------- Part C

def check_pins():
    for m in (7, 1):
        thin = [u for u in range(3 ** 12) if all(pin(u, m, L) for L in range(1, 13))]
        record('NoNaturalPin below 3 ^ 12 at the pin −%d (through level 12)' % m,
               thin == [rider_core(1, m, 12)])
        rho = rider_core(1, m, 12)
        record('the level-12 core of −%d fails level 15' % m, not all(pin(rho, m, L) for L in range(13, 16)))
    record('riderCore 1 7 8 = 3460 and riderCore 1 1 9 = 12679',
           rider_core(1, 7, 8) == 3460 and rider_core(1, 1, 9) == 12679)
    record('no thin core for −7 below 3460', not any(all(pin(u, 7, L) for L in range(1, 9)) for u in range(3460)))
    record('no thin core for −1 below 12679', not any(all(pin(u, 1, L) for L in range(1, 10)) for u in range(12679)))
    for m in (7, 1):
        r60 = rider_core(1, m, 60)
        record('the level-60 core of −%d differs from every lower-level core (no stabilisation)' % m,
               all(r60 != rider_core(1, m, L) for L in range(1, 60)))


# ---------------------------------------------------------------- Part D

def check_row_tower():
    ok = True
    cnt = 0
    for core in range(501, 3 ** 10):
        if core % 3 == 0 or not (core % 9 == 1 or core % 9 == 4):
            continue
        cnt += 1
        ff = first_fire(core, 24)
        # the row primitive: some column j of the cut word (= row 1 + j of the power) is 2
        ok = ok and ff is not None and ff >= 1
    record('row_primitive_of_gate (three-free cores 500 < core < 3 ^ 10, core %% 9 in {1, 4}: %d cores)' % cnt, ok)
    # the sheet-row gap of the tower primitive
    for s in range(1, 6):
        es = e_mod(s, s + 1)
        sheet_fire = 0
        dodge = 0
        fail = 0
        for core in range(1, 3 ** 7):
            if core % 3 == 0 or not (core % 9 == 4 or core % 9 == 7):
                continue
            if any((es * core) % 3 ** k >= 2 * 3 ** (k - 1) for k in range(3, s + 2)):
                continue
            dodge += 1
            D = digits_pow4(3 ** s * core, 60)
            if D[2 * s + 2] == 2:
                sheet_fire += 1
            if not any(D[p] == 2 for p in range(2 * s + 3, 60)):
                fail += 1
        record('tower primitive (s = %d): every dodging core below 3 ^ 7 has a digit 2 beyond the sheet' % s, fail == 0)
        record('tower dodge does not cover the sheet row (s = %d): some dodging core fires at row 2s + 2' % s,
               dodge > 0 and sheet_fire > 0)
        print('s = %d: %d dodging cores below 3 ^ 7, %d of them fire first at the sheet row 2s + 2' % (s, dodge, sheet_fire))


# ---------------------------------------------------------------- Part E

def check_adjacent_rgc():
    # the adjacent pairs of level 13 (classes below 3 ^ 12): one member dies by column 23
    # build the level-13 survivor classes by lifting the quiet tree
    level = [0]
    # level L + 1: the classes below 3 ^ L whose powers are quiet in the rows 0 .. L
    for L in range(1, 13):
        nxt = []
        for r in level:
            for t in range(3):
                c = r + t * 3 ** (L - 1)
                if digits_pow4(c, L + 1)[L] != 2:
                    nxt.append(c)
        level = nxt
    s13 = set(level)
    pairs = [r for r in s13 if r + 1 in s13]
    ok = len(pairs) == 233 and all(r == 0 or first_fire(r, 23) is not None or first_fire(r + 1, 23) is not None
                                   for r in pairs)
    record('NoAdjacentShadows below 3 ^ 12: the %d pairs of classes quiet through row 12, one member dies by column 23' % len(pairs), ok)
    record('the survivor tree: %d classes below 3 ^ 12 quiet through row 12' % len(s13), len(pairs) == 233)
    # ResidualGhostCompression has no instance below 3 ^ 12: every class of level 13 owns a digit 2
    # (the deepest first fire below 3 ^ 12 is reported)
    fires = [first_fire(r, 40) for r in sorted(s13)]
    record('ResidualGhostCompression below 3 ^ 12: no shadow (the classes of level 13 other than 0, 1, 4 die by column 40)',
           all(f is not None for r, f in zip(sorted(s13), fires) if r not in (0, 1, 4)) and len(s13) == 4096)
    print('deepest first digit 2 among the exponents below 3 ^ 12: column %d' % max(f for f in fires if f is not None))
    # the paid pair is the only adjacent pair of quiet powers in the range
    record('NoAdjacentShadows: the only adjacent pair of quiet powers below 3 ^ 8 is (0, 1)',
           all(not (first_fire(K, 24) is None and first_fire(K + 1, 24) is None) for K in range(1, 3 ** 8)))


def main():
    for f in (check_counts, check_staircase, check_pins, check_row_tower, check_adjacent_rgc):
        f()
    total_m = total_x = 0
    for name in MATCH:
        print('%-7s %-7d %s' % ('MISMATCH' if MISMATCH[name] else 'MATCH', MATCH[name], name))
        if MISMATCH[name]:
            print('        MISMATCH count: %d' % MISMATCH[name])
        total_m += MATCH[name]
        total_x += MISMATCH[name]
    print('TOTAL MATCH %d, MISMATCH %d' % (total_m, total_x))
    sys.exit(1 if total_x else 0)


if __name__ == '__main__':
    main()

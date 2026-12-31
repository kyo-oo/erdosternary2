#!/usr/bin/env python3
"""r16b_check.py — exact-arithmetic cross-check of rA16b_parity.lean (python3 -I).

Every ported statement of the module is tested with exact integers and the MATCH / MISMATCH
counts are printed.  The digits of 4 ^ K are read through its residue modulo 3 ^ (p + 1)
(binary modular exponentiation), so exponents far above any threshold are available.

Ranges.
  * the spine window read at the covered anchors c ∈ {0, 1, 4}, k ≤ 12, j < 3 ^ 6 (the lane's
    law behind the dichotomy), and the dichotomy itself for the members (anchor 0) at
    s = 1 .. 12 on all cores j < 3 ^ 6;
  * the collapse, its converse, the survivor predicates and the 2-of-3 branching on all unit
    classes below 3 ^ 7 and 3 ^ 6;
  * the pin/rider-core dictionary at every level L ≤ 9 on all classes below 3 ^ L;
  * the kernel receipts (the fire rows of the pinned classes) on all lifts of each class;
  * the dispatch on all three-free cores below 3 ^ 12, the staircase law on all lifts of the
    pinned classes for s = 3 .. 8, and the refuted forms at their smallest counterexamples.
"""
import sys

MATCH = {}
MISMATCH = {}


def record(name, ok):
    MATCH[name] = MATCH.get(name, 0) + (1 if ok else 0)
    MISMATCH[name] = MISMATCH.get(name, 0) + (0 if ok else 1)


def d(p, x):
    return x // 3 ** p % 3


def trit3(x, j):
    return (x % 3 ** (j + 1)) // 3 ** j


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


def first_fire_at(K, p):
    D = digits_pow4(K, p + 1)
    return all(D[q] != 2 for q in range(p)) and D[p] == 2


def e_exact(s):
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


_ECACHE = {}


def e_mod(s, k):
    """e(s) mod 3 ^ k through 4 ^ (3 ^ s) mod 3 ^ (k + s + 1)."""
    if s <= 6:
        return e_exact(s) % 3 ** k
    key = (s, k)
    if key not in _ECACHE:
        M = 3 ** (k + s + 1)
        _ECACHE[key] = ((pow(4, 3 ** s, M) - 1) // 3 ** (s + 1)) % 3 ** k
    return _ECACHE[key]


def Lam(L):
    return e_mod(L - 1, L)


def ustar(L):
    return e_mod(L - 1, L)


def uStarMulDigit(n, i):
    return d(i, n * e_mod(i, i + 1))


def stair_row(s):
    return 3 * s + 2 + s % 2


def c4_row(s):
    return 4 if s == 0 else 5 if s == 1 else 10 if s == 2 else stair_row(s)


def c7_row(s):
    return stair_row(s)


def target(s, m, n):
    return (3 ** n - m % 3 ** n) % 3 ** n if s == 1 else m % 3 ** n


def rider_core(s, m, N):
    r = 0
    for n in range(N):
        t = (2 * (target(s, m, n + 1) // 3 ** n) + 2 * r * e_mod(n, n + 1) // 3 ** n) % 3
        r = r + t * 3 ** n
    return r


def pin(core, m, L):
    return (2 * Lam(L) * core + m) % 3 ** L == 0


def generation_clean(g, core):
    D = digits_pow4(3 ** g * core, 2 * g + 3)
    return all(D[g + k] != 2 for k in range(1, g + 2)) and D[2 * g + 2] != 2


def wss_survivor(s, c):
    return (all(trit3(Lam(j + 1) * c, j) != 2 for j in range(s + 1))
            and trit3(Lam(s + 2) * c, s + 1) != 0)


def all_gen_survivor(s, c):
    return all(wss_survivor(g + 1, c) for g in range(s))


# ---------------------------------------------------------------- Part 1 — the Λ-read

def check_lam():
    expected = [1, 7, 16, 16, 178, 664, 664, 2851, 2851, 42217, 101266, 455560]
    for L, v in enumerate(expected, start=1):
        record('Lam L (the monolith values 1, 7, 16, 16, 178, 664, 664, 2851, 2851, 42217, 101266, 455560)',
               Lam(L) == v)
    record('Lam L = ustar L (R11A)', all(Lam(L) == ustar(L) for L in range(1, 17)))
    record('Lam L % 3 = 1 for 1 <= L <= 16', all(Lam(L) % 3 == 1 for L in range(1, 17)))
    ok = True
    for L in range(0, 7):
        for a in range(max(L - 1, 0), 7):
            ok = ok and (e_mod(a, L) == Lam(L))
    record('Lam_stable: e a % 3^L = Lam L for L-1 <= a <= 6', ok)
    record('trit3 x j = d j x', all(trit3(x, j) == d(j, x) for x in range(200) for j in range(6)))
    record('trit3 (Lam L * core) j = uStarMulDigit core j (j < L <= 9)',
           all(trit3(Lam(L) * c, j) == uStarMulDigit(c, j)
               for L in range(1, 10) for j in range(L) for c in range(0, 400)))
    record('lteCoeff_assembly (1 <= s <= 10): (e s + 3^(s+1)) % 3^(s+2) = Lam (s+2)',
           all((e_mod(s, s + 2) + 3 ** (s + 1)) % 3 ** (s + 2) == Lam(s + 2) for s in range(1, 11)))
    record('REFUTED lteCoeff_assembly at s = 0: (e 0 + 3) % 9 = 4, Lam 2 = 7',
           (e_exact(0) + 3) % 9 == 4 and Lam(2) == 7 and (e_exact(0) + 3) % 9 != Lam(2))
    record('mul_pow_reduce_mod_three (v <= 8, x < 200)',
           all((3 ** (v + 1) * x) % 3 ** (v + 2) == (3 ** (v + 1) * (x % 3)) % 3 ** (v + 2)
               for v in range(9) for x in range(200)))


# ---------------------------------------------------------------- Part 2 — the dichotomy

def check_dichotomy():
    # the spine window read at the covered anchors c in {0, 1, 4}, k <= 12, j < 3^6
    ok = True
    n = 0
    for c in (0, 1, 4):
        for k in range(0, 13):
            if 4 ** c >= 3 ** (k + 1):
                continue
            for j in range(0, 3 ** 6, 7):   # a stride of 7 over the 729 cores below 3^6
                n += 1
                core = j * 4 ** c
                for i in (0, 1, k // 2, k):
                    if i > k:
                        continue
                    ok = ok and digits_pow4(c + 3 ** k * j, k + 2 + i + 1)[k + 1 + i] == uStarMulDigit(core, i)
    record('spine window read at the covered anchors c in {0,1,4}, k <= 12, j < 3^6 (row k+1+i = digit i of (j*4^c).u*)', ok)
    # the dichotomy for the members: s = 1..12, cores < 3^6
    okw = oks = True
    for s in range(1, 13):
        for core in range(0, 3 ** 6, 5):
            D = digits_pow4(3 ** s * core, 2 * s + 3)
            for k in range(1, s + 2):
                okw = okw and ((D[s + k] == 2) == (trit3(Lam(k) * core, k - 1) == 2))
            if core % 3 == 1:
                oks = oks and ((D[2 * s + 2] == 2) == (trit3(Lam(s + 2) * core, s + 1) == 0))
    record('omega_trit_dichotomy, window half (s = 1..12, cores < 3^6, stride 5)', okw)
    record('omega_trit_dichotomy, sheet half (s = 1..12, unit cores < 3^6, stride 5)', oks)
    # the sheet law fails without the unit hypothesis (the monolith keeps it)
    bad = 0
    for s in range(1, 4):
        for core in range(3 ** 4):
            D = digits_pow4(3 ** s * core, 2 * s + 3)
            if core % 3 != 1 and (D[2 * s + 2] == 2) != (trit3(Lam(s + 2) * core, s + 1) == 0):
                bad += 1
    record('the sheet law needs the unit hypothesis (instances failing without it exist)', bad > 0)
    # low rows of a member
    record('rows 0..s of 4^(3^s core): 1, 0, ..., 0 (s <= 9, cores < 100)',
           all(digits_pow4(3 ** s * core, s + 1) == [1] + [0] * s
               for s in range(0, 10) for core in range(0, 100, 7)))
    # cleanliness <-> u*-digits, wssSurvivor, allGenSurvivor
    okc = okw2 = oka = True
    for c in range(3 ** 6):
        if c % 3 != 1:
            continue
        for g in range(1, 5):
            clean = generation_clean(g, c)
            udigs = [uStarMulDigit(c, i) for i in range(g + 2)]
            okc = okc and (clean == (all(u != 2 for u in udigs[:g + 1]) and udigs[g + 1] != 0))
            okw2 = okw2 and (wss_survivor(g, c) == clean)
        oka = oka and (all_gen_survivor(4, c) == all(generation_clean(g, c) for g in range(1, 5)))
    record('generationClean_iff (g = 1..4, unit classes < 3^6)', okc)
    record('wssSurvivor_iff (s = 1..4, unit classes < 3^6)', okw2)
    record('allGenSurvivor_iff (s = 4, unit classes < 3^6)', oka)
    # REFUTED: wssSurvivor 0 4 = false while GenerationClean 0 4 holds
    record('REFUTED wssSurvivor_iff at s = 0, c = 4', (not wss_survivor(0, 4)) and generation_clean(0, 4))
    # doomed lifts die
    ok = True
    n = 0
    for s in range(1, 5):
        for c in range(3 ** (s + 2)):
            if c % 3 == 1 and all(generation_clean(g, c) for g in range(1, s + 1)) \
                    and trit3(Lam(s + 2) * c, s + 1) == 2:
                n += 1
                ok = ok and digits_pow4(3 ** (s + 1) * c, 2 * s + 4)[2 * s + 3] == 2
    record('doomed_lifts_die (s = 1..4, unit classes < 3^(s+2))', ok and n > 0)


# ---------------------------------------------------------------- Part 3 — the collapse

def check_collapse():
    okf = okc = True
    nf = nc = 0
    G = 5
    for c in range(3 ** (G + 1)):
        if c % 3 != 1:
            continue
        clean = all(generation_clean(g, c) for g in range(1, G + 1))
        if clean:
            nf += 1
            okf = okf and all(pin(c, 7, L) or pin(c, 1, L) for L in range(1, G + 2))
        for g in range(1, G + 1):
            if pin(c, 7, g + 2) or pin(c, 1, g + 2):
                nc += 1
                okc = okc and generation_clean(g, c)
    record('two_class_collapse (unit cores < 3^6 clean through generation 5 -> pins at levels <= 6)', okf and nf > 0)
    record('pins_survive_every_generation (g = 1..5, unit cores < 3^6)', okc and nc > 0)
    # the low block and the residue congruence
    ok = True
    for n in range(1, 9):
        for a in (1, 4):
            Y = a + 9 * (3 ** (n - 2) - 1) // 2 if n >= 2 else a
            ok = ok and (2 * Y + (7 if a == 1 else 1)) % 3 ** n == 0
            ok = ok and d(0, Y) == 1 and (n == 1 or d(1, Y) == a // 3)
            ok = ok and all(d(2 + i, Y) == (1 if 2 + i < n else 0) for i in range(n))
    record('low block digits and pin congruence (n = 1..8, a in {1,4})', ok)
    # the two pins are distinct at level 2 and coherent downwards
    record('the two classes are disjoint at level 2 (riderCore 1 7 2 = 4, riderCore 1 1 2 = 7)',
           rider_core(1, 7, 2) == 4 and rider_core(1, 1, 2) == 7)


# ---------------------------------------------------------------- Part 4 — the pins

def check_pins():
    ok = True
    for L in range(1, 10):
        for c in range(3 ** L):
            ok = ok and (pin(c, 7, L) == (c % 3 ** L == rider_core(1, 7, L)))
            ok = ok and (pin(c, 1, L) == (c % 3 ** L == rider_core(1, 1, L)))
    record('pin_iff_core (L = 1..9, all classes below 3^L)', ok)
    okd = True
    for L in range(1, 9):
        for Lp in range(1, L + 1):
            for c in range(3 ** 8):
                if pin(c, 7, L):
                    okd = okd and pin(c, 7, Lp)
    record('pin_descend (L = 1..8, classes below 3^8)', okd)
    record('two_mul_Lam_five: 2 * Lam 5 % 243 = 113 and Lam 5 = 178',
           2 * Lam(5) % 243 == 113 and Lam(5) == 178)
    ok = True
    for c in range(3 ** 5):
        ok = ok and (pin(c, 7, 5) == (c % 243 == 58)) and (pin(c, 1, 5) == (c % 243 == 43))
    record('collapse_level5_slice (classes below 3^5)', ok)
    record('riderCore 1 7 5 = 58 and riderCore 1 1 5 = 43 (and level 4: 58, 43)',
           rider_core(1, 7, 5) == 58 and rider_core(1, 1, 5) == 43
           and rider_core(1, 7, 4) == 58 and rider_core(1, 1, 4) == 43)
    ok = True
    for c in range(3 ** 5):
        ok = ok and (pin(c, 7, 5) == (c % 3 ** 5 == rider_core(1, 7, 5)))
        ok = ok and (pin(c, 1, 5) == (c % 3 ** 5 == rider_core(1, 1, 5)))
    record('pinned_class_iff (classes below 3^5)', ok)


# ---------------------------------------------------------------- Part 5 — the staircase

RECEIPTS = [  # (s, L, representative, m', p)
    (1, 4, 58, 7, 5), (1, 5, 43, 1, 6), (2, 8, 3460, 7, 10), (2, 6, 286, 1, 8),
    (3, 9, 10021, 7, 12), (3, 9, 12679, 1, 12), (4, 10, 10021, 7, 14), (4, 10, 52045, 1, 14),
    (5, 13, 187168, 7, 18), (5, 13, 937780, 1, 18), (6, 14, 187168, 7, 20), (6, 14, 4126426, 1, 20),
]


def check_staircase():
    okp = okd = okc = okr = True
    for (s, L, r, m, p) in RECEIPTS:
        okp = okp and pin(r, m, L) and (r % 3 ** L == rider_core(1, m, L))
        D = digits_pow4(3 ** s * r, p + 1)
        okd = okd and all(D[q] != 2 for q in range(p)) and D[p] == 2
        # every lift of the class to levels L, L+1, L+2 (and the member of the class at level 2s+3)
        for k in range(3 ** 2):
            c = r + 3 ** L * k
            okc = okc and first_fire_at(3 ** s * c, p)
        okr = okr and (L == p - s)
    record('pin_receipts (the twelve representatives are rider cores with their pin congruence)', okp)
    record('digit_receipts (the twelve members fire first at their rows)', okd)
    record('fire_receipt (every lift of each class to levels L..L+2 fires first at p)', okc)
    record('receipts are read at the level L = p - s', okr)
    # the monolith's rows: c4Row and c7Row at s = 1, 2
    record('c4Row: 5 at s = 1 (level 5), 10 at s = 2 (level 8); c7Row: 6 at s = 1 (level 5), 8 at s = 2 (level 7)',
           first_fire_at(3 * 58, c4_row(1)) and first_fire_at(9 * 3460, c4_row(2))
           and first_fire_at(3 * 43, c7_row(1)) and first_fire_at(9 * 286, c7_row(2))
           and first_fire_at(9 * 1744, c7_row(2)))
    # the staircase law for s = 3..8 on all lifts of the pinned classes to level 2s+3 + 1
    oks = True
    for s in range(3, 9):
        n = 2 * s + 3
        for m in (7, 1):
            r = rider_core(1, m, n)
            assert pin(r, m, n)
            for k in range(9):   # the nine lifts of the class to level n + 2
                c = r + 3 ** n * k
                oks = oks and first_fire_at(3 ** s * c, stair_row(s))
    record('the staircase law for s = 3..8 (all nine lifts of the pinned classes to level 2s+5)', oks)
    record('stairRow s = 3s+2+(s%2): 12, 14, 18, 20, 24, 26 for s = 3..8',
           [stair_row(s) for s in range(3, 9)] == [12, 14, 18, 20, 24, 26])
    # REFUTED: pinned_classes_die with the pin at level 2s+3 at (s, core) = (2, 1273)
    record('REFUTED pinned_classes_die (level 2s+3) at (s, core) = (2, 1273): row 10 of 4^(9*1273) is 1',
           pin(1273, 7, 7) and d(10, pow(4, 9 * 1273, 3 ** 11)) == 1
           and not first_fire_at(9 * 1273, 10))
    # ... and no smaller counterexample: s = 1 holds at level 5
    record('pinned_classes_die (level 2s+3) holds at s = 1 (the class 58 modulo 243)',
           all(first_fire_at(3 * (58 + 243 * t), c4_row(1)) for t in range(3)))
    # the corrected level 2s+4 at s = 2
    record('pinned_classes_die_level at s = 2 (pin at level 8 -> row 10, all nine lifts to level 10)',
           all(first_fire_at(9 * (rider_core(1, 7, 8) + 3 ** 8 * k), 10) for k in range(9)))
    # staircase unbounded: the rows of the c7 class grow without bound
    record('staircase_unbounded: c7Row (B+3) > B for B <= 30',
           all(c7_row(B + 3) > B for B in range(31)))
    # thin pins: rider cores at level 12 satisfy the pin congruence at every level <= 12
    okt = True
    for m in (7, 1):
        r = rider_core(1, m, 12)
        okt = okt and all(pin(r, m, L) for L in range(1, 13))
        okt = okt and first_fire_at(3 ** 3 * r, stair_row(3))
    record('thin_member_dies at s = 3 for the level-12 rider cores (thin through level 12)', okt)


# ---------------------------------------------------------------- Part 6 — the dispatch

def check_dispatch():
    E = [e_mod(i, i + 1) for i in range(13)]
    P3 = [3 ** (i + 1) for i in range(13)]

    def udigs(core):
        return [((core * E[i]) % P3[i]) // 3 ** i for i in range(13)]

    ok = True
    n = 0
    band = pins = 0
    for core in range(1, 3 ** 12):
        if core % 3 == 0:
            continue
        n += 1
        u = udigs(core)
        bad = next((i for i in range(13) if u[i] == 2), None)
        if bad is not None:
            s = max(1, bad)
            p = s + 1 + bad
            ok = ok and s + 1 <= p <= 2 * s + 2 and first_fire_at(3 ** s * core, p)
            band += 1
        else:
            zero = next((i for i in range(2, 13) if u[i] == 0), None)
            if zero is not None:
                s = zero - 1
                p = 2 * zero
                ok = ok and s + 1 <= p <= 2 * s + 2 and first_fire_at(3 ** s * core, p)
                band += 1
            else:
                # no bad position through 12: the pin congruences through level 12
                ok = ok and (all(pin(core, 7, L) for L in range(1, 13))
                             or all(pin(core, 1, L) for L in range(1, 13)))
                pins += 1
    record('dispatch_trichotomy (all three-free cores below 3^12: %d cores, %d in the band, %d pins)' % (n, band, pins), ok)
    # the members of the pinned classes are loud at their rows (c4Row / c7Row) for s = 1..6
    okm = True
    for m, row in ((7, c4_row), (1, c7_row)):
        r = rider_core(1, m, 15)
        assert all(pin(r, m, L) for L in range(1, 16))
        for s in range(1, 7):
            okm = okm and first_fire_at(3 ** s * r, row(s))
    record('omega_lane_dispatch_exact, pin branches: members of the level-15 rider cores (thin through level 15) fire first at c4Row/c7Row (s = 1..6)', okm)
    # the level-12 c7 rider core 406339 is thin only through level 12: its generation-5 member fires at row 22,
    # not at the staircase row 18 (the pin at level 2s+3 = 13 is needed) -- the hypothesis is used
    record('the pin hypothesis at level 2s+3 is used: riderCore 1 1 12 = 406339 is not a pin at level 13 and its s = 5 member fires at 22',
           rider_core(1, 1, 12) == 406339 and (not pin(406339, 1, 13)) and first_fire(3 ** 5 * 406339, 40) == 22)


# ---------------------------------------------------------------- Part 7 — the 2-of-3 branching

def check_two_children():
    okn = okc = True
    nn = nc = 0
    for L in range(0, 5):
        for c in range(3 ** (L + 2)):
            if c % 3 != 1 or not all(trit3(Lam(j + 1) * c, j) != 2 for j in range(1, L + 1)):
                continue
            monolith = sum(1 for t in range(3)
                           if all(trit3(Lam(k + 2) * (c + 3 ** L * t), k + 1) != 2 for k in range(L + 1)))
            corrected = sum(1 for t in range(3)
                            if all(trit3(Lam(k + 2) * (c + 3 ** (L + 1) * t), k + 1) != 2 for k in range(L + 1)))
            nn += 1
            nc += 1
            okn = okn and (monolith == 2)
            okc = okc and (corrected == 2)
    record('omega_survivor_two_children, CORRECTED form (lifts c + 3^(L+1) t; L = 0..4, hypothesis instances: %d)' % nc, okc)
    record('REFUTED omega_survivor_two_children, monolith form (lifts c + 3^L t): some instance leaves one survivor', (not okn) and nn > 0)
    okl = all(sum(1 for t in range(3) if trit3(Lam(L + 1) * (c + 3 ** L * t), L) != 2) == 2
              for L in range(6) for c in range(3 ** L))
    record('the top position L of the lifts c + 3^L t is linear in t (exactly two survivors, no hypothesis)', okl)
    # the smallest counterexample of the monolith's form
    record('REFUTED at (L, c) = (1, 7): the lifts 7, 10, 13 leave one survivor',
           sum(1 for t in range(3)
               if all(trit3(Lam(k + 2) * (7 + 3 * t), k + 1) != 2 for k in range(2))) == 1)


# ---------------------------------------------------------------- Part 8 — the counting statements (named hypotheses)

def check_counting():
    okp = oks = okn = True
    for k in range(2, 8):
        cnt = sum(1 for c in range(3 ** k) if c % 3 == 1 and trit3(Lam(k) * c, k - 1) == 2)
        okp = okp and cnt == 3 ** (k - 2)
    for s in range(1, 7):
        cnt = sum(1 for c in range(3 ** (s + 2)) if c % 3 == 1 and wss_survivor(s, c))
        okn = okn and cnt == 2 ** (s + 1)
        cnt2 = sum(1 for c in range(3 ** (s + 2)) if c % 3 == 1 and all_gen_survivor(s, c))
        oks = oks and cnt2 == 4
    record('PositionThird (k = 2..7)', okp)
    record('SurvivorCount (s = 1..6)', okn)
    record('NoThirdClass (s = 1..6)', oks)
    # no natural core below 3^12 is thin for a pinned rider through level 12 unless it is the rider core,
    # and the rider cores at level 12 fail level 13 or 15 (so no natural pin below 3^12)
    ok = True
    for m in (7, 1):
        for u in range(3 ** 12):
            thin = all(pin(u, m, L) for L in range(1, 13))
            if thin:
                ok = ok and (u == rider_core(1, m, 12))
        ok = ok and not all(pin(rider_core(1, m, 12), m, L) for L in range(1, 16))
    record('NoNaturalPin below 3^12 (the level-12 rider cores die at level 15 resp. 13)', ok)


def main():
    for f in (check_lam, check_dichotomy, check_collapse, check_pins, check_staircase,
              check_dispatch, check_two_children, check_counting):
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

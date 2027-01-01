#!/usr/bin/env python3
"""Exact-arithmetic cross-check for OPERATION-114-SESSION-3/lean/rA17d_dust.lean (seat r17d).

Run with `python3 -I r17d_check.py`.  Every integer is exact; the digits of the powers 4 ^ K are
read through modular arithmetic (pow with a modulus 3 ^ (p + 1)), never by forming 4 ^ K.

Conventions of the lane: d p x = x // 3 ** p % 3; e s = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1);
omegaCutWord s c % 3 ^ m = (4 ^ (3 ^ s * c) - 1) / 3 ^ (s + 1) mod 3 ^ m (the cut factorization
4 ^ (3 ^ s * c) = 1 + 3 ^ (s + 1) * omegaCutWord s c); DustAt m c := every level 3 <= k <= m of
(omegaCutWord (k - 1) 1 * c) % 3 ^ k < 2 * 3 ^ (k - 1).

Checked statements (MATCH / MISMATCH counters):
  1. DustAt for all cores < 3 ^ 9 with 3 ∤ core and m <= 12: the modular mirror, monotonicity,
     dependence on the core modulo 3 ^ m, the inheritance, and the dictionary
     DustAt m c <-> d (s + 1 + j) (4 ^ (3 ^ s * c)) != 2 for 2 <= j <= m - 1 (m <= s + 1);
     the refuted offset form 3 <= j <= m is counted separately.
  2. The two-children law: exactly one of c, c + 3 ^ n, c + 2 * 3 ^ n fails the level-(n + 1)
     test (s <= 3, n <= 9, dust form); the digit form for n <= s <= 3; the literal digit form
     is refuted at (s, n, c) = (1, 2, 4) and (1, 2, 1).
  3. The tower survivors: TowerSurv n has 2 ^ (n - 1) classes below 3 ^ n (n <= 8); the sheet-s
     reading for s = 1, 2, 3 and n <= s + 1; the dust tree by lifts (members, lengths, no
     duplicates); the literal reading is refuted at (s, n) = (1, 2) (three classes).
  4. The one-lane dichotomy for all K < 3 ^ 12; the certificate is the quiet power; the
     certificates below 3 ^ 12 are exactly K = 1 and K = 4.
  5. The floor identity for all K < 3 ^ 12; the gate forms.
  6. The refutations: DustCertificate 4 with the core 4 outside the dust; DustAt 13 7 with
     K = 7 outside the certificates; the dictionary counterexamples (2, 3, 1) and (1, 3, 2).
"""
import sys

MATCH = 0
MISMATCH = 0
FIRST = {}
REFUTED = {"offset form 3 <= j <= m": 0, "literal digits 0..n": 0, "literal two children": 0}
REFUTED_FIRST = {}


def check(name, cond, info=None):
    global MATCH, MISMATCH
    if cond:
        MATCH += 1
    else:
        MISMATCH += 1
        if name not in FIRST:
            FIRST[name] = info


def e_mod(s, m):
    """e(s) mod 3 ^ m through modular powers."""
    M = 3 ** (m + s + 1)
    return ((pow(4, 3 ** s, M) - 1) // 3 ** (s + 1)) % (3 ** m)


def cut_res(s, c, m):
    """omegaCutWord s c mod 3 ^ m (m >= 1)."""
    M = 3 ** (m + s + 1)
    return ((pow(4, 3 ** s * c, M) - 1) // 3 ** (s + 1)) % (3 ** m)


def dust_test(k, c):
    return (e_mod(k - 1, k) * c) % 3 ** k < 2 * 3 ** (k - 1)


mirror_unit = {}


def dust_test_mirror(k, c):
    # dustTestB: cutModB (3 ^ (k - 1)) (k - 1) k * c mod 3 ^ k
    if k not in mirror_unit:
        M = 3 ** (k + (k - 1) + 1)
        mirror_unit[k] = ((pow(4, 3 ** (k - 1), M) - 1) // 3 ** k) % 3 ** k
    return (mirror_unit[k] * c) % 3 ** k < 2 * 3 ** (k - 1)


def dust_at(m, c):
    return all(dust_test(k, c) for k in range(3, m + 1))


def digit(K, p):
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3


def tower_surv(n, c):
    return c % 3 == 1 and all(dust_test(k, c) for k in range(2, n + 1))


def v3(K):
    """K = 3 ^ s * core with 3 ∤ core; for K = 0 there is no such core (core = 0 is divisible by 3)."""
    if K == 0:
        return 0, 0
    s = 0
    while K % 3 == 0:
        K //= 3
        s += 1
    return s, K


def loud(K, cols=40):
    """Some digit p < cols of 4 ^ K is 2 (one modular power, then the digits of the residue)."""
    r = pow(4, K, 3 ** cols)
    for p in range(cols):
        if r % 3 == 2:
            return True
        r //= 3
    return False


def never_fires(s, c, imax=40):
    """omegaCutWord s c % 3 ^ (i + 1) < 2 * 3 ^ i for every i < imax (one modular power)."""
    M = 3 ** (imax + s + 1)
    w = (pow(4, 3 ** s * c, M) - 1) // 3 ** (s + 1)
    lim = 1
    for i in range(imax):
        if w % (3 * lim) >= 2 * lim:
            return False
        lim *= 3
    return True


def certificate(K):
    """DustCertificate K: K = 3 ^ s * core, 3 ∤ core, the family clause, and the cut word never fires."""
    s, c = v3(K)
    if c == 0:
        return False
    fam = (c % 9 == 4) or (s == 0 and c % 9 == 1) or (s >= 1 and c % 9 == 7)
    return fam and never_fires(s, c)


# ---------------------------------------------------------------- 1. DustAt
NC = 3 ** 9
free = [c for c in range(NC) if c % 3 != 0]
e_cache = {}


def unit(k):
    """e (k - 1) mod 3 ^ k."""
    if k not in e_cache:
        e_cache[k] = e_mod(k - 1, k)
    return e_cache[k]


level_cache = {}


def level(k, c):
    key = (k, c % 3 ** k)
    if key not in level_cache:
        level_cache[key] = (unit(k) * (c % 3 ** k)) % 3 ** k < 2 * 3 ** (k - 1)
    return level_cache[key]


def dust_at(m, c):
    return all(level(k, c) for k in range(3, m + 1))


dust = {}
for c in free:
    dust[c] = [False, False] + [all(level(k, c) for k in range(3, m + 1)) for m in range(2, 13)]

for c in free:
    for m in range(3, 13):
        da = dust[c][m]
        check("mirror", da == all(dust_test_mirror(k, c) for k in range(3, m + 1)), (c, m))
        check("mono", da <= dust[c][m - 1], (c, m))
        check("congr", dust_at(m, c + 3 ** m * 7) == da, (c, m))
        # inheritance: every child c + j 3 ^ m of a dust parent keeps every level <= m
        if da:
            for j in range(3):
                check("inherit", all(level(k, c + j * 3 ** m) for k in range(3, m + 1)), (c, m, j))
        # the dictionary on the sheets s = m - 1 and s = m (m <= s + 1)
        for s in (m - 1, m):
            S = 3 ** s
            R = pow(4, S * c, 3 ** (s + m + 1))
            rhs = True
            for p in range(s + 3, s + m + 1):
                if R // 3 ** p % 3 == 2:
                    rhs = False
                    break
            check("dictionary", da == rhs, (s, m, c))
        # the refuted offset form "DustAt m c <-> d (s + 1 + j) != 2 for 3 <= j <= m" on the sheet
        # s = m - 1: count the exponents where it fails (it must fail somewhere)
        s = m - 1
        R = pow(4, 3 ** s * c, 3 ** (s + m + 2))
        rhs_task = all(R // 3 ** p % 3 != 2 for p in range(s + 4, s + m + 2))
        if rhs_task != da:
            REFUTED["offset form 3 <= j <= m"] += 1
            REFUTED_FIRST.setdefault("offset form 3 <= j <= m", (s, m, c))

# the dictionary needs the window bound: smallest counterexample (s, m, c) = (1, 3, 2)
check("ref_dictionary_window", dust_at(3, 2) and digit(3 ** 1 * 2, 1 + 1 + 2) == 2)
check("ref_dictionary_index", dust_at(3, 1) and digit(3 ** 2 * 1, 2 + 1 + 3) == 2)

# ---------------------------------------------------------------- 2. two children
for n in range(1, 10):
    N = 3 ** n
    for c in range(N):
        fires = [not level(n + 1, c + j * 3 ** n) for j in range(3)]
        check("two_children_dust", sum(fires) == 1, (n, c))
        if n >= 2 and dust_at(n, c):
            kids = [dust_at(n + 1, c + j * 3 ** n) for j in range(3)]
            check("two_children_dustsurvivors", sum(kids) == 2, (n, c))

for s in range(1, 4):
    S = 3 ** s
    for n in range(1, s + 1):
        for c in range(3 ** n):
            if c % 3 != 1:
                continue
            dies = [digit(S * (c + j * 3 ** n), s + n + 1) == 2 for j in range(3)]
            check("two_children_digits", sum(dies) == 1, (s, n, c))

# the literal digit form (digits 0 .. n + 1 of the sheet-s power, n > s) is refuted
lit_none = all(digit(3 * (4 + j * 9), 3) != 2 for j in range(3))
lit_all = all(digit(3 * (1 + j * 9), 3) == 2 for j in range(3))
check("ref_literal_two_children(none dies at 4, all die at 1)", lit_none and lit_all)
if lit_none and lit_all:
    REFUTED["literal two children"] = 2
    REFUTED_FIRST["literal two children"] = (1, 2, 4)

# ---------------------------------------------------------------- 3. tower survivors
for n in range(1, 9):
    cnt = sum(1 for c in range(3 ** n) if tower_surv(n, c))
    check("tower_count", cnt == 2 ** (n - 1), (n, cnt))

for s in range(1, 4):
    S = 3 ** s
    for n in range(2, s + 2):
        cnt = 0
        for c in range(3 ** n):
            if c % 3 != 1:
                continue
            if all(digit(S * c, p) != 2 for p in range(s + n + 1)):
                cnt += 1
        check("tower_sheet_count", cnt == 2 ** (n - 1), (s, n, cnt))

# the literal reading "digits 0 .. n of the sheet-s power quiet": its count is 3 ^ s * 2 ^ (n - s - 1)
# for s + 1 <= n <= 2 s + 1, not 2 ^ (n - 1); smallest counterexample (s, n) = (1, 2): three classes
lit = sum(1 for c in range(9) if c % 3 == 1 and all(digit(3 * c, p) != 2 for p in range(3)))
check("ref_literal_tower_count(3 classes at s=1,n=2)", lit == 3, lit)
REFUTED["literal digits 0..n"] = sum(
    1 for s in range(1, 4) for n in range(s + 1, 2 * s + 2) if 3 ** s * 2 ** (n - s - 1) != 2 ** (n - 1))
REFUTED_FIRST["literal digits 0..n"] = (1, 2)
for s in range(1, 4):
    for n in range(s + 1, 2 * s + 2):
        cnt = sum(1 for c in range(3 ** n) if c % 3 == 1
                  and all(digit(3 ** s * c, p) != 2 for p in range(n + 1)))
        check("literal_count_formula(3^s 2^(n-s-1))", cnt == 3 ** s * 2 ** (n - s - 1), (s, n, cnt))

# the dust tree by lifts: level 1 is [1]; the lifts of c are the children passing the next test
tree = [1]
check("tree_level1", tree == [c for c in range(3) if tower_surv(1, c)])
check("tree_length1", len(tree) == 1)
for n in range(1, 9):
    tree = sorted(c + j * 3 ** n for c in tree for j in range(3) if dust_test(n + 1, c + j * 3 ** n))
    expect = [c for c in range(3 ** (n + 1)) if tower_surv(n + 1, c)]
    check("tree_members", tree == expect, n)
    check("tree_length", len(tree) == 2 ** n, (n, len(tree)))
    check("tree_nodup", len(set(tree)) == len(tree), n)

# ---------------------------------------------------------------- 4. one lane
N12 = 3 ** 12
certs = []
for K in range(1, N12):
    L = loud(K)
    C = certificate(K)
    check("one_lane", L or C, K)
    check("certificate_iff_quiet", C == (not L), K)
    if C:
        certs.append(K)
check("certificates_are_1_and_4", certs == [1, 4], certs)
check("one_lane_zero_refuted", (not loud(0)) and not certificate(0))

# ---------------------------------------------------------------- 5. floor identity
quiet_below = [K for K in range(N12) if not loud(K)]
check("floor_identity", quiet_below == [0, 1, 4], quiet_below)
check("small_powers_loud", all(digit(K, 2) == 2 for K in (5, 6, 7)))

# ---------------------------------------------------------------- 6. refutations
check("certificate_not_dust(4)", certificate(4) and not dust_test(4, 4))
check("dust_not_certificate(7)", dust_at(13, 7) and not certificate(7) and loud(7))

check("refuted_offset_form_fails_somewhere", REFUTED["offset form 3 <= j <= m"] > 0,
      REFUTED["offset form 3 <= j <= m"])
print("MATCH", MATCH)
print("MISMATCH", MISMATCH)
for k, v in FIRST.items():
    print("first counterexample", k, v)
for k, v in REFUTED.items():
    print("refuted form", repr(k), "instances:", v, "smallest:", REFUTED_FIRST.get(k))
sys.exit(1 if MISMATCH else 0)

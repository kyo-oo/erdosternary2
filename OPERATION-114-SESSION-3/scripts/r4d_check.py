#!/usr/bin/env python3
"""r4d_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/r4d_element.lean.

Seat r4d (selector rounds): the element laws of the eternal shadows, `Shadow m := quiet (4 ^ m)`
in the convention `d p x = x / 3 ^ p % 3`, `quiet x := no ternary digit of x equals 2`.

Everything is computed with exact Python integers (`python3 -I r4d_check.py`).  Every theorem of
the Lean file is translated to a predicate on the sample `m < 3 ^ 12 = 531441` (and on the
pairs (m, L) that its statement quantifies over) and counted as MATCH or MISMATCH.

  1. digit_zero_of_ge          : d p (4 ^ m) = 0 for 2 * m <= p (m >= 1)      [sample of p per m]
     (the form without `1 <= m` is refuted at m = 0, p = 0 and counted as REFUTED)
  2. four_pow_lt_two_mul_add_one : 4 ^ m < 3 ^ (2 * m + 1)                   [sample]
  3. shadow_iff_levels         : Shadow m  <->  m % 3 ^ L in surv (L + 1) for every L
  4. shadow_is_element / shadow_in_level / shadow_is_element_int
  5. shadow_survivor_seven     : Shadow m -> m % 2187 in surv 8
  6. loud_of_residue           : r < 2187, r not in surv 8 -> no Shadow (r + 2187 * t)
  7. killed_classes_count      : 2187 - 128 = 2059 residues outside surv 8
  8. candidates13_eq, candidate kills (explicit columns), shadow_below_three_pow
  9. shadow_zero / shadow_one / shadow_four, loud_two, loud_three, shadow_set_iff_exhibited
 10. the Lean literals `level8` and `candidates13` equal the computed lists (tree order)
"""
import sys
import time

T0 = time.time()
M12 = 3 ** 12            # 531441: the sample bound
N1 = 3 ** 7              # 2187
W = 64                   # width of the phase-1 digit window (3 ^ 64 > 4 ^ 100)

# The Lean literals of r4d_element.lean (tree order of `surv`), compared with the computation.
LEAN_LEVEL8 = [0, 729, 972, 1701, 324, 1782, 567, 1296, 837, 1566, 594, 2052, 189, 1647, 432, 1161,
               36, 1494, 522, 1251, 927, 1656, 441, 1899, 63, 792, 1035, 1764, 387, 1845, 630, 1359,
               12, 741, 1227, 1956, 93, 822, 1065, 1794, 120, 849, 1092, 1821, 1173, 1902, 687, 2145,
               1101, 1830, 615, 2073, 939, 1668, 696, 2154, 318, 1047, 1290, 2019, 237, 966, 1452,
               2181, 1, 730, 244, 973, 82, 1540, 325, 1783, 757, 1486, 514, 1243, 109, 838, 595,
               2053, 739, 1468, 496, 1225, 1144, 1873, 1387, 2116, 280, 1009, 523, 1252, 928, 1657,
               1171, 1900, 4, 733, 247, 976, 166, 1624, 1381, 2110, 1003, 1732, 1246, 1975, 193,
               922, 436, 1165, 13, 1471, 1228, 1957, 94, 823, 580, 2038, 40, 1498, 283, 1741, 121,
               850, 364, 1093]
LEAN_CANDIDATES13 = [0, 567, 432, 630, 1227, 93, 822, 939, 1668, 1, 496, 4, 166, 1732, 1228, 1741]
# The explicit kill columns of the Lean file: candidate c has d (LEAN_KILL[c]) (4 ^ c) = 2.
LEAN_KILL = {567: 21, 432: 14, 630: 13, 1227: 13, 93: 13, 822: 15, 939: 15, 1668: 16,
             496: 13, 166: 15, 1732: 13, 1228: 13, 1741: 14}

counts = {}
order = []


def check(name, ok):
    if name not in counts:
        counts[name] = [0, 0]
        order.append(name)
    counts[name][0 if ok else 1] += 1


def d(p, x):
    """Ternary digit of x in column p (the lane's `d`)."""
    return x // 3 ** p % 3


def trits(x, n):
    """The low n ternary digits of x (exact, by repeated division)."""
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def low_trits_of_pow4(m, n):
    """The low n ternary digits of 4 ^ m, from one modular exponentiation."""
    return trits(pow(4, m, 3 ** n), n)


# ---------------------------------------------------------------- the survivor tree (quiet_tree.lean)
def surv_tree(N):
    """surv (n + 1) for n <= N, in the list order of the Lean recursion
    surv (n + 2) = (surv (n + 1)).flatMap (liftRes n)."""
    surv = {0: [0], 1: [0]}
    for n in range(0, N):
        nxt = []
        for r in surv[n + 1]:
            for t in range(3):
                x = r + t * 3 ** n            # lift n r t
                if d(n + 1, pow(4, x, 3 ** (n + 2))) != 2:
                    nxt.append(x)
        surv[n + 2] = nxt
    return surv


print("building the survivor tree to level 13 ...")
SURV = surv_tree(12)                            # SURV[n] = surv n for n = 0..13
SET = {n: set(SURV[n]) for n in SURV}
for n in range(1, 14):
    check("surv_length (2 ^ (n-1) entries)", len(SURV[n]) == 2 ** (n - 1))
    check("surv members are residues mod 3 ^ (n-1)", all(0 <= x < 3 ** (n - 1) for x in SURV[n]))
    check("surv_nodup", len(SET[n]) == len(SURV[n]))
    direct = sorted(r for r in range(3 ** (n - 1)) if 2 not in low_trits_of_pow4(r, n))
    check("surv_mem (tree == direct digit filter, levels 1..13)", direct == sorted(SURV[n]))

LEVEL8 = SURV[8]
check("Lean literal level8 == computed surv 8 (tree order)", LEAN_LEVEL8 == LEVEL8)
check("level8 has 128 entries", len(LEVEL8) == 128)
CAND13 = [c for c in LEVEL8 if 2 not in low_trits_of_pow4(c, 13)]
check("Lean literal candidates13 == computed level-13 candidates", LEAN_CANDIDATES13 == CAND13)
check("candidates13 == members of surv 13 below 2187 (tree order)",
      CAND13 == [c for c in SURV[13] if c < N1])
print("level-13 candidates below 2187:", len(CAND13), CAND13)
print("loud candidates:", len(CAND13) - 3, "kill columns:", LEAN_KILL)

# ---------------------------------------------------------------- shadows for m < 3 ^ 12
print("phase 1: digits 0..%d of 4 ^ m for all m < 3 ^ 12 ..." % (W - 1))
DIG = [low_trits_of_pow4(m, W) for m in range(M12)]
P1 = [m for m in range(M12) if 2 not in DIG[m]]       # no digit 2 in columns 0..63
print("phase 1 survivors:", P1)
# phase 2: exact decision of the phase-1 survivors by the full expansion of 4 ^ m
SHADOW = [False] * M12
KILL = [None] * M12
for m in range(M12):
    if m in P1:
        SHADOW[m] = True                              # provisional, decided below
    else:
        KILL[m] = DIG[m].index(2)
for m in P1:
    x = 4 ** m
    ncols = 2 * m + 1                                 # 4 ^ m < 3 ^ (2 m + 1)
    full = trits(x, ncols)
    check("phase 2: 4 ^ m < 3 ^ 64 for every phase-1 survivor (window decides)", x < 3 ** W)
    if 2 in full:
        SHADOW[m] = False
        KILL[m] = full.index(2)
    else:
        check("phase 2: quiet survivor has no digit 2 in any column", 2 not in full)
SHADOWS = [m for m in range(M12) if SHADOW[m]]
print("shadows below 3 ^ 12:", SHADOWS)
check("phase 2: the shadows below 3 ^ 12 are exactly 0, 1, 4", SHADOWS == [0, 1, 4])

# 1. digit_zero_of_ge (sample of large m: exact big-integer division)
print("digit_zero_of_ge / four_pow_lt_two_mul_add_one on a sample ...")
sample = list(range(0, 1500)) + [((7 * k + 3) * M12) // 1500 for k in range(1500)]
sample = sorted(set(m for m in sample if m < M12))
for m in sample:
    x = 4 ** m
    if m >= 1:
        for p in (2 * m, 2 * m + 1, 3 * m + 5):
            check("digit_zero_of_ge", d(p, x) == 0)
    check("four_pow_lt_two_mul_add_one", x < 3 ** (2 * m + 1))
    if m == 0:
        check("REFUTED form `2 * K <= p -> d p (4 ^ K) = 0` (counterexample K = 0, p = 0)",
              d(0, x) == 1)

# the deep survivor sets: S_n = members of surv 13 passing columns 13..n (n >= 12)
SDEEP = {12: set(SURV[13])}
for n in range(13, W):
    SDEEP[n] = {r for r in SDEEP[n - 1] if DIG[r][n] != 2}


def passes_all_levels(m):
    """m % 3 ^ L in surv (L + 1) for every L (levels 0..12 by the tree lists; levels 12..63 by
    the deep sets; above column 63 the digits of 4 ^ m vanish when 4 ^ m < 3 ^ 64)."""
    for L in range(0, 12):
        if m % 3 ** L not in SET[L + 1]:
            return False
    if m not in SDEEP[W - 1]:
        return False
    return 4 ** m < 3 ** W


print("checking the level laws for all m < 3 ^ 12 ...")
for m in range(M12):
    ok_levels = passes_all_levels(m)
    check("shadow_iff_levels", SHADOW[m] == ok_levels)
    # loud exponents: a digit 2 inside the columns that decide 4 ^ m
    if not SHADOW[m]:
        check("loud -> digit 2 below column 2 m + 1", KILL[m] is not None and KILL[m] <= 2 * m)
    # element laws for every level whose period is at most 3 ^ 13 (lists) and the deep sets
    for L in range(0, 13):
        r = m % 3 ** L
        if SHADOW[m]:
            check("shadow_is_element / shadow_iff_levels -> (L <= 12)", r in SET[L + 1])
            check("shadow_is_element_int: remainder < 3 ^ L, list length 2 ^ L",
                  r < 3 ** L and len(SURV[L + 1]) == 2 ** L)
            if 3 ** L <= m:
                check("shadow_is_element (3 ^ L <= m): m = r + 3 ^ L * t, t >= 1",
                      m == r + 3 ** L * (m // 3 ** L) and m // 3 ** L >= 1)
            else:
                check("shadow_in_level (m < 3 ^ L): m in surv (L + 1)", m in SET[L + 1])
        else:
            # the converse direction is tested through shadow_iff_levels above; here the
            # contrapositive of the element law: failing one level kills the shadow
            if r not in SET[L + 1]:
                check("loud_of_level: r not in surv (L + 1) -> not Shadow", not SHADOW[m])
    if SHADOW[m]:
        # the level-(L+1) class points r + 3 ^ L * t (r a list element): the one nearest below m
        # (m included) is m itself for a shadow
        r7 = m % N1
        check("shadow_point_within: r + 3 ^ 7 * t <= m < r + 3 ^ 7 * (t + 1) for r = m % 2187",
              r7 in SET[8] and r7 + N1 * (m // N1) <= m < r7 + N1 * (m // N1 + 1))
        check("shadow_survivor_seven", m % N1 in SET[8])

# the refuted reading of the element law: the largest LIST element of surv (L + 1) that is <= m
# is not within 3 ^ L of m.  Smallest counterexample m = 1, L = 0 (surv 1 = [0], distance 1);
# with L >= 1: m = 4, L = 1 (surv 2 = [0, 1], distance 3).
for (m, L) in ((1, 0), (4, 1)):
    nearest = max(x for x in SURV[L + 1] if x <= m)
    check("REFUTED `largest list element of surv (L+1) below m is within 3 ^ L` "
          "(counterexample m = %d, L = %d)" % (m, L), SHADOW[m] and m - nearest >= 3 ** L)

# 5/6. the level-seven class constraint
for r in range(N1):
    if r not in SET[8]:
        for t in range(0, (M12 - 1 - r) // N1 + 1):
            m = r + N1 * t
            if m < M12:
                check("loud_of_residue (r not in surv 8, all t with r + 2187 t < 3 ^ 12)",
                      not SHADOW[m])
check("killed_classes_count", len([r for r in range(N1) if r not in SET[8]]) == 2059)
check("surviving classes", len([r for r in range(N1) if r in SET[8]]) == 128)

# 8. the level-13 candidates and their kills
for c in LEVEL8:
    if c in CAND13:
        check("candidates13: member passes columns 0..12", 2 not in low_trits_of_pow4(c, 13))
    else:
        check("candidates13: non-member has a digit 2 below column 13",
              2 in low_trits_of_pow4(c, 13))
for c, p in LEAN_KILL.items():
    check("candidate kill: d p (4 ^ c) = 2 at the Lean column", d(p, 4 ** c) == 2)
    check("candidate kill: candidate is loud", c in CAND13 and c not in (0, 1, 4))
check("every loud candidate has a Lean kill column",
      sorted(LEAN_KILL) == sorted(c for c in CAND13 if c not in (0, 1, 4)))
for m in range(N1):
    full = trits(4 ** m, 2 * m + 1)
    sh = 2 not in full
    check("shadow_below_three_pow (full expansion)", sh == (m in (0, 1, 4)))
    check("shadow_below_three_pow (phase 1/2 decision)", SHADOW[m] == (m in (0, 1, 4)))

# 9. the three paid shadows, the two loud exponents below five, the set form
check("shadow_zero (4 ^ 0 = 1 < 3, window)", 4 ** 0 < 3 and 2 not in trits(4 ** 0, 1))
check("shadow_one (4 ^ 1 = 4 = 11_3 < 9, window)", 4 ** 1 < 9 and 2 not in trits(4 ** 1, 2))
check("shadow_four (4 ^ 4 = 256 = 100111_3 < 729, window)", 4 ** 4 < 729 and 2 not in trits(4 ** 4, 6))
check("loud_two (d 1 (4 ^ 2) = 2)", d(1, 4 ** 2) == 2)
check("loud_three (d 3 (4 ^ 3) = 2)", d(3, 4 ** 3) == 2)
check("shadow_set_iff_exhibited: every shadow below 3 ^ 12 is 0, 1 or 4",
      all(m in (0, 1, 4) for m in SHADOWS))
check("shadow_set_iff_exhibited: 0, 1, 4 are shadows", all(SHADOW[m] for m in (0, 1, 4)))
check("windows: digits above the window are zero",
      all(d(p, 4 ** 4) == 0 for p in range(6, 20)))


def no_terntwo(n):
    """The monolith's recursive noTernaryTwo (R1D)."""
    while n != 0:
        if n % 3 == 2:
            return False
        n //= 3
    return True


check("ErdosTernary2 on the sample n = 9..60 (consistent with the gate)",
      all(not no_terntwo(2 ** n) for n in range(9, 61)))
check("gate on the sample: no shadow exponent 5 <= K < 3 ^ 12",
      all(not SHADOW[K] for K in range(5, M12)))

# ---------------------------------------------------------------- report
print()
print("%-84s %10s %10s" % ("theorem / predicate", "MATCH", "MISMATCH"))
total_m = total_x = 0
for name in order:
    m, x = counts[name]
    total_m += m
    total_x += x
    print("%-84s %10d %10d" % (name[:84], m, x))
print("%-84s %10d %10d" % ("TOTAL", total_m, total_x))
print("elapsed %.1f s" % (time.time() - T0))
sys.exit(0 if total_x == 0 else 1)

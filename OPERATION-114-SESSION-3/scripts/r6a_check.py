#!/usr/bin/env python3
"""r6a_check.py -- exact-arithmetic cross-check of r6a_selector.lean (namespace R6A).

Every object of the Lean file is re-implemented here with Python integers and tested on all
exponents 5 <= m < LIM (the anchor statements on all 0 <= m < LIM).  The output is a MATCH /
MISMATCH count per statement.

Digit convention: d p x = x / 3^p % 3 (LSB-indexed).
  v3 n            : the 3-adic valuation (v3 0 = 0), implemented directly;
  e s             : (4^(3^s) - 1) / 3^(s+1) (spine.lean `e`), read modulo 3^i by modular exponentiation;
  deg c           : 0, 1, 5 for c = 0, 1, anything else (the monolith's `deg`);
  CoveredAnchor m c k j : m = c + 3^k j, c in {0, 1, 4}, k = v3 (m - c), deg c <= k, j % 3 != 0;
  ClassKernelCase m : m % 2187 is not in the level-8 table `level8` of R4D;
  Thin s m' u     : for every i >= 1, with X = 2 * u * e (i - 1):
                      s = 1 : 3^i | X + m'    (m' is ADDED)
                      s = 0 : X = m' [MOD 3^i] (m' is SUBTRACTED: 3^i | X - m' in Z).
                    The universal quantifier over i is checked up to DEPTH levels: a pair is reported
                    as thin when no level <= DEPTH refutes it (the levels are nested, so a refutation
                    at any level is final; passing DEPTH levels is necessary, not sufficient).
  SixRider / PinnedRider : the monolith's integer riders {+1, +7, -5, +5} resp. {-7, -1} as
                    (sign, magnitude): +a is (0, a), -a is (1, a).
"""
import sys

LIM = 20000
DEPTH = 24

LEVEL8 = [0, 729, 972, 1701, 324, 1782, 567, 1296, 837, 1566, 594, 2052, 189, 1647, 432, 1161,
          36, 1494, 522, 1251, 927, 1656, 441, 1899, 63, 792, 1035, 1764, 387, 1845, 630, 1359,
          12, 741, 1227, 1956, 93, 822, 1065, 1794, 120, 849, 1092, 1821, 1173, 1902, 687, 2145,
          1101, 1830, 615, 2073, 939, 1668, 696, 2154, 318, 1047, 1290, 2019, 237, 966, 1452,
          2181, 1, 730, 244, 973, 82, 1540, 325, 1783, 757, 1486, 514, 1243, 109, 838, 595,
          2053, 739, 1468, 496, 1225, 1144, 1873, 1387, 2116, 280, 1009, 523, 1252, 928, 1657,
          1171, 1900, 4, 733, 247, 976, 166, 1624, 1381, 2110, 1003, 1732, 1246, 1975, 193,
          922, 436, 1165, 13, 1471, 1228, 1957, 94, 823, 580, 2038, 40, 1498, 283, 1741, 121,
          850, 364, 1093]
LEVEL8SET = set(LEVEL8)
SIX_RIDERS = [(0, 1), (0, 7), (1, 5), (0, 5)]
PINNED_RIDERS = [(1, 7), (1, 1)]


def v3(n):
    v = 0
    while n > 0 and n % 3 == 0:
        n //= 3
        v += 1
    return v


def e_mod(i):
    """e (i - 1) mod 3 ^ i (exact)."""
    m2 = 3 ** (2 * i)
    x = pow(4, 3 ** (i - 1), m2)
    return ((x - 1) % m2) // 3 ** i


EMOD = [None] + [e_mod(i) for i in range(1, DEPTH + 1)]


def deg(c):
    return 0 if c == 0 else (1 if c == 1 else 5)


def digits(x, n):
    """The n low ternary digits of x (n <= the number of digits of x)."""
    if n <= 256:
        return [(x // 3 ** p) % 3 for p in range(n)]
    hi = n // 2
    q, r = divmod(x, 3 ** hi)
    return digits(r, hi) + digits(q, n - hi)


def shadow_full(m):
    """R4D.Shadow m: no ternary digit of 4 ^ m equals 2 (4 ^ m < 3 ^ (2 m + 1))."""
    return 2 not in digits(4 ** m, 2 * m + 1)


def covered_anchor(m, c, k, j):
    return (m == c + 3 ** k * j and c in (0, 1, 4) and k == v3(max(0, m - c))
            and deg(c) <= k and j % 3 != 0)


def reps(m):
    """All covered representations of m (at most one per anchor c)."""
    out = []
    for c in (0, 1, 4):
        if c > m:
            continue
        k = v3(m - c)
        j = (m - c) // 3 ** k
        if deg(c) <= k:
            out.append((c, k, j))
    return out


def anchor_of(m):
    if deg(4) <= v3(max(0, m - 4)):
        return 4
    if deg(1) <= v3(max(0, m - 1)):
        return 1
    return 0


def class_kernel_case(m):
    return (m % 2187) not in LEVEL8SET


def thin_upto(s, mp, u):
    """Number of consecutive levels i >= 1 on which the rider congruence of `Thin s mp u` holds."""
    for i in range(1, DEPTH + 1):
        m3 = 3 ** i
        t = (2 * u * EMOD[i]) % m3
        ok = ((t + mp) % m3 == 0) if s == 1 else (t == mp % m3)
        if not ok:
            return i - 1
    return DEPTH


def thin(s, mp, u):
    return thin_upto(s, mp, u) == DEPTH


def six_case(m, thinpred=thin):
    return (not class_kernel_case(m)) and any(
        (s, mp) in SIX_RIDERS and thinpred(s, mp, j * 4 ** c)
        for (c, k, j) in reps(m) for (s, mp) in SIX_RIDERS)


def stair_case(m, thinpred=thin):
    return ((not class_kernel_case(m)) and (not six_case(m, thinpred)) and any(
        thinpred(s, mp, j * 4 ** c) for (c, k, j) in reps(m) for (s, mp) in PINNED_RIDERS))


def ustar_case(m, thinpred=thin):
    return ((not class_kernel_case(m)) and (not six_case(m, thinpred))
            and (not stair_case(m, thinpred)))


def thin_two_levels(s, mp, u):
    """A RELAXED thinness oracle (passes at least 2 levels): it over-fills cases (b) and (c), so
    that the partition `selector_exactly_one` is exercised on all four arms."""
    return thin_upto(s, mp, u) >= 2


class Counter:
    def __init__(self, name):
        self.name = name
        self.match = 0
        self.mismatch = 0
        self.first = []

    def check(self, cond, m):
        if cond:
            self.match += 1
        else:
            self.mismatch += 1
            if len(self.first) < 5:
                self.first.append(m)

    def report(self):
        line = f"{self.name}: MATCH {self.match} MISMATCH {self.mismatch}"
        if self.first:
            line += f"  (first mismatches {self.first})"
        print(line)


def main():
    print(f"range 5 <= m < {LIM}; Thin checked to depth {DEPTH} (3^{DEPTH} = {3 ** DEPTH})")
    c_deg = Counter("deg_receipts")
    c_c0 = Counter("anchor_c0_universal (1 <= m < LIM)")
    c_c0_zero = Counter("anchor_c0_universal at m = 0 (expected: not covered, j = 0)")
    c_exists = Counter("anchor_covered_exists")
    c_spec = Counter("anchorOf_spec")
    c_seam = Counter("seam_fallback (m % 9 = 4, v3 (m - 4) < 5)")
    c_kernel = Counter("kernel_case_dead / kernel_fire_row (ClassKernelCase m)")
    c_ontable = Counter("on-table classes: columns 0..7 of 4^m free of 2")
    c_window = Counter("window law: columns 0..7 of 4^m = columns of 4^(m % 2187)")
    c_partition = Counter("selector_exactly_one")
    c_partition_relaxed = Counter("selector_exactly_one with the relaxed thinness oracle (>= 2 levels)")
    c_socket = Counter("ustar_socket on the covered representations of m (no clean stream, all columns)")
    c_clean = Counter("UstarClean c k j <-> Shadow (c + 3^k j) (all columns)")
    case_count = {"(a) class kernel": 0, "(b) six exclusion": 0, "(c) parity staircase": 0, "(d) u*-stratum": 0}
    case_count_relaxed = {"(a) class kernel": 0, "(b) six exclusion": 0, "(c) parity staircase": 0, "(d) u*-stratum": 0}
    shadows = []
    seam_count = 0
    for m in range(LIM):
        # anchor statements on every m < LIM
        if deg(0) == 0 and deg(1) == 1 and deg(4) == 5:
            c_deg.match += 1
        else:
            c_deg.mismatch += 1
        cov0 = covered_anchor(m, 0, v3(m), m // 3 ** v3(m))
        if m >= 1:
            c_c0.check(cov0, m)
        else:
            c_c0_zero.check(not cov0, m)
        if m >= 5:
            c_exists.check(len(reps(m)) >= 1, m)
            a = anchor_of(m)
            c_spec.check(a in (0, 1, 4) and covered_anchor(m, a, v3(m - a), (m - a) // 3 ** v3(m - a)), m)
            if m % 9 == 4 and v3(m - 4) < deg(4):
                seam_count += 1
                c_seam.check(a == 1 and covered_anchor(m, 1, v3(m - 1), (m - 1) // 3 ** v3(m - 1)), m)
            # the kernel arm
            w = digits(pow(4, m, 3 ** 8), 8)
            wr = digits(pow(4, m % 2187, 3 ** 8), 8)
            c_window.check(w == wr, m)
            kc = class_kernel_case(m)
            p = w.index(2) if 2 in w else None
            if kc:
                c_kernel.check(p is not None and 1 <= p <= 7 and all(w[q] != 2 for q in range(p)), m)
            else:
                c_ontable.check(p is None, m)
                is_shadow = shadow_full(m)
            # the partition
            cases = [kc, six_case(m), stair_case(m), ustar_case(m)]
            c_partition.check(sum(1 for b in cases if b) == 1, m)
            for name, b in zip(case_count, cases):
                if b:
                    case_count[name] += 1
            # the partition with the relaxed thinness oracle (all four arms populated)
            cases_r = [kc, six_case(m, thin_two_levels), stair_case(m, thin_two_levels),
                       ustar_case(m, thin_two_levels)]
            c_partition_relaxed.check(sum(1 for b in cases_r if b) == 1, m)
            for name, b in zip(case_count_relaxed, cases_r):
                if b:
                    case_count_relaxed[name] += 1
            # the socket on the covered representations of m
            if kc:
                # a digit 2 in a column <= 7: the stream is not clean, on every covered representation
                for _ in reps(m):
                    c_socket.check(p is not None, m)
            else:
                for (c, k, j) in reps(m):
                    clean = shadow_full(c + 3 ** k * j)  # UstarClean c k j (all columns)
                    c_clean.check(clean == is_shadow, m)
                    c_socket.check(not clean, m)
                if is_shadow:
                    shadows.append(m)
    for c in (c_deg, c_c0, c_c0_zero, c_exists, c_spec, c_seam, c_kernel, c_ontable, c_window,
              c_partition, c_partition_relaxed, c_clean, c_socket):
        c.report()
    print("seam instances:", seam_count)
    print("case counts among 5 <= m < LIM:", case_count)
    print("case counts among 5 <= m < LIM with the relaxed thinness oracle:", case_count_relaxed)
    print("shadows (R4D.Shadow m) found among 5 <= m < LIM:", shadows)
    # information on the riders: the thin cores found, by rider
    found = {}
    for m in range(5, LIM):
        for (c, k, j) in reps(m):
            for (s, mp) in SIX_RIDERS + PINNED_RIDERS:
                lv = thin_upto(s, mp, j * 4 ** c)
                if lv >= 2:
                    found.setdefault((s, mp), []).append((lv, m, c, k, j))
    for r in SIX_RIDERS + PINNED_RIDERS:
        lst = found.get(r, [])
        best = max([lv for lv, *_ in lst], default=None)
        print(f"rider (s, m') = {r}: covered cores passing >= 2 levels: {len(lst)}; deepest level passed: {best}")
    # the unique 3-adic solution of each rider congruence, level by level (it is a natural number
    # only if its ternary expansion terminates; a covered core u < 4 ^ 4 * LIM is a natural number)
    for r in SIX_RIDERS + PINNED_RIDERS:
        sols = [0]
        for i in range(1, DEPTH + 1):
            m3 = 3 ** i
            sols = [v for u in sols for v in (u, u + 3 ** (i - 1), u + 2 * 3 ** (i - 1))
                    if thin_upto(r[0], r[1], v) >= i]
        print(f"rider (s, m') = {r}: solutions modulo 3^{DEPTH}: {sols}; "
              f"a covered core of this range is among them: {[v for v in sols if v < 256 * LIM]}")
    # the refuted readings of the thin lock, at level i = 1 with (s, m', u) = (0, 1, 0):
    # 2 u e 0 = 0; the stated form 3 | 2 u e 0 + 0 * m' and the truncated form 3 | (0 - 1) in N both
    # hold (3 | 0), the intended reading 3 | 0 - 1 in Z does not; the Lean definition `Thin 0 1 0`
    # is refuted at level 1 (thin_upto returns 0).
    x = 2 * 0 * EMOD[1]                                           # 2 * u * e 0
    stated = (x + 0 * 1) % 3 == 0                                 # 3 | 2 u e 0 + s * m' with s = 0
    truncated = max(0, x - 1) % 3 == 0                            # 3 | (2 u e 0 - m') in N (truncated)
    intended = (x - 1) % 3 == 0                                   # 3 | 2 u e 0 - m' in Z (Python floor mod)
    print(f"refuted thin readings at (s, m', u) = (0, 1, 0), level 1: stated form holds: {stated}; "
          f"truncated form holds: {truncated}; intended reading holds: {intended}; "
          f"R6A.Thin 0 1 0 levels passed: {thin_upto(0, 1, 0)}")
    total_mismatch = sum(c.mismatch for c in (c_deg, c_c0, c_c0_zero, c_exists, c_spec, c_seam, c_kernel,
                                              c_ontable, c_window, c_partition, c_partition_relaxed,
                                              c_clean, c_socket))
    print("TOTAL MISMATCH", total_mismatch)
    return 0 if total_mismatch == 0 else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""r10a_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA10a_climb.lean.

Seat r10a (selector round 10, seat a): the third-wave climb of the monolith
(`GSTInfiniteFourPowerNavigation.four_power_happy_climb`) in core Lean.

Every theorem of the Lean file is translated to exact integer arithmetic and tested
on every exponent K < 3 ^ 12 = 531441 (and, for the laws about arbitrary numbers, on a
sample of arbitrary numbers).  The window of columns is 0..B with B = 96; the largest
first Happy column of any 4 ^ K with K < 3 ^ 12 is 81 (K = 181406), so the window sees
the first Happy column of every exponent of the range.

Digit convention of the lane: d p x = x / 3 ^ p % 3 (LSB-indexed).
  carry4 N p = (4 * (N % 3 ^ p)) / 3 ^ p          the carry of 4 * N at column p
  HappyCell C d : d = 2 and (C = 0 or C = 3)
  Climb        : every K >= 8 owns a column p >= 3 with HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K))

Checks (each prints MATCH / MISMATCH counts):
  1. carry4_le, carry4_lt_four, carry4_zero                          (all K < 3 ^ 12, p <= B)
  2. carry4_succ : the transducer step c (p+1) = (c p + 4 d p N) / 3  (all K < 3 ^ 12, p < B)
  3. digit_mul_four_carry : d p (4 N) = (d p N + carry4 N p) % 3       (all K < 3 ^ 12, p < B)
  4. carry4_of_quiet_prefix, carry4_succ_of_quiet (carry = d (p-1) N)  (all K < 3 ^ 12)
  5. carry4_eq_zero_iff, carry4_eq_three_iff, happy_iff_shared_digit  (all K < 3 ^ 12)
  6. happy_cell_two_iff (the digit pattern of a Happy cell)            (all K < 3 ^ 12)
  7. first_two_carry / first_two_happy_iff (the carry at the first 2)  (all K < 3 ^ 12)
  8. the Happy column of 4 ^ K for every 8 <= K < 3 ^ 12 (the climb on the range),
     the distribution of the first Happy column relative to the first digit-2 column,
     and how often the first digit-2 column is Happy
  9. climb_of_lowest_two (lowest nonzero ternary digit 2 at column >= 2)
 10. the laws of 2..7 on arbitrary numbers (sample of 20000 numbers below 3 ^ 40)
 11. the small receipts: K = 5, 6, 7 (loud, no Happy cell at a column >= 3)
 12. the refuted forms, with their smallest counterexamples
"""

import random
import sys
from collections import Counter

LIM = 3 ** 12          # all exponents K < 3 ^ 12
B = 96                 # window of columns 0..B
MOD = 3 ** (B + 1)
POW3 = [3 ** p for p in range(B + 3)]

match = Counter()
mismatch = Counter()
first_mismatch = {}
refuted = Counter()          # counterexamples to the refuted forms
smallest_refuted = {}


def refute(name, holds, witness):
    """`holds` is the truth value of a form claimed to be false; a false value is a counterexample."""
    if not holds:
        refuted[name] += 1
        if name not in smallest_refuted or witness < smallest_refuted[name]:
            smallest_refuted[name] = witness


def record(name, ok, info=None):
    if ok:
        match[name] += 1
    else:
        mismatch[name] += 1
        if name not in first_mismatch:
            first_mismatch[name] = info


def carry4(N, p):
    return (4 * (N % POW3[p])) // POW3[p]


def digits_of_window(N, n):
    """digits d 0 .. d n of N (N < 3 ^ (n + 1))"""
    out = []
    M = N
    for _ in range(n + 1):
        out.append(M % 3)
        M //= 3
    return out


def carries(dg):
    """schoolbook carry of 4 * N: c 0 = 0, c (p+1) = (4 a p + c p) // 3"""
    c = 0
    out = []
    for a in dg:
        out.append(c)
        c = (4 * a + c) // 3
    return out


def happy(dg, cs, p):
    return dg[p] == 2 and cs[p] in (0, 3)


def window(K):
    N = pow(4, K, MOD)
    dg = digits_of_window(N, B)
    cs = carries(dg)
    return N, dg, cs


# ------------------------------------------------------------------ 1..7 on powers of 4
first_two_happy = 0
gap_hist = Counter()
max_first_happy = 0
max_first_happy_K = None
carry_first_two = Counter()
no_happy = []
cnt_K = 0
for K in range(LIM):
    N, dg, cs = window(K)
    cnt_K += 1
    # exact prefix values M p = N % 3 ^ p, incrementally
    M = 0
    for p in range(B + 1):
        c_exact = (4 * M) // POW3[p]
        record("1 carry4_lt_four", c_exact < 4, (K, p))
        record("1 carry4_le", c_exact <= 3, (K, p))
        record("1 carry4 = transducer", c_exact == cs[p], (K, p))
        if p == 0:
            record("1 carry4_zero", c_exact == 0, (K, p))
        else:
            record("2 carry4_succ", cs[p] == (cs[p - 1] + 4 * dg[p - 1]) // 3, (K, p))
            record("5 carry4_eq_zero_iff", (c_exact == 0) == (4 * M < POW3[p]), (K, p))
            record("5 carry4_eq_three_iff", (c_exact == 3) == (3 * POW3[p] <= 4 * M), (K, p))
        # quiet prefix law
        quiet_prefix = all(dg[q] != 2 for q in range(p))
        if quiet_prefix:
            record("4 carry4_of_quiet_prefix", c_exact <= 1, (K, p))
            if p >= 1:
                record("4 carry4 = d (p-1) on quiet prefix", c_exact == dg[p - 1], (K, p))
        if p < B:
            # digit of 4 N at column p from 4 N mod 3 ^ (p+1) = (4 N) mod 3 ^ (p+1)
            d4 = (4 * N) // POW3[p] % 3
            record("3 digit_mul_four_carry", d4 == (dg[p] + c_exact) % 3, (K, p))
            record("5 happy_iff_shared_digit", happy(dg, cs, p) == (dg[p] == 2 and d4 == 2), (K, p))
        if p >= 2:
            i = p - 2
            if dg[p] == 2:
                lhs = happy(dg, cs, p)
                rhs = not (dg[p - 1] == 1 or (dg[p - 1] == 0 and dg[p - 2] == 2))
                record("6 happy_cell_two_iff", lhs == rhs, (K, p))
        M += dg[p] * POW3[p]
    # first digit-2 column
    q = next((p for p, a in enumerate(dg) if a == 2), None)
    if q is not None:
        carry_first_two[(q, cs[q])] += 1
        record("7 first_two_carry", cs[q] in (0, 1), (K, q))
        if cs[q] == 1:
            record("7 carry 3 after a non-Happy first 2", cs[q + 1] == 3, (K, q))
        hq = happy(dg, cs, q)
        record("7 first_two_happy_iff", hq == (4 * (N % POW3[q]) < POW3[q]), (K, q))
        if hq:
            first_two_happy += 1
    # the climb on the range
    if K >= 8:
        fh = next((p for p in range(3, B + 1) if happy(dg, cs, p)), None)
        record("8 climb on the range (K >= 8 has a Happy column >= 3)", fh is not None, K)
        if fh is None:
            no_happy.append(K)
        else:
            gap_hist[fh - q] += 1
            if fh > max_first_happy:
                max_first_happy, max_first_happy_K = fh, K
        record("8 EvenLoud -> loud (trivial)", q is not None, K)
    # climb_of_lowest_two
    j = 0
    while K != 0 and K % POW3[j + 1] == 0:
        j += 1
    low = (K % POW3[j + 1]) // POW3[j]
    if low == 2 and j >= 2:
        record("9 climb_of_lowest_two (digit 2 at j+1)", dg[j + 1] == 2, (K, j))
        record("9 climb_of_lowest_two (carry 0 at j+1)", cs[j + 1] == 0, (K, j))
        record("9 climb_of_lowest_two (Happy at j+1)", happy(dg, cs, j + 1), (K, j))

print(f"exponents checked: 0 <= K < 3 ^ 12 = {LIM} ({cnt_K}), window 0..{B}")
print(f"first digit-2 column is Happy: {first_two_happy} of {cnt_K} "
      f"({100.0 * first_two_happy / cnt_K:.2f} %)")
print("carry at the first digit-2 column:", sorted(Counter(c for (_, c) in carry_first_two.elements()).items()))
print("first Happy column minus first digit-2 column (K >= 8): "
      + ", ".join(f"{g}:{n}" for g, n in sorted(gap_hist.items())))
print(f"largest first Happy column below 3 ^ 12: {max_first_happy} (K = {max_first_happy_K})")
print(f"exponents 8 <= K < 3 ^ 12 without a Happy column <= {B}: {no_happy}")

# ------------------------------------------------------------------ 10. arbitrary numbers
random.seed(11410)
sample = [random.randrange(3 ** 40) for _ in range(20000)] + list(range(200))
for N in sample:
    dg = digits_of_window(N % MOD, B)
    cs = carries(dg)
    M = 0
    for p in range(B + 1):
        c_exact = (4 * M) // POW3[p]
        record("10 carry4 < 4", c_exact < 4, (N, p))
        record("10 carry4 = transducer", c_exact == cs[p], (N, p))
        if p < B:
            d4 = (4 * N) // POW3[p] % 3
            record("10 digit_mul_four_carry", d4 == (dg[p] + c_exact) % 3, (N, p))
            record("10 happy_iff_shared_digit", happy(dg, cs, p) == (dg[p] == 2 and d4 == 2), (N, p))
            # the form proposed in the task, refuted
            lhs = (4 * N) // POW3[p + 1] % 3
            rhs = (dg[p + 1] + dg[p] + (4 * (N % POW3[p + 1])) // POW3[p + 1]) % 3
            refute("d (p+1) (4 N) = (d (p+1) N + d p N + carry4 N (p+1)) % 3", lhs == rhs, (N, p))
        if p >= 2:
            quiet_prefix = all(dg[qq] != 2 for qq in range(p))
            if quiet_prefix:
                record("10 carry4_of_quiet_prefix", c_exact <= 1, (N, p))
            if dg[p] == 2:
                rhs = not (dg[p - 1] == 1 or (dg[p - 1] == 0 and dg[p - 2] == 2))
                record("10 happy_cell_two_iff", happy(dg, cs, p) == rhs, (N, p))
        if p == B:
            loud = any(a == 2 for a in dg)
            if loud:
                refute("loud N has a Happy cell (no hypothesis on N)", any(happy(dg, cs, r) for r in range(B + 1)), N)
        M += dg[p] * POW3[p]

# ------------------------------------------------------------------ 11. small receipts
def full(N):
    dg = []
    M = N
    while M:
        dg.append(M % 3)
        M //= 3
    return dg, carries(dg)

for K in (5, 6, 7):
    dg, cs = full(4 ** K)
    record("11 K = 5, 6, 7 loud (digit 2 at column 2)", dg[2] == 2, K)
    record("11 K = 5, 6, 7: no Happy cell at column >= 3",
           not any(happy(dg, cs, p) for p in range(3, len(dg))), K)
dg5, cs5 = full(4 ** 5)
record("11 4 ^ 5: Happy exactly at column 2", [p for p in range(len(dg5)) if happy(dg5, cs5, p)] == [2], 5)
dg6, cs6 = full(4 ** 6)
record("11 4 ^ 6: Happy exactly at column 2", [p for p in range(len(dg6)) if happy(dg6, cs6, p)] == [2], 6)
dg7, cs7 = full(4 ** 7)
record("11 4 ^ 7: no Happy cell at all", not any(happy(dg7, cs7, p) for p in range(len(dg7))), 7)
for K in range(8, 200):
    dg, cs = full(4 ** K)
    record("11 happy_first_two (8 <= K < 200): Happy column in 3..40",
           any(happy(dg, cs, p) for p in range(3, 41)), K)
for K in range(5, 200):
    dg, cs = full(4 ** K)
    refute("forall K, 5 <= K -> Happy column >= 3", any(happy(dg, cs, p) for p in range(3, len(dg))), K)

# ------------------------------------------------------------------ summary
print()
names = sorted(set(match) | set(mismatch))
total_m = total_x = 0
for name in names:
    total_m += match[name]
    total_x += mismatch[name]
    line = f"{name}: MATCH {match[name]} MISMATCH {mismatch[name]}"
    if name in first_mismatch:
        line += f"  (first mismatch at {first_mismatch[name]})"
    print(line)
print(f"TOTAL MATCH {total_m} MISMATCH {total_x}")
print()
print("refuted forms (counterexamples found on the sample):")
for name in sorted(refuted):
    print(f"  {name}: {refuted[name]} counterexamples, smallest {smallest_refuted[name]!r}")
sys.exit(1 if total_x else 0)

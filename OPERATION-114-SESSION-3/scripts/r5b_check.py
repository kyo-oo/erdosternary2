#!/usr/bin/env python3
"""r5b_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/r5b_order.lean.

Seat r5b (selector rounds): the order of 4 modulo 3 ^ (n + 1), the valuation ladder in exponent
form, the residue laws of the cascade unit e(s) and the lift step size, in the convention of the lane
`d p x = x / 3 ^ p % 3`, `e s = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)`, `v3` = the 3-adic valuation.

Everything is computed with exact Python integers (`python3 -I r5b_check.py`).  Every universal
theorem of the Lean file is translated to a predicate and counted as MATCH or MISMATCH on
  * all n ≤ 12 and random a, b, r, k < 3 ^ 14 (the exponents), with exact modular exponentiation;
  * all s ≤ 12 for the cascade unit e(s) (e 12 has 3 ^ 12 = 531441 as the exponent of 4);
  * the exact integers 4 ^ m - 1 for all 1 ≤ m ≤ 400 and the modular valuation for random m.
The forms refuted in the Lean file are checked as REFUTED (the counterexample must violate them).

  1. period:   four_pow_mod_period, four_pow_mod_period_mul, four_pow_mod_residue
  2. order:    four_pow_sub_one_not_dvd, four_pow_order, four_pow_congr_of_lt,
               four_pow_congr_iff, four_pow_eq_one_iff
  3. digits:   mod_eq_of_digits, digits_iff
  4. e:        e_one, e_two, e_mod_nine_step, e_mod_nine, e_mod_27_step, e_mod_27, e_congr,
               e_congr_27, e_mod_nine_iff, e_mod_27_iff
  5. ladder:   le_v3_of_dvd, v3_le_of_not_dvd, v3_of_dvd_not_dvd, four_pow_sub_one_pos,
               v3_four_pow_sub_one, three_pow_succ_dvd_iff, three_pow_dvd_iff
  6. digits:   e_digit_zero, e_digit_one, e_digit_two, e_low_digits_two, e_low_digits_one,
               e_low_digits_zero, e_digits_stable
  7. lift:     lift_low, lift_mod, odometer_e, odometer_e' (all n ≥ 0, including n = 0)
"""
import random
import sys
import time

T0 = time.time()
N14 = 3 ** 14
SMAX = 12                      # e(s) is computed exactly for s <= 12
random.seed(20261231)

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


def e(s):
    """The cascade unit e(s) = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1) (exact integer)."""
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


def v3(n):
    """The 3-adic valuation (v3 0 = 0 by convention, as in spine.lean)."""
    v = 0
    while n % 3 == 0 and n != 0:
        n //= 3
        v += 1
    return v


def v3_pow4_sub_one(m):
    """v3 (4 ^ m - 1) for m >= 1 without building 4 ^ m: the largest k with 4 ^ m ≡ 1 (mod 3 ^ k)."""
    k = 0
    while pow(4, m, 3 ** (k + 1)) == 1:
        k += 1
    return k


def digits_agree(x, y, n):
    """Columns 0..n of x and y agree."""
    return all(d(p, x) == d(p, y) for p in range(n + 1))


print("computing e(s) for s <= %d ..." % SMAX)
E = [e(s) for s in range(SMAX + 1)]
check("e_one : e 1 = 7", E[1] == 7)
check("e_two : e 2 = 9709", E[2] == 9709)
check("e is an exact integer: 3 ^ (s+1) * e s = 4 ^ (3 ^ s) - 1",
      all(3 ** (s + 1) * E[s] == 4 ** (3 ** s) - 1 for s in range(SMAX + 1)))

# ---------------------------------------------------------------- 0. small facts
for k in range(0, 21):
    check("three_pow_succ_gt_one : 1 < 3 ^ (k + 1)", 1 < 3 ** (k + 1))
    check("one_mod_three_pow : 1 % 3 ^ (k + 1) = 1", 1 % 3 ** (k + 1) == 1)
    if k >= 2:
        check("pow3_mod_nine (2 <= k)", 3 ** k % 9 == 0)
    if k >= 3:
        check("pow3_mod_27 (3 <= k)", 3 ** k % 27 == 0)
check("REFUTED pow3_mod_nine without 2 <= k (k = 1: 3 % 9 = 3)", 3 ** 1 % 9 == 3)
check("REFUTED pow3_mod_27 without 3 <= k (k = 2: 9 % 27 = 9)", 3 ** 2 % 27 == 9)
for n in range(1, 400):
    check("four_pow_gt_one (1 <= n)", 1 < 4 ** n)
check("REFUTED four_pow_gt_one without 1 <= n (n = 0: 4 ^ 0 = 1)", 4 ** 0 == 1)

# ---------------------------------------------------------------- 1-3. period, order, digits (n <= 12)
print("period / order / digits / lift for n <= 12 and random exponents < 3 ^ 14 ...")
for trial in range(4000):
    n = random.randint(0, 12)
    a = random.randrange(N14)
    b = random.randrange(N14)
    k = random.randrange(1000)
    M = 3 ** (n + 1)
    P = 3 ** n
    pa = pow(4, a, M)
    pb = pow(4, b, M)
    check("four_pow_mod_period", pow(4, a + P, M) == pa)
    check("four_pow_mod_period_mul", pow(4, a + P * k, M) == pa)
    check("four_pow_mod_residue", pa == pow(4, a % P, M))
    check("four_pow_congr_iff", (pa == pb) == (a % P == b % P))
    check("four_pow_eq_one_iff", (pa == 1 % M) == (a % P == 0))
    check("digits_iff", digits_agree(pa, pb, n) == (a % P == b % P))
    # order: every 0 < c < 3 ^ n is checked once per (trial, n) on a random c below 3 ^ n
    if n >= 1:
        c = random.randrange(1, P)
        pc = pow(4, c, M)
        check("four_pow_sub_one_not_dvd (0 < c < 3 ^ n)", (pow(4, c, 3 ** (n + 1)) - 1) % M != 0)
        check("four_pow_order (0 < c < 3 ^ n)", pc != 1 % M)
        x = random.randrange(P)
        y = random.randrange(P)
        check("four_pow_congr_of_lt (x, y < 3 ^ n; congruent -> equal)",
              pow(4, x, M) != pow(4, y, M) or x == y)
    # digits determine the residue (mod_eq_of_digits), on arbitrary numbers
    x = random.randrange(N14 ** 2)
    t = random.randrange(1000)
    y = x % M + t * M
    check("mod_eq_of_digits (digits 0..n agree -> x % 3 ^ (n + 1) = y % 3 ^ (n + 1))",
          digits_agree(x, y, n) and x % M == y % M)
    y2 = y + 3 ** n
    check("mod_eq_of_digits, contrapositive (column n differs -> residues differ)",
          (not digits_agree(x, y2, n)) and x % M != y2 % M)
    # 7. lift
    M2 = 3 ** (n + 2)
    en = E[n] % M2
    r_ = random.randrange(N14)
    pr = pow(4, r_, M2)
    check("lift_mod", pow(4, r_ + P, M2) == (pr + M * (pr * en % M2)) % M2)
    dl = d(n + 1, pow(4, r_ + P, M2))
    check("odometer_e (all n >= 0)", dl == (d(n + 1, pr) + pow(4, r_, 3) * E[n]) % 3)
    check("odometer_e' (all n >= 0, including n = 0)", dl == (d(n + 1, pr) + 1) % 3)
    if n == 0:
        check("odometer_e' at n = 0 (e 0 = 1)", dl == (d(1, pr) + 1) % 3 and E[0] == 1)

# the order is exactly 3 ^ n: the residues 4 ^ x % 3 ^ (n + 1) for x < 3 ^ n are pairwise distinct
for n in range(0, 9):
    P = 3 ** n
    M = 3 ** (n + 1)
    check("order exactly 3 ^ n (n <= 8): the residues 4 ^ x, x < 3 ^ n, are distinct mod 3 ^ (n + 1)",
          len({pow(4, x, M) for x in range(P)}) == P)
    check("order exactly 3 ^ n (n <= 8): 4 ^ (3 ^ n) ≡ 1 and 3 ^ n is the least positive period",
          pow(4, P, M) == 1 % M and all(pow(4, x, M) != 1 % M for x in range(1, P)))

# exact identities on small numbers
for n in range(0, 9):
    P = 3 ** n
    for r in range(0, 40):
        check("lift_low (exact integers, n <= 8, r < 40)",
              4 ** (r + P) == 4 ** r + 3 ** (n + 1) * (4 ** r * E[n]))
        check("lift_eq consistency: 4 ^ (r + 3 ^ n) = 4 ^ r * (1 + 3 ^ (n + 1) * e n)",
              4 ** (r + P) == 4 ** r * (1 + 3 ** (n + 1) * E[n]))

# ---------------------------------------------------------------- 4. the cascade unit
for s in range(0, SMAX + 1):
    check("e_digit_zero : d 0 (e s) = 1", d(0, E[s]) == 1)
    if s >= 1:
        check("e_mod_nine (1 <= s)", E[s] % 9 == 7)
        check("e_digit_one (1 <= s)", d(1, E[s]) == 2)
        check("e_mod_nine_iff", (E[s] % 9 == 7) == (1 <= s))
    if s >= 2:
        check("e_mod_27 (2 <= s)", E[s] % 27 == 16)
        check("e_digit_two (2 <= s)", d(2, E[s]) == 1)
        check("e_low_digits_two : 1, 2, 1", [d(p, E[s]) for p in range(3)] == [1, 2, 1])
        check("e_mod_27_iff", (E[s] % 27 == 16) == (2 <= s))
    if s <= SMAX - 1:
        if s >= 1:
            check("e_mod_nine_step (1 <= s)", E[s + 1] % 9 == E[s] % 9)
        else:
            check("REFUTED e_mod_nine_step without 1 <= s (s = 0: e 1 % 9 = 7, e 0 % 9 = 1)",
                  E[1] % 9 == 7 and E[0] % 9 == 1)
        if s >= 2:
            check("e_mod_27_step (2 <= s)", E[s + 1] % 27 == E[s] % 27)
        else:
            check("REFUTED e_mod_27_step without 2 <= s (s = %d)" % s,
                  E[s + 1] % 27 != E[s] % 27)
        if s >= 1:
            check("e_congr (1 <= s <= t)", E[s] % 9 == E[s + 1] % 9)
        if s >= 2:
            check("e_congr_27 (2 <= s <= t)", E[s] % 27 == E[s + 1] % 27)
    check("e_digits_stable (iff forms)",
          d(0, E[s]) == 1 and (d(1, E[s]) == 2) == (1 <= s) and (d(2, E[s]) == 1) == (2 <= s))
for s in range(1, SMAX):
    for t in range(s, SMAX + 1):
        check("e_congr (all pairs 1 <= s <= t)", E[s] % 9 == E[t] % 9)
for s in range(2, SMAX):
    for t in range(s, SMAX + 1):
        check("e_congr_27 (all pairs 2 <= s <= t)", E[s] % 27 == E[t] % 27)
check("e_mod_nine_of_succ / e_mod_27_of_two hold exactly on the stated ranges",
      all(E[s] % 9 == 7 for s in range(1, SMAX + 1)) and all(E[s] % 27 == 16 for s in range(2, SMAX + 1)))
check("e_low_digits_one : e 1 = 7 = 21_3", [d(p, E[1]) for p in range(3)] == [1, 2, 0])
check("e_low_digits_zero : e 0 = 1", E[0] == 1 and [d(p, E[0]) for p in range(3)] == [1, 0, 0])
# the refuted forms of the brief
check("REFUTED `e 0 = 3` (e 0 = (4 ^ 1 - 1) / 3 = 1)", E[0] == 1 and E[0] != 3)
check("REFUTED `d 2 (e s) = 1 for 1 <= s` (s = 1: e 1 = 7 = 21_3, d 2 = 0)", d(2, E[1]) == 0)
check("REFUTED `e s % 9 = 7 for every s` (s = 0: e 0 % 9 = 1)", E[0] % 9 == 1)
check("REFUTED `e s % 27 = 16 for 1 <= s` (s = 1: e 1 % 27 = 7)", E[1] % 27 == 7)
check("REFUTED `odometer_e' would need 1 <= n`: it holds at n = 0",
      all(d(1, 4 ** (r + 1)) == (d(1, 4 ** r) + 1) % 3 for r in range(0, 200)))

# ---------------------------------------------------------------- 5. the valuation ladder
for m in range(1, 401):
    x = 4 ** m - 1
    check("four_pow_sub_one_pos (1 <= m)", 0 < x)
    check("v3_four_pow_sub_one (exact 4 ^ m - 1, m <= 400)", v3(x) == v3(m) + 1)
    for k in range(0, 9):
        check("three_pow_succ_dvd_iff (exact, m <= 400)",
              (x % 3 ** (k + 1) == 0) == (m % 3 ** k == 0))
        check("three_pow_dvd_iff (exact, m <= 400)", (x % 3 ** k == 0) == (k <= v3(m) + 1))
for _ in range(3000):
    m = random.randrange(1, N14)
    k = random.randint(0, 14)
    vm = v3(m)
    check("v3_four_pow_sub_one (modular valuation, random m < 3 ^ 14)", v3_pow4_sub_one(m) == vm + 1)
    check("three_pow_succ_dvd_iff", (pow(4, m, 3 ** (k + 1)) == 1) == (m % 3 ** k == 0))
    check("three_pow_dvd_iff", ((pow(4, m, 3 ** k) if k > 0 else 0) == 1 % 3 ** k) == (k <= vm + 1))
    # the valuation helpers, on random positive numbers
    x = random.randrange(1, 10 ** 15)
    vx = v3(x)
    check("le_v3_of_dvd (3 ^ k ∣ x -> k <= v3 x)", (x % 3 ** k == 0) <= (k <= vx))
    check("v3_le_of_not_dvd (3 ^ (k+1) ∤ x -> v3 x <= k)", (not x % 3 ** (k + 1) == 0) <= (vx <= k))
    if x % 3 ** vx == 0 and x % 3 ** (vx + 1) != 0:
        check("v3_of_dvd_not_dvd (3 ^ v3 x ∣ x, 3 ^ (v3 x + 1) ∤ x -> v3 x = v3 x)", v3(x) == vx)
    check("lte_pow4 (spine): 3 ^ (v3 n + 1) ∣ 4 ^ n - 1 and 3 ^ (v3 n + 2) ∤ 4 ^ n - 1",
          pow(4, m, 3 ** (vm + 1)) == 1 and (pow(4, m, 3 ** (vm + 2)) != 1 if vm + 2 > 0 else True))

# ---------------------------------------------------------------- report
print()
print("%-92s %10s %10s" % ("theorem / predicate", "MATCH", "MISMATCH"))
total_m = total_x = 0
for name in order:
    m_, x_ = counts[name]
    total_m += m_
    total_x += x_
    print("%-92s %10d %10d" % (name[:92], m_, x_))
print("%-92s %10d %10d" % ("TOTAL", total_m, total_x))
print("elapsed %.1f s" % (time.time() - T0))
sys.exit(0 if total_x == 0 else 1)

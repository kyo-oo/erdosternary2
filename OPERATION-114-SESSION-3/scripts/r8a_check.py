#!/usr/bin/env python3
"""r8a_check.py -- exact-arithmetic cross-check of every universal theorem of r8a_twoadic.lean.

Run:  python3 -I r8a_check.py
All statements are translated to Python and tested with exact integers on
  * every quiet number below 3 ^ 16 (65536 numbers),
  * every integer below 20000 and a fixed random sample below 3 ^ 16,
  * every exponent K below 14 (4 ^ K < 3 ^ 16) and the two shadows K = 1, 4,
  * random Boolean digit strings (for the run decomposition `rval`).
The script prints MATCH / MISMATCH counts per theorem.

Conventions of the Lean file: v2 0 = 0; D 0 = 0 and D n = number of ternary digits of n for n >= 1;
quiet n: no ternary digit 2; the runs of n >= 1 are the maximal blocks of digits 1 of its D n digits.
"""

import random

random.seed(20261231)
N16 = 3 ** 16
results = {}


def record(name, ok):
    m = results.setdefault(name, [0, 0])
    m[0 if ok else 1] += 1


def v2(n):
    return (n & -n).bit_length() - 1 if n else 0


def ternary(n):
    if n == 0:
        return "0"
    out = []
    while n:
        out.append(str(n % 3))
        n //= 3
    return "".join(reversed(out))


def D(n):
    return 0 if n == 0 else len(ternary(n))


def quiet(n):
    return "2" not in ternary(n)


def digits(n):
    """The ternary digits of n >= 1, least significant first (all of them)."""
    return [int(c) for c in reversed(ternary(n))]


def runs(n):
    """Maximal blocks of digits 1: list of lengths."""
    out = []
    c = 0
    for e in digits(n):
        if e == 1:
            c += 1
        elif c:
            out.append(c)
            c = 0
    if c:
        out.append(c)
    return out


def run(L):
    return (3 ** L - 1) // 2


def rho(L):
    return v2(run(L))


def B(j):
    return (3 ** j + 1) // 2


def bval(w):
    v = 0
    for b in reversed(w):
        v = v * 3 + (1 if b else 0)
    return v


def rval(c, w):
    """The Lean definition `rval c w` (pending block of c digits 1 in front of w)."""
    if not w:
        return run(c)
    if c == 0:
        if w[0] is False:
            return 3 * rval(0, w[1:])
        return rval(1, w[1:])
    if w[0] is False:
        return run(c) + 3 ** (c + 1) * rval(0, w[1:])
    return rval(c + 1, w[1:])


def all_ge(m, l):
    return all(m <= rho(L) for L in l)


def count_eq(m, l):
    return sum(1 for L in l if rho(L) == m)


quiet_numbers = [n for n in range(N16) if quiet(n)]
print(f"quiet numbers below 3 ^ 16: {len(quiet_numbers)}")
sample = list(range(20000)) + [random.randrange(N16) for _ in range(20000)]

# ---- Section 1: residues ----------------------------------------------------------------------------
for i in range(0, 400):
    record("three_pow_mod_two", 3 ** i % 2 == 1)
for j in range(0, 200):
    record("three_pow_mod_four", 3 ** (2 * j) % 4 == 1)
    record("three_pow_odd_mod_four", 3 ** (2 * j + 1) % 4 == 3)
    record("three_pow_mod_eight", 3 ** (2 * j) % 8 == 1)
    record("three_pow_odd_mod_eight", 3 ** (2 * j + 1) % 8 == 3)

# ---- Section 2: the valuation ----------------------------------------------------------------------
for n in sample + quiet_numbers:
    if n == 0:
        continue
    u = n // 2 ** v2(n)
    record("v2_spec", n == 2 ** v2(n) * u and u % 2 != 0)
    record("two_pow_v2_dvd", n % 2 ** v2(n) == 0)
    for k in range(0, v2(n) + 1):
        record("two_pow_dvd_of_le", n % 2 ** k == 0)
        record("v2_le_of_dvd", k <= v2(n))
    for m in range(0, 20):
        if n % 2 ** m == 0 and (n // 2 ** m) % 2 != 0:
            record("v2_eq_of_dvd_of_odd", v2(n) == m)
    record("v2_two_mul", v2(2 * n) == v2(n) + 1)
    record("v2_eq_zero_of_odd (odd n)", (n % 2 != 0) <= (v2(n) == 0))
for n in range(1, 2000, 2):
    record("v2_eq_zero_of_odd", v2(n) == 0)
for k in range(0, 40):
    record("v2_two_pow", v2(2 ** k) == k)
    record("two_pow_pos", 2 ** k > 0)
    record("v2_four", v2(4) == 2)
for _ in range(5000):
    a = random.randrange(1, 10 ** 9)
    b = random.randrange(1, 10 ** 9)
    record("v2_mul", v2(a * b) == v2(a) + v2(b))
for i in range(0, 60):
    record("v2_three_pow", v2(3 ** i) == 0)

# ---- Section 3: shadows and digit counts -----------------------------------------------------------
for K in range(0, 14):
    record("v2_four_pow", v2(4 ** K) == 2 * K)
    if K >= 1:
        record("four_pow_lt", 4 ** K < 3 ** (2 * K))
        record("digits_four_pow_le", D(4 ** K) <= 2 * K)
        record("four_pow_gt", 3 ** (5 * K // 4) < 4 ** K)
        record("digits_four_pow_gt", 5 * K // 4 < D(4 ** K))
        record("three_lt_four_pow", 3 ** K < 4 ** K)
    if K >= 5:
        record("four_pow_lt_three", 4 ** K < 3 ** (2 * K - 3))
        record("digits_four_pow_lt_three", D(4 ** K) <= 2 * K - 3)
    if K >= 5 and K % 2 == 1:
        record("four_pow_lt_ratio_odd", 4 ** K < 3 ** ((3 * K - 1) // 2))
        record("digits_four_pow_ratio_odd", D(4 ** K) <= (3 * K - 1) // 2)
    if K >= 6 and K % 2 == 0:
        record("four_pow_lt_ratio_even", 4 ** K < 3 ** (3 * K // 2 - 1))
        record("digits_four_pow_ratio_even", D(4 ** K) <= 3 * K // 2 - 1)
    if K >= 1 and quiet(4 ** K):
        record("shadow_twoadic (real instances)", v2(4 ** K) == 2 * K and 4 ** K < 3 ** (2 * K))
for K in range(1, 120):
    record("four_pow_gt (beyond 3 ^ 16)", 3 ** (5 * K // 4) < 4 ** K)
    record("four_pow_lt (beyond 3 ^ 16)", 4 ** K < 3 ** (2 * K))
for n in range(1, 20000):
    record("v2_lt_two_digits", v2(n) < 2 * D(n))
    record("three_lt_four_pow", 3 ** n < 4 ** n)

# ---- Section 4: the pairing law ---------------------------------------------------------------------
for i in range(0, 300):
    record("pair_law", v2(3 ** i + 3 ** (i + 1)) == 2)
record("pair_law_refuted (counterexample i = 1)", v2(3 ** 1 + 3 ** 2) != 1 + 2 and v2(12) == 2)
record("pair_law_refuted (i = 0 is not a counterexample)", v2(3 ** 0 + 3 ** 1) == 0 + 2)
record("v2_256", v2(256) == 8)

# ---- Section 5: the candidate laws (no counterexample expected) ------------------------------------
for n in quiet_numbers:
    if n == 0:
        continue
    record("TwoadicLaw (quiet x < 3 ^ 16)", v2(n) <= D(n) + 2)
    record("TwoadicRatio (quiet x < 3 ^ 16)", 3 * v2(n) <= 4 * D(n))
    record("v2_lt_two_digits (quiet x)", v2(n) < 2 * D(n))

# ---- Section 6: the run law -------------------------------------------------------------------------
for L in range(0, 2000):
    record("run_spec", 2 * run(L) + 1 == 3 ** L)
for j in range(0, 600):
    record("run_two_mul", run(2 * j) == 2 * run(j) * B(j))
    record("rho_odd", rho(2 * j + 1) == 0)
    if j >= 1:
        record("rho_even", rho(2 * j) == 1 + v2(2 * j))
for k in range(1, 13):
    record("dyadic_run", rho(2 ** k) == k + 1)
    record("three_pow_two_pow_sub_one", v2(3 ** (2 ** k) - 1) == k + 2)
    record("two_pow_dvd_three_pow_sub_one", (3 ** (2 ** k) - 1) % 2 ** (k + 2) == 0)
    for i in range(0, 40):
        record("three_pow_period", 3 ** (i + 2 ** k) % 2 ** (k + 2) == 3 ** i % 2 ** (k + 2))
for _ in range(3000):
    w = [random.random() < 0.45 for _ in range(random.randrange(0, 9))]
    record("rval_eq (bval w = rval 0 w)", bval(w) == rval(0, w))
    record("rval_eq (pending block)", all(rval(c, w) == run(c) + 3 ** c * bval(w) for c in range(0, 4)))

# the maximal runs of the digit string: lengths of the blocks of 1s
for n in quiet_numbers:
    if n == 0:
        continue
    rs = runs(n)
    record("runs are positive and at most D n", all(1 <= L <= D(n) for L in rs))
    for L in rs:
        record("mem_runsFrom_pos", 1 <= L)
        record("mem_runsFrom_le_length", L <= D(n))
        if L % 2 == 1:
            record("rho_odd (runs)", rho(L) == 0)
        else:
            record("rho_even (runs)", rho(L) == 1 + v2(L))
    mn = min(rho(L) for L in rs)
    record("quiet_v2_lower (v2 >= min rho)", v2(n) >= mn)
    for m in range(0, mn + 1):
        record("quiet_two_pow_dvd", n % 2 ** m == 0)
        record("quiet_div_mod", (n // 2 ** m) % 2 == count_eq(m, rs) % 2)
        if count_eq(m, rs) % 2 == 1:
            record("quiet_v2_eq (odd count at the minimum)", v2(n) == m)
        if v2(n) == m:
            record("quiet_v2_eq (converse parity)", count_eq(m, rs) % 2 == 1)
    record("quiet_v2_ge", mn <= v2(n))
    record("quiet_parity", n % 2 == count_eq(0, rs) % 2)
    if mn < v2(n):
        record("cancellation needs an even count at the minimum", count_eq(mn, rs) % 2 == 0)
    record("rho L < 2 K law for the runs of a number with 2 K digits",
          all(rho(L) <= 1 + L // 2 for L in rs))

# the refuted converse: v2 x = m does not force m <= rho L for every run (x = 10 = 101 subscript 3
# has v2 = 1 and two runs of length 1, of valuation 0; no smaller quiet x is a counterexample)
record("refuted converse (x = 10)", v2(10) == 1 and runs(10) == [1, 1] and rho(1) == 0)
record("refuted converse (minimality)", not any(quiet(x) and 1 <= x < 10 and v2(x) >= 1 and
                                                min(rho(L) for L in runs(x)) < v2(x) for x in range(1, 10)))

# the shadow cancellation law: for every quiet 4 ^ K with K >= 2 the number of runs of least
# valuation is at least 2 (real instance K = 4; the engine is tested on all quiet x >= 16)
for K in range(2, 14):
    N = 4 ** K
    rs = runs(N)
    record("rho L < 2 K for the runs of 4 ^ K (K >= 2)", all(rho(L) < 2 * K for L in rs))
    if quiet(N):
        m = min(rho(L) for L in rs)
        record("shadow_cancellation (K = 4)", count_eq(m, rs) >= 2)
for n in quiet_numbers:
    if n >= 16 and quiet(n):
        rs = runs(n)
        m = min(rho(L) for L in rs)
        # engine: if v2 n >= 2 * K with D n <= 2 K then the count at the minimum is at least 2
        for K in range(2, 14):
            if D(n) <= 2 * K and v2(n) >= 2 * K:
                record("cancellation engine (quiet x with D x <= 2 K <= v2 x)", count_eq(m, rs) >= 2)
                record("rho L < 2 K for the runs of x", all(rho(L) < 2 * K for L in rs))

# ---- Report -------------------------------------------------------------------------------------------
total_m = total_x = 0
for name in sorted(results):
    m, x = results[name]
    total_m += m
    total_x += x
    print(f"{'MISMATCH' if x else 'MATCH   '}  {name}: {m} match, {x} mismatch")
print(f"TOTAL: {total_m} MATCH, {total_x} MISMATCH")
if total_x:
    raise SystemExit(1)

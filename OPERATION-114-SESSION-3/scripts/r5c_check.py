#!/usr/bin/env python3
"""r5c_check.py -- independent exact-arithmetic cross-check of every universal theorem of
`../lean/r5c_small.lean` (namespace R5C), run with `python3 -I r5c_check.py`.

Every theorem is translated into Python and tested on all K < 3 ^ 13 = 1594321 (and the natural
ranges of the other variables).  Each check prints MATCH / MISMATCH counts; the exit code is 0
exactly when no MISMATCH occurs.

Conventions of the lane: d p x = x / 3^p % 3; killColumn K = some c means that c is the least column
with d c (4^K) = 2 (None when 4^K is quiet); surv (n + 1) = { r < 3^n : no digit 2 in columns 0..n
of 4^r }; e s = (4^(3^s) - 1) / 3^(s+1); ones D = (3^D - 1) / 2.
"""
import sys

N = 3 ** 13
M16 = 3 ** 16


def d(p, x):
    return x // 3 ** p % 3


def digits(x, n):
    """The n low ternary digits of x, least significant first."""
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def kill_column(K):
    """Least column with digit 2 in 4^K, None when 4^K is quiet (exact)."""
    m = 64
    while True:
        x = pow(4, K, 3 ** m)
        for p in range(m):
            if x % 3 == 2:
                return p
            x //= 3
        if 3 ** m > 4 ** K:
            return None
        m *= 2


def e(s):
    return (4 ** 3 ** s - 1) // 3 ** (s + 1)


def ones(D):
    return (3 ** D - 1) // 2


def survive(K, n):
    """No digit 2 in the columns 0..n - 1 of 4^K."""
    return all(a != 2 for a in digits(pow(4, K, 3 ** n), n))


total_match = 0
total_mismatch = 0
failures = []


def report(name, match, mismatch):
    global total_match, total_mismatch
    total_match += match
    total_mismatch += mismatch
    flag = "MATCH" if mismatch == 0 else "MISMATCH"
    print(f"{flag:8s} {name:28s} match {match:9d}  mismatch {mismatch}")
    if mismatch:
        failures.append(name)


print("computing the kill columns of all K < 3^13 ...")
ck = [kill_column(K) for K in range(N)]
print("done; quiet exponents below 3^13:", [K for K in range(N) if ck[K] is None])

# ---- 0. arithmetic helpers
m = [0, 0]
for x in range(3):
    for y in range(3):
        if x != 0 and y != 0:
            m[0 if (x * y) % 3 != 0 else 1] += 1
report("mul_mod_three_ne_zero", m[0], m[1])

m = [0, 0]
for a in range(120):
    for b in range(120):
        if (a * b) % 3 == 0 and b % 3 != 0:
            m[0 if a % 3 == 0 else 1] += 1
report("dvd_three_of_mul", m[0], m[1])

m = [0, 0]
for n in range(5):
    for a in range(60):
        for b in range(60):
            if (a * b) % 3 ** n == 0 and b % 3 != 0:
                m[0 if a % 3 ** n == 0 else 1] += 1
report("dvd_three_pow_of_mul", m[0], m[1])

m = [0, 0]
for n in range(6):
    for a in range(60):
        if (3 * a) % 3 ** (n + 1) == 0:
            m[0 if a % 3 ** n == 0 else 1] += 1
report("dvd_cancel_three", m[0], m[1])

m = [0, 0]
for n in range(9):
    for y in range(3 ** 7):
        if (2 * y + 1) % 3 ** n == 0:
            m[0 if all(a == 1 for a in digits(y, n)) else 1] += 1
report("digits_all_one", m[0], m[1])

m = [0, 0]
for n in range(7):
    for x in range(0, 3 ** n, 7):
        for y in range(0, 3 ** n, 5):
            if digits(x, n) == digits(y, n):
                m[0 if x == y else 1] += 1
report("eq_of_digits_below", m[0], m[1])

m = [0, 0]
for k in range(2, 14):
    m[0 if 3 ** k % 9 == 0 else 1] += 1
report("pow3_mod_nine", m[0], m[1])

m = [0, 0]
for j in range(13):
    m[0 if 3 ** (j + 2) == 3 ** j * 3 * 3 else 1] += 1
    m[0 if 3 ** j < 3 ** (j + 1) else 1] += 1
report("pow3_add_two / three_pow_lt_succ", m[0], m[1])

m = [0, 0]
for n in range(4, 40):
    m[0 if 16 <= 2 ** n else 1] += 1
report("two_pow_ge_sixteen", m[0], m[1])

# ---- 1. existence from the survivor count (levels n + 1 for n <= 12 directly from the kill columns)
m1 = [0, 0]
m2 = [0, 0]
for n in range(0, 13):
    cls = [K for K in range(3 ** n) if ck[K] is None or ck[K] > n]
    big = [K for K in cls if 5 <= K]
    if n >= 4:
        m1[0 if big and all(survive(K, n) for K in big[:3]) else 1] += 1
    m2[0 if 2 ** n <= len(big) + 5 else 1] += 1
    assert len(cls) == 2 ** n
report("surv_five / small_deep_exist", m1[0], m1[1])
report("deep_count", m2[0], m2[1])

# ---- 2. the low-digit laws in kill-column form
m = [0, 0]
for q in range(41):
    m[0 if d(q, 1) != 2 else 1] += 1
report("digit_pow4_zero_ne_two", m[0], m[1])

m1 = [0, 0]
m2 = [0, 0]
m3 = [0, 0]
for K in range(N):
    c = ck[K]
    for j in range(13):
        if K % 3 ** j == 0 and c is not None:
            m1[0 if j <= c else 1] += 1
        if K % 3 ** (j + 1) == 3 ** j and c is not None:
            m2[0 if j + 2 <= c else 1] += 1
        if K % 3 ** (j + 1) == 2 * 3 ** j:
            m3[0 if c == j + 1 else 1] += 1
report("kill_ge_of_mod", m1[0], m1[1])
report("kill_ge_of_lowest_one", m2[0], m2[1])
report("kill_of_lowest_two", m3[0], m3[1])

# ---- 3. the shift law
m1 = [0, 0]
m2 = [0, 0]
m3 = [0, 0]
m4 = [0, 0]
m5 = [0, 0]
for L in range(0, 13):
    p3L = 3 ** L
    for r in range(p3L):
        cr = ck[r]
        x = pow(4, r, 3 ** (L + 1))
        t = 0
        while r + p3L * t < N:
            K = r + p3L * t
            cK = ck[K]
            if L <= 6 and t <= 5:
                m1[0 if (r + p3L * t) % p3L == r else 1] += 1
                y = pow(4, K, 3 ** (L + 1))
                m2[0 if y == x else 1] += 1
            ok = (cK == cr) if (cr is not None and cr <= L) else (cK is None or cK > L)
            m3[0 if ok else 1] += 1
            if cr is not None and cr > L and cK is not None:
                m4[0 if cK > L else 1] += 1
            if cr is not None and cK is not None:
                m5[0 if (L + 1 <= cK or cK == cr) else 1] += 1
            t += 1
report("mod_lift", m1[0], m1[1])
report("digits_shift", m2[0], m2[1])
report("kill_shift (iff, all c <= L)", m3[0], m3[1])
report("kill_shift_ge", m4[0], m4[1])
report("kill_shift_bound (L + 1 <= c' or c' = c)", m5[0], m5[1])

# ---- 4. the all-ones family
m = [0, 0]
for D in range(21):
    ok = 2 * ones(D) + 1 == 3 ** D and ones(D) < 3 ** D and all(a == 1 for a in digits(ones(D), D))
    m[0 if ok else 1] += 1
report("ones_two_mul / ones_lt / ones_digits", m[0], m[1])

m = [0, 0]
for D in range(9):
    for t in range(31):
        K = (3 ** D * (2 * t + 1) - 1) // 2
        ok = 2 * K + 1 == 3 ** D * (2 * t + 1) and (4 * pow(4, K, 3 ** (D + 1)) * pow(4, K, 3 ** (D + 1)) - 1) % 3 ** (D + 1) == 0
        m[0 if ok else 1] += 1
report("pow4_sq_of_odd (mod 3^(D+1))", m[0], m[1])

m = [0, 0]
for D in range(11):
    for t in range(31):
        K = ones(D) + 3 ** D * t
        ok = (2 * K + 1 == 3 ** D * (2 * t + 1)
              and (2 * pow(4, K, 3 ** (D + 1)) + 1) % 3 ** (D + 1) == 0
              and all(a == 1 for a in digits(pow(4, K, 3 ** (D + 2)), D + 1)))
        m[0 if ok else 1] += 1
report("two_mul_add_one_lift / ones_pow_dvd / ones_pow_digits", m[0], m[1])

m1 = [0, 0]
m2 = [0, 0]
m3 = [0, 0]
for K in range(N):
    x = pow(4, K, M16)
    for D in range(14):
        if K % 3 ** D == ones(D):
            m1[0 if all(a == 1 for a in digits(x, D + 1)) else 1] += 1
            m2[0 if x % 3 ** (D + 1) == ones(D + 1) else 1] += 1
        if D <= 12 and x % 3 ** (D + 1) == ones(D + 1):
            m3[0 if K % 3 ** D == ones(D) else 1] += 1
report("ones_pow_digits' (all K < 3^13)", m1[0], m1[1])
report("pow4_ones_mod (all K < 3^13)", m2[0], m2[1])
report("ones_mod_of_pow4 (all K < 3^13)", m3[0], m3[1])

# phi: the class r < 3^D whose digit string in columns 1..D is all ones is ones D
m1 = [0, 0]
m2 = [0, 0]
for D in range(13):
    x = pow(4, ones(D), 3 ** (D + 1))
    string = digits(x // 3, D)
    m1[0 if string == [1] * D else 1] += 1
    found = [K for K in range(3 ** D) if digits(pow(4, K, 3 ** (D + 1)), D + 1) == [1] * (D + 1)]
    m2[0 if found == [ones(D)] else 1] += 1
report("digitsOf_ones / ones_pow_digit", m1[0], m1[1])
report("phi_ones / ones_surv (bijection)", m2[0], m2[1])

m = [0, 0]
for D in range(3, 13):
    K = ones(D)
    ok = 5 <= K < 3 ** (D + 1) and survive(K, D + 1)
    m[0 if ok else 1] += 1
report("small_deep_ones", m[0], m[1])

# ---- 5. the second low-digit law
m = [0, 0]
for j in range(7):
    m[0 if e(j + 1) % 9 == 7 else 1] += 1
report("e_mod_nine", m[0], m[1])

m1 = [0, 0]
m2 = [0, 0]
for j in range(1, 8):
    for b in range(3):
        for t in range(41):
            K = 3 ** j + 3 ** (j + 1) * b + 3 ** (j + 2) * t
            m1[0 if d(j + 2, pow(4, K, 3 ** (j + 3))) == (b + 2) % 3 else 1] += 1
    for t in range(41):
        K = 3 ** j + 3 ** (j + 2) * t
        if K < N:
            m2[0 if ck[K] == j + 2 else 1] += 1
report("second_digit", m1[0], m1[1])
report("kill_of_second_digit", m2[0], m2[1])

m = [0, 0]
for K in range(N):
    x = pow(4, K, M16)
    for j in range(1, 7):
        if K % 3 ** (j + 1) == 3 ** j:
            if d(j + 2, x) != 2:
                m[0 if (K // 3 ** (j + 1)) % 3 != 0 else 1] += 1
report("second_digit_surv (all K < 3^13)", m[0], m[1])

print()
print(f"TOTAL match {total_match}  mismatch {total_mismatch}")
if failures:
    print("MISMATCH in:", failures)
    sys.exit(1)
print("ALL CHECKS MATCH")

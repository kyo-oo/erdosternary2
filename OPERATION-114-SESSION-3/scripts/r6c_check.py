#!/usr/bin/env python3
"""r6c_check.py -- independent exact-arithmetic cross-check of every universal theorem of
`../lean/r6c_cube.lean` (namespace R6C), run with `python3 -I r6c_check.py`.

Every theorem is translated into Python and tested with exact integers on all y < 20000 and on
t, k <= 12 (the natural ranges of the other variables).  Each check prints MATCH / MISMATCH
counts; the exit code is 0 exactly when no MISMATCH occurs.

Conventions of the lane: d p x = x / 3^p % 3; quiet x : no column of x carries the digit 2;
F0 n : n ^ 3 quiet; F1 n : 4 * n ^ 3 quiet; rep t = (3 ^ t - 1) / 2 (the repunit);
geo m = 1 + 9 + ... + 9 ^ (m - 1); sparse gs = the number with digit 1 in column 0 and in the
columns g1, g1 + g2, g1 + g2 + g3, ... ; nk k = 3 ^ (2 k - 1) + 3 ^ k + 1.
"""
import sys

NY = 20000
NT = 12
total_match = 0
total_mismatch = 0
failures = []


def report(name, match, mismatch):
    global total_match, total_mismatch
    total_match += match
    total_mismatch += mismatch
    print(f"{name:<44} MATCH {match:<8} MISMATCH {mismatch}")
    if mismatch:
        failures.append(name)


def d(p, x):
    return x // 3 ** p % 3


def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def rep(t):
    return (3 ** t - 1) // 2


def geo(m):
    return sum(9 ** i for i in range(m))


def sparse(gs):
    return 1 + 3 ** gs[0] * sparse(gs[1:]) if gs else 1


def nk(k):
    return 3 ** (2 * k - 1) + 3 ** k + 1


def F0(n):
    return quiet(n ** 3)


def F1(n):
    return quiet(4 * n ** 3)


# ---------------------------------------------------------------- part 0: digit tools
m = [0, 0]
for x in range(NY):
    for p in range(0, 12):
        # digit_lt, digit_zero, digit_small
        ok = d(p, x) < 3 and d(0, x) == x % 3 and (not x < 3 ** p or d(p, x) == 0)
        # digit_add_shift, digit_mul_pow_lt, digit_mul_pow_ge
        mm = (p * 7 + 5) % 13
        ok = ok and d(p, (x % 3 ** p) + 3 ** p * mm) == (d(p, x % 3 ** p) + mm) % 3
        s = (p + 3) % 7
        ok = ok and (d(p, 3 ** s * x) == (0 if p < s else d(p - s, x)))
        # quiet_mul_pow
        ok = ok and quiet(3 ** s * x) == quiet(x)
        # quiet_add_block
        u = x % 3 ** s
        ok = ok and quiet(u + 3 ** s * (x + 1)) == (quiet(u) and quiet(x + 1))
        m[0 if ok else 1] += 1
report("digit tools (x < 20000, p < 12)", m[0], m[1])

# ---------------------------------------------------------------- part 1: repunits
m = [0, 0]
for t in range(0, 3 * NT + 1):
    ok = 2 * rep(t) + 1 == 3 ** t and rep(t) < 3 ** t
    ok = ok and rep(t + 1) == 3 * rep(t) + 1
    for p in range(0, t + 3):
        ok = ok and d(p, rep(t)) == (1 if p < t else 0)
    ok = ok and quiet(rep(t))
    m[0 if ok else 1] += 1
report("two_mul_rep, rep_lt, rep_succ, rep_digit, rep_quiet", m[0], m[1])

m = [0, 0]
for a in range(0, NT + 1):
    for b in range(0, NT + 1):
        m[0 if rep(a + b) == rep(a) + 3 ** a * rep(b) else 1] += 1
report("rep_add (a, b <= 12)", m[0], m[1])

m = [0, 0]
for t in range(1, NT + 1):
    lhs = 4 * rep(t) ** 3
    ok = lhs == rep(3 * t) - 3 ** (t + 1) * rep(t)
    ok = ok and lhs == rep(t + 1) + 3 ** (2 * t + 1) * rep(t - 1)
    ok = ok and rep(t + 1) < 3 ** (2 * t + 1)
    for p in range(0, 3 * t + 3):
        expected = 1 if p <= t else (0 if p <= 2 * t else (1 if p < 3 * t else 0))
        ok = ok and d(p, lhs) == expected
    ok = ok and F1(rep(t))
    ok = ok and (F0(rep(t)) == (t % 2 == 1))
    m[0 if ok else 1] += 1
report("repunit_cube, rep_cube_blocks, rep_cube_digits, F1, F0 iff odd", m[0], m[1])

m = [0, 0]
for mm in range(0, NT + 1):
    ok = 8 * geo(mm) + 1 == 9 ** mm and geo(mm) < 3 ** (2 * mm) and quiet(geo(mm))
    ok = ok and rep(2 * mm) == 4 * geo(mm) and rep(2 * mm + 1) == 12 * geo(mm) + 1
    ok = ok and geo(mm + 1) < 3 ** (2 * mm + 1)
    ok = ok and rep(2 * mm + 1) ** 3 == geo(mm + 1) + 3 ** (4 * mm + 3) * geo(mm)
    ok = ok and quiet(rep(2 * mm + 1) ** 3)
    if mm >= 1:
        ok = ok and geo(mm) % 3 == 1
        ok = ok and rep(2 * mm) ** 3 == geo(mm + 1) + 3 ** (2 * mm + 1) * (
            2 * geo(mm) + 3 ** (2 * mm + 1) * geo(mm - 1))
        ok = ok and d(2 * mm + 1, rep(2 * mm) ** 3) == 2
    m[0 if ok else 1] += 1
report("geo laws, rep_even/odd, rep_odd_cube, rep_even_cube, digit 2", m[0], m[1])

# ---------------------------------------------------------------- part 2: the odd core family
gaps = lambda k: [k + 1, k - 1, 1, k, k - 2, 1, k - 1, k - 2]
nine = lambda k: [6 * k - 3, 5 * k - 1, 4 * k - 1, 4 * k, 3 * k + 1, 2 * k + 1, 2 * k, k + 1, 0]
m = [0, 0]
for k in range(3, 3 * NT + 1):
    n = nk(k)
    ok = n ** 3 == sparse(gaps(k)) == sum(3 ** e for e in nine(k))
    ok = ok and len(set(nine(k))) == 9 and quiet(sparse(gaps(k))) and F0(n)
    ok = ok and d(2 * k + 1, 4 * n ** 3) == 2 and not F1(n)
    H = sparse([k, k - 2, 1, k - 1, k - 2])
    ok = ok and H % 3 == 1
    ok = ok and n ** 3 == 1 + 3 ** (k + 1) * (1 + 3 ** (k - 1) * (1 + 3 * H))
    u = 1 + 3 + 3 ** (k + 1) + 3 ** (k + 2) + 3 ** (2 * k)
    ok = ok and 4 * n ** 3 == u + 3 ** (2 * k + 1) * (1 + 4 * H) and u < 3 ** (2 * k + 1)
    m[0 if ok else 1] += 1
report("nk_cube, nk_mem_F0, nk_four_digit, nk_not_mem_F1 (3 <= k <= 36)", m[0], m[1])

# sparse_quiet on all gap lists with entries in 1..3 of length <= 4
import itertools
m = [0, 0]
for L in range(0, 5):
    for gs in itertools.product(range(1, 4), repeat=L):
        m[0 if quiet(sparse(list(gs))) else 1] += 1
report("sparse_quiet (gap lists of length <= 4)", m[0], m[1])


# ---------------------------------------------------------------- part 3: column coefficients
def digits(y):
    out = []
    while y:
        out.append(y % 3)
        y //= 3
    return out


def conv(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def cols(y):
    """col y n for all n: the coefficients of the cube of the digit polynomial of y."""
    dg = digits(y)
    return conv(conv(dg, dg), dg) + [0] * 45


def carry(y, c):
    ks = [0]
    cs = cols(y)
    for n in range(0, 40):
        ks.append((c * cs[n] + ks[n]) // 3)
    return ks


NCOL = 3 * 10 + 2
m = [0, 0]
for y in range(NY):
    cs = cols(y)
    ks = carry(y, 1)
    ks4 = carry(y, 4)
    cube = y ** 3
    for n in range(0, NCOL):
        ok = ks[n + 1] == (cs[n] + ks[n]) // 3
        ok = ok and ks4[n + 1] == (4 * cs[n] + ks4[n]) // 3
        # cube_digit, cube_digit_four
        ok = ok and d(n, cube) == (cs[n] + ks[n]) % 3
        ok = ok and d(n, 4 * cube) == (4 * cs[n] + ks4[n]) % 3
        # carry identity (scale 1 and 4)
        ok = ok and sum(cs[q] * 3 ** q for q in range(n + 1)) == \
            sum((cs[q] + ks[q]) % 3 * 3 ** q for q in range(n + 1)) + ks[n + 1] * 3 ** (n + 1)
        ok = ok and sum(4 * cs[q] * 3 ** q for q in range(n + 1)) == \
            sum((4 * cs[q] + ks4[q]) % 3 * 3 ** q for q in range(n + 1)) + ks4[n + 1] * 3 ** (n + 1)
        # col_mod, col_three, cube_digit_nonmult, cube_digit_mult
        if n % 3 != 0:
            ok = ok and cs[n] % 3 == 0
            ok = ok and d(n, cube) == ks[n] % 3
        else:
            ok = ok and cs[n] % 3 == d(n // 3, y) % 3
            ok = ok and d(n, cube) == (d(n // 3, y) + ks[n]) % 3
        m[0 if ok else 1] += 1
report("kappa, carry identity, cube_digit(_four), col_mod, col_three (y < 20000, n <= 31)", m[0], m[1])

# the definition of col (the plain triple sum) and colB_mod on a subsample
m = [0, 0]
for y in range(0, 400):
    cs = cols(y)
    for n in range(0, 10):
        plain = sum(d(i, y) * d(j, y) * d(k, y)
                    for i in range(n + 1) for j in range(n + 1) for k in range(n + 1)
                    if i + j + k == n)
        ok = plain == cs[n]
        for N in (n + 1, n + 2):
            cb = sum(d(i, y) * d(j, y) * d(k, y)
                     for i in range(N) for j in range(N) for k in range(N) if i + j + k == n)
            expected = d(n // 3, y) % 3 if (n % 3 == 0 and n // 3 < N) else 0
            ok = ok and cb % 3 == expected
        # cube_columns: y ^ 3 = sum of col y m * 3 ^ m over m < 3 L (L = 10)
        m[0 if ok else 1] += 1
    ok = y ** 3 == sum(cs[q] * 3 ** q for q in range(30)) and y < 3 ** 10
    m[0 if ok else 1] += 1
report("col definition, colB_mod, cube_columns (y < 400, n < 10)", m[0], m[1])

# ---------------------------------------------------------------- part 4: Corollary C1
m = [0, 0]
for y in range(NY):
    a = (y % 7 + 1) % 5
    ok = F0(3 ** a * y) == F0(y) and F1(3 ** a * y) == F1(y)
    ok = ok and d(0, y ** 3) == d(0, y) and d(0, 4 * y ** 3) == d(0, y)
    ok = ok and y % 9 == d(0, y) + 3 * d(1, y)
    ok = ok and d(1, y) < 3 and d(2, y) < 3
    if y % 3 == 1:
        mm_ = y // 27
        ok = ok and y ** 3 == 1 + 9 * d(1, y) + 27 * (d(2, y) + (y // 3) ** 2 + (y // 3) ** 3) + 81 * mm_
        ok = ok and d(2, y ** 3) == d(1, y) and d(2, 4 * y ** 3) == d(1, y)
        if d(1, y) != 2:
            ok = ok and d(3, y ** 3) == (2 * d(1, y) + d(2, y)) % 3
            ok = ok and d(3, 4 * y ** 3) == d(2, y) % 3
    if y % 3 != 0:
        if F0(y):
            ok = ok and d(0, y) == 1 and d(1, y) != 2 and y % 9 in (1, 4)
        if F1(y):
            ok = ok and d(0, y) == 1 and d(1, y) != 2 and y % 9 in (1, 4)
    m[0 if ok else 1] += 1
report("F0/F1 shift, digit 0/2 laws, mod_nine, member digits, faces (y < 20000)", m[0], m[1])

m = [0, 0]
for n in range(1, NY):
    a = 0
    nn = n
    while nn % 3 == 0:
        nn //= 3
        a += 1
    ok = n == 3 ** a * nn and nn % 3 != 0
    if F0(n):
        ok = ok and F0(nn) and d(0, nn) == 1 and nn % 9 in (1, 4)
        ok = ok and d(3, nn ** 3) == (2 * d(1, nn) + d(2, nn)) % 3
    if F1(n):
        ok = ok and F1(nn) and d(0, nn) == 1 and nn % 9 in (1, 4)
        ok = ok and d(3, 4 * nn ** 3) == d(2, nn) % 3
    m[0 if ok else 1] += 1
report("three_free_decomp, C1_F0, C1_F1 (1 <= n < 20000)", m[0], m[1])

# the refuted forms: the faces without the hypothesis d 1 y <> 2
y = 7
assert d(3, y ** 3) == 0 and (2 * d(1, y) + d(2, y)) % 3 == 1
assert d(3, 4 * y ** 3) == 2 and d(2, y) % 3 == 0
first_bad = [yy for yy in range(1, NY) if yy % 3 == 1 and (
    d(3, yy ** 3) != (2 * d(1, yy) + d(2, yy)) % 3 or d(3, 4 * yy ** 3) != d(2, yy) % 3)]
print(f"faces without 'd 1 y <> 2': smallest counterexample y = {first_bad[0] if first_bad else None}")

print()
print(f"TOTAL match {total_match}  mismatch {total_mismatch}")
if failures:
    print("MISMATCH in:", failures)
    sys.exit(1)
print("ALL CHECKS MATCH")

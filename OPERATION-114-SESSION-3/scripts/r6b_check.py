#!/usr/bin/env python3
"""r6b_check.py — exact-arithmetic cross-check of every universal theorem of
OPERATION-114-SESSION-3/lean/r6b_distances.lean (namespace R6B).

Digit convention of the lane: d p x = x / 3^p % 3 (LSB first); quiet x : no digit 2.
Every check uses Python integers only and prints MATCH/MISMATCH counts.

Sections
  1. the generic transducer: digit_mul_pow, digit_mul_pow4 (digit law of 4^dd for dd <= 6 and
     more), carry_bound_pow4;
  2. dead distances: dead_of_half (every upper-half multiplier below 3^7 against every quiet
     y < 3^14, and 4^dd for the dead distances dd <= 30 against every quiet y < 3^16),
     half_of_top_run, dead_distance, no_shadow_pair, lower_half_of_quiet, the receipts;
  3. the live distance 3: quiet_sixty_four_iff (no hypothesis on y), sixty_four_start,
     sixty_four_small, the infinite families;
  4. the cube law: cube_one, cube_quiet_of_one, cube_quiet_of_zero, cube_force, cube_force',
     cube_small, cube_shadow_nine.
"""
import sys

P3 = [3 ** i for i in range(70)]


def d(p, x):
    return x // P3[p] % 3


def quiet(x):
    while x > 0:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def tdigs(x):
    out = []
    while x > 0:
        out.append(x % 3)
        x //= 3
    return out


def quiets_upto(n):
    out = [0]
    for i in range(n):
        out += [y + P3[i] for y in out]
    return out


MATCH = 0
MISMATCH = 0
EXAMPLES = []


def check(name, ok, example=None):
    global MATCH, MISMATCH
    if ok:
        MATCH += 1
    else:
        MISMATCH += 1
        if len(EXAMPLES) < 10:
            EXAMPLES.append((name, example))


# ---------------------------------------------------------------- transducer (Python side)
def wcol(w, y, j):
    """Σ_k w_k · d j (y · 3^k)"""
    s = 0
    yy = y
    for a in w:
        s += a * d(j, yy)
        yy *= 3
    return s


def transducer(w, y, ncols):
    """returns the list of output digits and carries of the weight list w at y for columns < ncols"""
    c = 0
    dig = []
    car = []
    for j in range(ncols):
        dig.append((wcol(w, y, j) + c) % 3)
        car.append(c)
        c = (wcol(w, y, j) + c) // 3
    return dig, car


def dlow(m, L):
    return [d(k, m) for k in range(L)]


print("=== 1. the generic transducer")
# digit_mul_pow: d j (y * 3^k) = 0 if j < k else d (j-k) y
bad = 0
for y in range(0, 400):
    for k in range(0, 8):
        for j in range(0, 12):
            if d(j, y * P3[k]) != (0 if j < k else d(j - k, y)):
                bad += 1
check("digit_mul_pow", bad == 0, bad)

# digit_mul_pow4 and carry_bound_pow4 for dd <= 6 (and the dead distances 10, 13, 17, 21)
Q12 = quiets_upto(12)
dl = [1, 2, 3, 4, 5, 6, 10, 13, 17, 21]
bad = bad_car = n_col = n_car = 0
for dd in dl:
    m = 4 ** dd
    L = len(tdigs(m))
    w = dlow(m, L)
    C = (sum(w) - 1) // 2          # the bound used by the receipts (2C+2 >= digit sum)
    assert sum(w) <= 2 * C + 2
    for y in Q12:
        dig, car = transducer(w, y, L + 14)
        for j in range(L + 14):
            n_col += 1
            if d(j, m * y) != dig[j]:
                bad += 1
        for j in range(L + 14):
            n_car += 1
            if car[j] > C:
                bad_car += 1
check("digit_mul_pow4 (dd in %s, quiet y < 3^12, %d columns)" % (dl, n_col), bad == 0, bad)
check("carry_bound_pow4 (same, %d carries)" % n_car, bad_car == 0, bad_car)
print("   receipts: dlow(4^2,3) =", dlow(16, 3), " dlow(4^6,8) =", dlow(4096, 8),
      " sums", sum(dlow(16, 3)), sum(dlow(4096, 8)))
check("dlow_two / dlow_six", dlow(16, 3) == [1, 2, 1] and dlow(4096, 8) == [1, 0, 2, 1, 2, 1, 2, 1])

# ---------------------------------------------------------------- 2. dead distances
def Half(m, j):
    return P3[j + 1] + 1 <= 2 * m and m < 2 * P3[j]


def some_half(m):
    return any(Half(m, j) for j in range(0, 60))


def rep(k):
    return (P3[k] - 1) // 2


def TopRun(m):
    for b in range(0, 12):
        for k in range(1, 12):
            if m // P3[b + 1] == rep(k) and d(b, m) == 2:
                return True
    return False


Q14 = quiets_upto(14)
n_half = bad = 0
for m in range(1, P3[7]):
    if some_half(m):
        n_half += 1
        for y in Q14:
            if quiet(m * y) != (y == 0):
                bad += 1
                break
check("dead_of_half (all %d upper-half m < 3^7, quiet y < 3^14)" % n_half, bad == 0, bad)

# the dead distances 2,6,10,13,17,21 (and every dead distance <= 30) against every quiet y < 3^16
Q16 = quiets_upto(16)
bad = 0
dead_ds = []
for dd in range(1, 31):
    if some_half(4 ** dd):
        dead_ds.append(dd)
        for y in Q16:
            if y > 0 and quiet(4 ** dd * y):
                bad += 1
                break
check("dead_distance (dead dd <= 30: %s, quiet y < 3^16)" % dead_ds, bad == 0, bad)
check("dead_list", all(dd in dead_ds for dd in [2, 6, 10, 13, 17, 21]))

# one direction only: a distance with a live quiet y < 3^16 is not in the upper half
# (the converse fails: 4^11, 4^12, 4^14 have no live quiet y < 3^16 and are not in the upper half)
bad = 0
for dd in range(1, 31):
    live = any(y > 0 and quiet(4 ** dd * y) for y in Q16)
    if live and some_half(4 ** dd):
        bad += 1
check("lower_half_of_quiet for 4^dd, dd <= 30 (live quiet y < 3^16 -> not upper half)", bad == 0, bad)

# half_of_top_run, and the equivalence of the two forms below 3^8
bad = n_top = 0
for m in range(1, P3[8]):
    if TopRun(m):
        n_top += 1
        if not some_half(m):
            bad += 1
check("half_of_top_run (%d multipliers < 3^8)" % n_top, bad == 0, bad)
bad = 0
for m in range(1, P3[8]):
    if TopRun(m) != some_half(m):
        bad += 1
check("TopRun <-> Half (m < 3^8, both directions)", bad == 0, bad)
check("top_run receipts", TopRun(16) and TopRun(4096))

# no_shadow_pair for the dead list, K < 3^9.  A pair of quiet powers is in particular quiet below
# column 24, which is a computation modulo 3^24; only the exponents passing that filter are computed
# exactly.
def quietN(x, n):
    for _ in range(n):
        if x % 3 == 2:
            return False
        x //= 3
    return True


bad = n = ncand = 0
M24 = P3[24]
for dd in [2, 6, 10, 13, 17, 21]:
    for K in range(P3[9]):
        n += 1
        if quietN(pow(4, K, M24), 24) and quietN(pow(4, K + dd, M24), 24):
            ncand += 1
            if quiet(4 ** K) and quiet(4 ** (K + dd)):
                bad += 1
check("no_shadow_pair (dead list, K < 3^9: %d pairs, %d pass the 24-column filter)" % (n, ncand),
      bad == 0, bad)

# lower_half_of_quiet: a multiplier with a quiet nonzero multiple lies in no upper half
bad = 0
for (m, y) in [(4, 1), (64, 4), (256, 1), (1024, 4961182), (64, 12), (64, 36)]:
    if not quiet(m * y) or some_half(m):
        bad += 1
check("lower_half_of_quiet", bad == 0, bad)

# ---------------------------------------------------------------- 3. live distance 3
def c64_seq(y, ncols):
    """R4C's carries of 64 * y: col j = d j + d (j-2) + 2 d (j-3) (digits below 0 count 0)"""
    def col(j):
        if j == 0:
            return d(0, y)
        if j == 1:
            return d(1, y)
        if j == 2:
            return d(2, y) + d(0, y)
        return d(j, y) + d(j - 2, y) + 2 * d(j - 3, y)
    c = [0]
    for j in range(ncols):
        c.append((col(j) + c[j]) // 3)
    return c


bad = n = 0
for y in range(0, P3[11]):          # every y, not only quiet ones
    n += 1
    c = c64_seq(y, 20)
    rhs = (d(0, y) != 2 and d(1, y) != 2 and d(2, y) + d(0, y) != 2 and
           all((d(i + 3, y) + d(i + 1, y) + 2 * d(i, y) + c[i + 3]) % 3 != 2 for i in range(0, 16)))
    if quiet(64 * y) != rhs:
        bad += 1
check("quiet_sixty_four_iff (all y < 3^11)", bad == 0, bad)

bad = n = 0
for y in Q12:
    if y % 3 == 1 and quiet(64 * y):
        n += 1
        if (tdigs(y) + [0, 0, 0])[:3] != [1, 1, 0]:
            bad += 1
check("sixty_four_start (%d quiet y < 3^12 with quiet 64y, y ≡ 1 [3])" % n, bad == 0, bad)
small = [y for y in range(100) if quiet(y) and quiet(64 * y)]
check("sixty_four_small", small == [0, 4, 12, 36], small)
check("receipts 64*4, 64*12, 64*36", quiet(64 * 4) and quiet(64 * 12) and quiet(64 * 36))
check("families", all(quiet(64 * (4 * P3[k])) and quiet(64 * (12 * P3[k])) and quiet(64 * (36 * P3[k]))
                     for k in range(0, 30)))

# ---------------------------------------------------------------- 4. cube law
def cubeY(u):
    """the Lean form u * (1 + 3 u + u * (3 u)) = u + 3 u^2 + 3 u^3"""
    return u * (1 + 3 * u + u * (3 * u))


bad = 0
for u in range(0, 500):
    if (1 + 3 * u) ** 3 != 1 + 9 * cubeY(u) or cubeY(u) != u + 3 * u * u + 3 * u * u * u:
        bad += 1
check("cube_one (u < 500, Lean form)", bad == 0, bad)
bad = n = 0
for u in Q12:
    n += 1
    if quiet(((1 + 3 * u) ** 3)) != quiet(cubeY(u)):
        bad += 1
    if quiet(1 + 3 * u) != quiet(u):
        bad += 1
check("cube_quiet_of_one / quiet_one_add_three (quiet u < 3^12: %d)" % n, bad == 0, bad)
bad = 0
for v in range(0, 300):
    if quiet((3 * v) ** 3) != quiet(v ** 3):
        bad += 1
check("cube_quiet_of_zero (v < 300)", bad == 0, bad)

cube_list = [0, 1, 3, 9, 10, 13, 27, 28, 30, 39, 81, 82, 84, 90, 117, 121]
small_cubes = [y for y in range(243) if quiet(y) and quiet(y ** 3)]
check("cube_small", small_cubes == cube_list, small_cubes)

bad = n = n2 = 0
for y in Q14:
    if quiet(y) and quiet(y ** 3) and d(0, y) == 1 and d(1, y) == 1:
        n += 1
        if d(2, y) != 1:
            bad += 1
        elif d(3, y) == 1:
            n2 += 1
            if d(4, y) != 1:
                bad += 1
check("cube_force / cube_force' (quiet y < 3^14 with quiet cube starting 11: %d, then 1111: %d)" % (n, n2),
      bad == 0, bad)

bad = 0
for t in range(0, 400):
    if quiet(4 ** (1 + 9 * t)) and quiet(4 ** (3 * (1 + 9 * t))):
        bad += 1
check("cube_shadow_nine (t < 400)", bad == 0, bad)

print()
print("MATCH:", MATCH, " MISMATCH:", MISMATCH)
if EXAMPLES:
    print("counterexamples:", EXAMPLES)
sys.exit(1 if MISMATCH else 0)

#!/usr/bin/env python3
"""r4c_check.py — exact-arithmetic cross-check of r4c_transducers.lean (selector round r4c).

Digit convention of the lane: d p x = x / 3^p % 3 (LSB-indexed ternary digit); digits below
column 0 are 0.  quiet x : no digit of x equals 2.

Every universal theorem of r4c_transducers.lean is translated to Python and tested on large
samples with exact integers.  The script prints one MATCH/MISMATCH line per theorem and a final
summary.  Run with `python3 -I r4c_check.py`.
"""
import sys

# ---------------------------------------------------------------- digits


def d(i, x):
    return (x // 3 ** i) % 3 if i >= 0 else 0


def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def ter(x):
    s = ''
    while x:
        s = str(x % 3) + s
        x //= 3
    return s or '0'


NCOL = 60  # columns evaluated for the transducers (far above every number tested)

# ---------------------------------------------------------------- the transducers


def col16(y, j):
    return d(j, y) + 2 * d(j - 1, y) + d(j - 2, y)


def col64(y, j):
    return d(j, y) + d(j - 2, y) + 2 * d(j - 3, y)


def run(col, y, n=NCOL):
    """carries c[0..n-1] and output digits e[0..n-1] of the transducer."""
    c = [0]
    e = []
    for j in range(n):
        s = col(y, j) + c[j]
        e.append(s % 3)
        c.append(s // 3)
    return e, c


def c16(y, j):
    return run(col16, y)[1][j]


def c64(y, j):
    return run(col64, y)[1][j]


# ---------------------------------------------------------------- bookkeeping

results = []


def check(name, ok, tested):
    results.append((name, ok, tested))
    print('%-9s %-58s tested %d' % ('MATCH' if ok else 'MISMATCH', name, tested))


def first_bad(condition, xs):
    for x in xs:
        if not condition(x):
            return x
    return None


Y20K = range(20000)
YQ16 = [y for y in range(3 ** 16) if quiet(y)]          # all quiet y < 3^16
YQ14 = [y for y in range(3 ** 14) if quiet(y)]
YQ12 = [y for y in range(3 ** 12) if quiet(y)]

# ---------------------------------------------------------------- 2. multiplication by 16

# digit_mul_sixteen / digit_mul_sixteen_zero / _one / _two : all y < 20000, columns < 40
bad = 0
tested = 0
for y in Y20K:
    e, c = run(col16, y)
    z = 16 * y
    for j in range(40):
        tested += 1
        lhs = d(j, z)
        if j == 0:
            rhs = d(0, y)
        elif j == 1:
            rhs = (d(1, y) + 2 * d(0, y)) % 3
        else:
            rhs = (d(j, y) + 2 * d(j - 1, y) + d(j - 2, y) + c[j]) % 3
        if lhs != rhs or lhs != e[j] or lhs != (col16(y, j) + c[j]) % 3:
            bad += 1
check('digit_mul_sixteen (+_zero, _one, _two), all y < 20000', bad == 0, tested)

# c16_succ_two / c16_one / c16_two : carry law, all y < 20000
bad = 0
tested = 0
for y in Y20K:
    e, c = run(col16, y)
    tested += 1
    if c[1] != 0 or c[2] != (d(1, y) + 2 * d(0, y)) // 3:
        bad += 1
    for i in range(35):
        if c[i + 3] != (d(i + 2, y) + 2 * d(i + 1, y) + d(i, y) + c[i + 2]) // 3:
            bad += 1
check('c16_succ_two, c16_one, c16_two (carry law), all y < 20000', bad == 0, tested)

# c16_le_one : quiet y -> every carry of 16*y is 0 or 1
bad = sum(1 for y in YQ16 if max(run(col16, y)[1]) > 1)
check('c16_le_one (carry bound), quiet y < 3^16', bad == 0, len(YQ16))

# sixteen_decomp : 16 (y mod 3^(i+2)) = E16 (i+2) + 3^(i+2) (c16 (i+2) + 5 d(i+1) + d i)


def E(col, y, n):
    e, _ = run(col, y)
    return sum(e[j] * 3 ** j for j in range(n))


bad = 0
tested = 0
for y in Y20K:
    for i in range(12):
        tested += 1
        if 16 * (y % 3 ** (i + 2)) != E(col16, y, i + 2) + 3 ** (i + 2) * (c16(y, i + 2) + 5 * d(i + 1, y) + d(i, y)):
            bad += 1
check('sixteen_decomp (exact decomposition), y < 20000, i < 12', bad == 0, tested)

# loud_above_lone_one : quiet y, d t = 1, d(t+1) = d(t+2) = 0  ->  digit 2 at t+1 or t+2 of 16*y
bad = 0
tested = 0
for y in YQ12:
    e, c = run(col16, y)
    for t in range(14):
        if d(t, y) == 1 and d(t + 1, y) == 0 and d(t + 2, y) == 0:
            tested += 1
            if not (e[t + 1] == 2 or e[t + 2] == 2):
                bad += 1
check('loud_above_lone_one, quiet y < 3^12, t < 14', bad == 0, tested)

# top_column : nonzero quiet y has a top column t with d t = 1 and zeros above


def top_column(y):
    """the highest column carrying a nonzero digit"""
    t, x, n = 0, y, 0
    while x:
        if x % 3 != 0:
            t = n
        x //= 3
        n += 1
    return t


bad = 0
tested = 0
for y in YQ16:
    if y == 0:
        continue
    tested += 1
    t = top_column(y)
    if d(t, y) != 1 or any(d(j, y) != 0 for j in range(t + 1, t + 6)):
        bad += 1
check('top_column, nonzero quiet y < 3^16', bad == 0, tested)

# sixteen_quiet_iff_zero : quiet y -> (quiet (16 y) <-> y = 0)
bad = sum(1 for y in YQ16 if quiet(16 * y) != (y == 0))
check('sixteen_quiet_iff_zero (rigidity), quiet y < 3^16', bad == 0, len(YQ16))
print('          quiet y < 3^16 with quiet (16 y): %d (y = 0 only)' %
      sum(1 for y in YQ16 if quiet(16 * y)))

# sixteen_window_iff : quiet y -> quiet (16 y) <-> no window (1,0,0,0)


def has1000(y):
    return any(d(i, y) == 1 and d(i + 1, y) == 0 and d(i + 2, y) == 0 and d(i + 3, y) == 0
               for i in range(25))


bad = sum(1 for y in YQ16 if quiet(16 * y) != (not has1000(y)))
check('sixteen_window_iff (four-digit form), quiet y < 3^16', bad == 0, len(YQ16))

# no_gap_two_powers / three_powers_false
bad = sum(1 for K in range(400) if quiet(4 ** K) and quiet(4 ** (K + 2)))
check('no_gap_two_powers (and three_powers_false), K < 400', bad == 0, 400)

# ---------------------------------------------------------------- 3. multiplication by 64

bad = 0
tested = 0
for y in Y20K:
    e, c = run(col64, y)
    z = 64 * y
    for j in range(40):
        tested += 1
        lhs = d(j, z)
        if j == 0:
            rhs = d(0, y)
        elif j == 1:
            rhs = d(1, y)
        elif j == 2:
            rhs = (d(2, y) + d(0, y)) % 3
        else:
            rhs = (d(j, y) + d(j - 2, y) + 2 * d(j - 3, y) + c[j]) % 3
        if lhs != rhs or lhs != (col64(y, j) + c[j]) % 3:
            bad += 1
check('digit_mul_sixty_four (+_zero, _one, _two, _succ), all y < 20000', bad == 0, tested)

bad = 0
tested = 0
for y in Y20K:
    e, c = run(col64, y)
    tested += 1
    if c[1] != 0 or c[2] != 0 or c[3] != (d(2, y) + d(0, y)) // 3:
        bad += 1
    for i in range(35):
        if c[i + 4] != (d(i + 3, y) + d(i + 1, y) + 2 * d(i, y) + c[i + 3]) // 3:
            bad += 1
check('c64_one, c64_two, c64_three, c64_succ_three (carry law), y < 20000', bad == 0, tested)

bad = 0
tested = 0
for y in Y20K:
    for i in range(11):
        tested += 1
        if 64 * (y % 3 ** (i + 3)) != E(col64, y, i + 3) + 3 ** (i + 3) * (
                c64(y, i + 3) + 21 * d(i + 2, y) + 7 * d(i + 1, y) + 2 * d(i, y)):
            bad += 1
check('sixty_four_decomp (exact decomposition), y < 20000, i < 11', bad == 0, tested)

bad = sum(1 for y in YQ16 if max(run(col64, y)[1]) > 1)
check('c64_le_one (carry bound), quiet y < 3^16', bad == 0, len(YQ16))

# force64_all / sixty_four_loud_of_ten


def forced(y, k):
    return (d(3 * k, y) == 1 and d(3 * k + 1, y) == 0 and d(3 * k + 2, y) == 0 and c64(y, 3 * k + 2) == 0
            and d(3 * k + 3, y) == 1 and c64(y, 3 * k + 4) == 1 and d(3 * k + 4, y) == 0
            and c64(y, 3 * k + 5) == 0)


bad = 0
tested = 0
blocks = 0
for y in YQ14:
    if d(0, y) == 1 and d(1, y) == 0:
        tested += 1
        if quiet(64 * y):
            bad += 1
        else:
            # a block k is forced as long as 64*y is quiet up to column 3k+4 (the columns the
            # forcing of the block reads); check every such block
            e, _ = run(col64, y)
            for k in range(5):
                if all(x != 2 for x in e[:3 * k + 5]):
                    blocks += 1
                    if not forced(y, k):
                        bad += 1
check('sixty_four_loud_of_ten (d0=1,d1=0 -> 64y loud), quiet y < 3^14', bad == 0, tested)
print('          forced blocks checked below the first loud column: %d' % blocks)

# loud_succ_three : K % 3 = 0, quiet 4^K -> 4^(K+3) loud ; plus the unconditional sample
bad = sum(1 for K in range(0, 600, 3) if quiet(4 ** K) and quiet(4 ** (K + 3)))
check('loud_succ_three (distance-3 law), K < 600, K = 0 mod 3', bad == 0, 200)
print('          quiet y < 3^16 with quiet (64 y): %d' % sum(1 for y in YQ16 if quiet(64 * y)))

# ---------------------------------------------------------------- 4. the survivor tree


def quietN(n, r):
    return all(d(q, 4 ** r) != 2 for q in range(n))


def surv(level):
    return [r for r in range(3 ** (level - 1)) if quietN(level, r)]


bad = 0
tested = 0
for n in range(0, 7):
    S = set(surv(n + 3))
    for r in S:
        tested += 1
        if r + 1 in S and r + 2 in S:
            bad += 1
check('no_three_survivors, levels n+3 for n <= 6 (all members)', bad == 0, tested)

bad = 0
tested = 0
for n in range(0, 7):
    S = set(surv(n + 3))
    for r in S:
        if r + 2 in S:
            tested += 1
            if not (d(n + 1, 4 ** r) == 1 or d(n + 2, 4 ** r) == 1):
                bad += 1
check('surv_gap_two (top_digit), levels n+3 for n <= 6 (all pairs)', bad == 0, tested)

# top_digit in general: window conditions -> d m = 1 or d (m+1) = 1
bad = 0
tested = 0
for y in range(3 ** 12):
    if d(0, y) != 1:
        continue
    e, c = run(col16, y, 20)
    for m in range(15):
        if all(d(j, y) != 2 for j in range(m + 2)) and all(e[j] != 2 for j in range(m + 2)):
            tested += 1
            if not (d(m, y) == 1 or d(m + 1, y) == 1):
                bad += 1
check('top_digit (general form), y < 3^12 with d0 = 1, m < 15', bad == 0, tested)

# ---------------------------------------------------------------- 5. receipts

ok = all(((all(d(p, 16 * y) != 2 for p in range(9))) == (y == 0))
         for y in range(501) if all(d(p, y) != 2 for p in range(9)))
check('sixteen_instances (y < 501)', ok, 501)
acc = [y for y in range(100) if all(d(p, y) != 2 for p in range(5))
       and all(d(p, 64 * y) != 2 for p in range(8))]
check('sixty_four_instances (y < 100: 0, 4, 12, 36)', acc == [0, 4, 12, 36], 100)
ok = (quiet(16 * 0) and not quiet(16 * 1) and not quiet(16 * 4)
      and not quiet(64 * 1) and quiet(64 * 4))
check('receipts: quiet (16*0), loud 16, 64, 16*4; quiet 256', ok, 5)

# ---------------------------------------------------------------- refuted forms

# (a) the digit in column i+3 of 16*y is not a function of the four digits (d i, ..., d (i+3))
y1, y2 = 27, 31
w = [d(i, y1) for i in range(2, 6)]
ok = (w == [d(i, y2) for i in range(2, 6)] and d(5, 16 * y1) != d(5, 16 * y2)
      and quiet(y1) and quiet(y2))
check('REFUTED column law from a 4-window: y=27, y=31 share window %s, digits %d vs %d' %
      (w, d(5, 16 * y1), d(5, 16 * y2)), ok, 1)
# (b) no window predicate of any length characterises quiet (64 y): windows of 1 occur in 12
ok = True
for L in range(1, 12):
    b1 = set(tuple(d(i + k, 1) for k in range(L)) for i in range(4))
    b12 = set(tuple(d(i + k, 12) for k in range(L)) for i in range(6))
    ok = ok and b1 <= b12
ok = ok and (not quiet(64 * 1)) and quiet(64 * 12)
check('REFUTED window criterion for 64 (y=1 vs y=12, lengths 1..11)', ok, 11)
# (c) the forced pattern needs quietness of y: y = 46
ok = (d(0, 46) == 1 and d(1, 46) == 0 and not quiet(46) and quiet(64 * 46))
check('REFUTED unconditional form of sixty_four_loud_of_ten: y = 46', ok, 1)

# ---------------------------------------------------------------- summary

mismatches = sum(1 for _, ok, _ in results if not ok)
print('TOTAL: %d checks, %d MATCH, %d MISMATCH' % (len(results), len(results) - mismatches, mismatches))
sys.exit(1 if mismatches else 0)

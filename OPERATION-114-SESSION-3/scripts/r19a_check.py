#!/usr/bin/env python3
"""Exact-arithmetic cross-check for OPERATION-114-SESSION-3/lean/rA19a_quietarith.lean (seat r19a).

Run with `python3 -I r19a_check.py`.  Every integer is exact.  Conventions of the lane:
d p x = x // 3 ** p % 3; quiet x := no digit 2; pairs x y p = #{(a, b) : d a x = 1, d b y = 1,
a + b = p}; raw x y p = Σ_{a+b=p} d a x * d b y; car x y n = the carry into column n of x * y
(car 0 = 0, car (n+1) = (raw n + car n) // 3); noSharedDiff x y := there are no i, j, k > 0
with digits 1 of x in columns i, i + k and digits 1 of y in columns j, j + k.

Checked statements (MATCH / MISMATCH counters):
  1. quiet (2 * x) <-> x = 0 on all quiet x < 200000; the digit form at the lowest digit 1.
  2. d p (x + y) = d p x + d p y (sum law) and quiet (x + y) <-> no shared column on 400000
     random pairs of quiet numbers < 200000.
  3. quiet (x * x) <-> x = 0 or x = 3 ^ a on all quiet x < 200000; the digit form (two lowest
     digits 1 in a0 < a1 give d (a0 + a1) (x * x) = 2); the cube counterexample.
  4. odd_even_exponents and quiet_square_root on every K < 3 ^ 12 (the loud K are recognised by a
     digit 2 within the first 43 columns through modular arithmetic; the others are computed);
     the ErdosTernary2 dictionary and the consecutive-powers law for n < 400; the power-of-4 forms.
  5. The digit law d n (x * y) = (raw n + car n) % 3 on 200000 random pairs (not necessarily quiet);
     the product law, two_pairs_kill, least_double_digit, the filter-length form of pairs and the
     difference form on 200000 random quiet pairs.
  6. quiet (4 * x) <-> no adjacent digits 1 on all quiet x < 200000; four_mul_two_iff; the carry.
  7. quiet (3 ^ a * x) <-> quiet x; the shifted-sum law; the count 2 ^ n of quiet numbers below
     3 ^ n; the Cantor form; the binary-string form.
  8. The refuted forms with their smallest counterexamples (a smaller one would be a MISMATCH of
     the "smallest" claim).
"""
import random
import sys

random.seed(190114)
MATCH = 0
MISMATCH = 0
FIRST = {}
NAMES = {}


def check(name, cond, info=None):
    global MATCH, MISMATCH
    NAMES[name] = NAMES.get(name, 0) + 1
    if cond:
        MATCH += 1
    else:
        MISMATCH += 1
        if name not in FIRST:
            FIRST[name] = info


def d(p, x):
    return x // 3 ** p % 3


def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def tri(x):
    s = ''
    while x:
        s = str(x % 3) + s
        x //= 3
    return s or '0'


def digits(x, n=None):
    if n is None:
        n = max(x.bit_length() * 2, 1)
    return [d(p, x) for p in range(n)]


def pairs(x, y, p):
    """Number of pairs (a, b) with d a x = d b y = 1 and a + b = p."""
    return sum(1 for i in range(p + 1) if d(i, x) == 1 and d(p - i, y) == 1)


def pairs_filter(x, y, p):
    """The task's formulation: the length of the filtered range."""
    return len([i for i in range(p + 1) if d(i, x) == 1 and d(p - i, y) == 1 and p - i < p + 1])


def raw(x, y, p):
    return sum(d(i, x) * d(p - i, y) for i in range(p + 1))


def carries(x, y, n):
    """car 0 .. car n."""
    car = [0]
    for j in range(n):
        car.append((raw(x, y, j) + car[-1]) // 3)
    return car


def top(x):
    return max([p for p in range(60) if d(p, x) != 0], default=-1)


def no_shared_diff(x, y):
    A = [i for i in range(40) if d(i, x) == 1]
    B = [j for j in range(40) if d(j, y) == 1]
    for i in A:
        for i2 in A:
            if i2 > i:
                k = i2 - i
                if any(d(j, y) == 1 and d(j + k, y) == 1 for j in B):
                    return False
    return True


LIMIT = 200000
QUIET = [x for x in range(LIMIT) if quiet(x)]
print('quiet numbers below', LIMIT, ':', len(QUIET))

# ---------------------------------------------------------------- 1. law 1
for x in QUIET:
    check('law1 quiet (2x) <-> x = 0', quiet(2 * x) == (x == 0), x)
    if x:
        a = min(p for p in range(40) if d(p, x) == 1)
        check('law1 digit form at the lowest digit 1',
              all(d(q, x) == 0 for q in range(a)) and d(a, 2 * x) == 2, x)
small = [x for x in range(1000) if quiet(2 * x) != (x == 0)]
check('law1 without quiet x: smallest counterexample x = 2', small[:1] == [2] and quiet(4), small[:3])

# ---------------------------------------------------------------- 2. law 2
for _ in range(400000):
    x = random.choice(QUIET)
    y = random.choice(QUIET)
    T = top(x) + top(y) + 2
    check('law2 sum never carries', all(d(p, x + y) == d(p, x) + d(p, y) for p in range(T)), (x, y))
    rhs = all(not (d(p, x) == 1 and d(p, y) == 1) for p in range(T))
    check('law2 quiet (x + y) <-> no shared column', quiet(x + y) == rhs, (x, y))
small = [(x, y) for x in range(40) for y in range(40) if quiet(x)
         and quiet(x + y) != all(not (d(p, x) == 1 and d(p, y) == 1) for p in range(10))]
check('law2 without quiet y: smallest counterexample (0, 2)',
      small[:1] == [(0, 2)] and not quiet(2), small[:3])

# ---------------------------------------------------------------- 3. law 3
POW3 = [3 ** a for a in range(12)]
for x in QUIET:
    check('law3 quiet (x * x) <-> x = 0 or x = 3 ^ a', quiet(x * x) == (x == 0 or x in POW3), x)
    ones = [p for p in range(12) if d(p, x) == 1]
    if len(ones) >= 2:
        a0, a1 = ones[0], ones[1]
        check('law3 digit form at the two lowest digits 1',
              d(a0 + a1, x * x) == 2 and all(d(q, x) == 0 for q in range(a1) if q != a0), x)
    else:
        check('law3 at most one digit 1 -> quiet square', quiet(x * x), x)
small = [x for x in range(100) if quiet(x * x) != (x == 0 or x in POW3)]
check('law3 without quiet x: smallest counterexample x = 2', small[:1] == [2] and quiet(4), small[:3])
check('refuted cube law: 10 ^ 3 quiet, 10 not a power of 3',
      quiet(10 ** 3) and 10 != 0 and 10 not in POW3 and tri(10) == '101' and tri(1000) == '1101001')
small = [x for x in range(1000) if quiet(x) and quiet(x ** 3) and not (x == 0 or x in POW3)]
check('refuted cube law: smallest counterexample x = 10', small[:1] == [10], small[:3])

# ---------------------------------------------------------------- 4. receipts
for n in range(1, 400):
    if quiet(2 ** n):
        check('odd_even_exponents', not quiet(4 ** n), n)
    check('no two consecutive quiet powers of 2',
          not (quiet(2 ** n) and quiet(2 ** (n + 1))), n)
    # ErdosTernary2 dictionary: noTernaryTwo (2 ^ n) = false <-> not quiet
    def no_two(m):
        while m:
            if m % 3 == 2:
                return False
            m //= 3
        return True
    check('erdos dictionary n >= 9', (n < 9) or (no_two(2 ** n) == quiet(2 ** n)), n)
    if n % 2 == 0 and n >= 2:
        k = n // 2
        check('no quiet double of a power of 4', not (quiet(4 ** k) and quiet(2 * 4 ** k)), k)
M43 = 3 ** 43
direct = []
for K in range(3 ** 12):
    r = pow(4, K, M43)
    loud = False
    for _ in range(43):
        if r % 3 == 2:
            loud = True
            break
        r //= 3
    if not loud:
        direct.append(K)
for K in direct:
    q4 = quiet(4 ** K)
    check('quiet_square_root on the quiet K < 3 ^ 12',
          (not q4) or (K == 0 or not quiet(2 ** K)), K)
    if q4:
        check('odd_even_exponents at the quiet K', K == 0 or not quiet(2 ** K), K)
check('quiet exponents K < 3 ^ 12 are 0, 1, 4', sorted(direct) == [0, 1, 4] and
      [K for K in direct if quiet(4 ** K)] == [0, 1, 4], direct)
check('quiet_square_root without K = 0 is false at K = 0', quiet(4 ** 0) and quiet(2 ** 0))
for K in range(12):
    check('R4C form: no quiet 16 * 4 ^ K', not (quiet(4 ** K) and quiet(16 * 4 ** K)), K)
    check('R15D form for K < 12', K == 0 or not (quiet(4 ** K) and quiet(4 * 4 ** K)), K)

# ---------------------------------------------------------------- 5. the product law
for _ in range(200000):
    x = random.randrange(0, LIMIT)
    y = random.randrange(0, LIMIT)
    n = random.randrange(0, 20)
    car = carries(x, y, n)[n]
    check('digit law of the product (all x, y)', d(n, x * y) == (raw(x, y, n) + car) % 3, (x, y, n))
for _ in range(200000):
    x = random.choice(QUIET)
    y = random.choice(QUIET)
    T = top(x) + top(y) + 2
    ps = [pairs(x, y, p) for p in range(T)]
    if max(ps) <= 1:
        check('product law: at most one pair per column -> quiet', quiet(x * y), (x, y))
    p = next((i for i, v in enumerate(ps) if v >= 2), None)
    if p is not None:
        check('least_double_digit', d(p, x * y) == ps[p] % 3, (x, y, p))
        if ps[p] == 2:
            check('two_pairs_kill', d(p, x * y) == 2, (x, y, p))
        if quiet(x * y):
            check('refuted converse: a quiet product with a double column is recorded', True, (x, y))
    check('pairs is the filter length', all(pairs(x, y, p) == pairs_filter(x, y, p) for p in range(T)),
          (x, y))
    check('pairs equals the raw column sum', all(pairs(x, y, p) == raw(x, y, p) for p in range(T)),
          (x, y))
    check('difference form', (max(ps) <= 1) == no_shared_diff(x, y), (x, y))
small = None
for x in QUIET:
    if x > 400:
        break
    for y in QUIET:
        if y > 400:
            break
        if quiet(x * y) and any(pairs(x, y, p) >= 2 for p in range(top(x) + top(y) + 2)):
            if small is None:
                small = (x, y)
check('refuted iff form: smallest counterexample (253, 271)',
      small == (253, 271) and pairs(253, 271, 5) == 3 and d(5, 253 * 271) == 0 and
      tri(253) == '100101' and tri(271) == '101001' and tri(253 * 271) == '10111001101', small)
small = None
for x in QUIET:
    if x > 300:
        break
    for y in QUIET:
        if y > 300:
            break
        T = top(x) + top(y) + 2
        ps = [pairs(x, y, p) for p in range(T)]
        p = next((i for i, v in enumerate(ps) if v >= 2), None)
        if p is not None and d(p, x * y) != 2:
            if small is None or (x + y, x, y) < (small[0] + small[1], small[0], small[1]):
                small = (x, y, p)
check("refuted 'digit 2 at the least double column': smallest counterexample (31, 37, 3)",
      small == (31, 37, 3) and pairs(31, 37, 3) == 3 and d(3, 31 * 37) == 0 and d(4, 31 * 37) == 2,
      small)

# ---------------------------------------------------------------- 6. law 6
for x in QUIET:
    rhs = all(not (d(p, x) == 1 and d(p + 1, x) == 1) for p in range(12))
    check('law6 quiet (4x) <-> no adjacent digits 1', quiet(4 * x) == rhs, x)
    check('law6 digit law and carry',
          d(0, 4 * x) == d(0, x) and all(d(p + 1, 4 * x) == (d(p, x) + 0 + d(p + 1, x)) % 3
                                         for p in range(11)), x)
    check('four_mul_two_iff', all((d(i + 1, 4 * x) == 2) == (d(i, x) == 1 and d(i + 1, x) == 1)
                                  for i in range(11)), x)
small = [x for x in range(60) if quiet(4 * x) != all(not (d(p, x) == 1 and d(p + 1, x) == 1)
                                                    for p in range(8))]
check('law6 without quiet x: smallest counterexample x = 2', small[:1] == [2], small[:3])

# ---------------------------------------------------------------- 7. closure receipts
for _ in range(100000):
    x = random.choice(QUIET)
    y = random.choice(QUIET)
    a = random.randrange(0, 8)
    check('closure quiet (3 ^ a * x) <-> quiet x', quiet(3 ** a * x) == quiet(x), (x, a))
    rhs = all(not (d(p, x) == 1 and d(p + a, y) == 1) for p in range(14))
    check('closure shifted sum', quiet(3 ** a * x + y) == rhs, (x, y, a))
for n in range(10):
    cnt = sum(1 for x in range(3 ** n) if quiet(x))
    check('closure count of quiet numbers below 3 ^ n is 2 ^ n', cnt == 2 ** n, n)
    for x in range(3 ** n):
        cantor = all(d(p, x) <= 1 for p in range(n))
        check('closure Cantor form below 3 ^ n', quiet(x) == cantor, (n, x))
for n in range(11):
    for v in range(2 ** n):
        s = [(v >> i) & 1 for i in range(n)]
        x = sum(b * 3 ** i for i, b in enumerate(s))
        check('closure bval form', quiet(x) and (x < 3 ** n), (n, v))
BVAL = set()
for n in range(9):
    for v in range(2 ** n):
        BVAL.add(sum(((v >> i) & 1) * 3 ** i for i in range(n)))
for x in range(2000):
    check('closure quiet <-> value of a digit string', quiet(x) == (x in BVAL), x)

# ---------------------------------------------------------------- summary
for name in sorted(NAMES):
    print(f'  {NAMES[name]:>8}  {name}' + (f'   FIRST MISMATCH {FIRST[name]}' if name in FIRST else ''))
print(f'MATCH {MATCH}  MISMATCH {MISMATCH}')
sys.exit(1 if MISMATCH else 0)

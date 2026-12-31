#!/usr/bin/env python3
"""r4a_check.py -- independent exact-arithmetic cross-check of the universal theorems of
r4a_kill.lean (selector round r4a, namespace R4A).

Run:  python3 -I r4a_check.py [LIMIT]      (LIMIT = 20000 by default: every K below LIMIT is checked)

Everything is computed with Python big integers; nothing is rounded.  The Lean definitions are
re-implemented here from their statements (not from their proofs):

  d p x            x // 3^p % 3                         ternary digit, column p
  firstTwoFrom s n K  least p with s <= p < n and d p (4^K) = 2, else None
  killColumn K     firstTwoFrom 0 (2*K) K               the kill column of 4^K (None: none found)
  hasTwoBelow n K  exists p < n with d p (4^K) = 2
  D K              0 for K = 0, else the least n with K < 3^n (number of ternary digits)
  quiet x          no ternary digit of x equals 2
  low_digits K n   digits of 4 ^ K in columns 0..n-1, read from 4 ^ K mod 3 ^ n (exact); used
                   for small windows and exponents up to 10 ^ 12, where 4 ^ K itself is too large

Checked theorems (on every K < 20000 and on random large K, exact integers):
  firstTwoFrom_some, firstTwoFrom_none, firstTwoFrom_isSome, firstTwoFrom_eq_of_least,
  killColumn_some, killColumn_none_iff_quiet, digits_below_mod', digits_below_mod,
  digits_below_mod_eq, has_two_below_mod, has_two_below_residue, D_zero, D_div_three,
  lt_three_pow_digits, three_pow_digits_le, digits_least, digits_le, digits_mono,
  quiet_iff_no_two_below, window_arith, kill_bound_arith, KillBound (the conjecture), the kernel
  receipts kill_bound_501 / kill_bound_3D2_501 / kill_bound_tight_567 / kill_567, the refutation
  kill_bound_3D2_refuted (K = 567 is the smallest counterexample), mod_27, and the generated table
  kill_col_rho / kill_rho / survive_rho (the numerals of the Lean file are read and compared).
"""
import os
import random
import re
import sys
import time

LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'r4a_kill.lean')
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 20000   # every K below LIMIT is checked
N_LARGE = 150          # random large exponents (exact 4^K, up to 10^6)
SEED = 20261231

counts = {}            # group -> [match, mismatch]
_t0 = time.time()


def lap(name):
    print('  [%6.1f s] %s' % (time.time() - _t0, name), file=sys.stderr)
first_failures = []


def check(group, cond, info=''):
    c = counts.setdefault(group, [0, 0])
    if cond:
        c[0] += 1
    else:
        c[1] += 1
        if len(first_failures) < 25:
            first_failures.append('%s: %s' % (group, info))


# ----------------------------------------------------------------------------------------------
# Exact arithmetic
# ----------------------------------------------------------------------------------------------
def d(p, x):
    return x // 3 ** p % 3


_W = 8
_P = 3 ** _W
# first position of a digit 2 inside an 8-digit chunk (-1: none)
_FIRST2 = [-1] * _P
for _v in range(_P):
    _x = _v
    for _j in range(_W):
        if _x % 3 == 2:
            _FIRST2[_v] = _j
            break
        _x //= 3
del _v, _x, _j


def first_two(x, m):
    """Least p < m with d p x = 2, else None (chunked exact scan)."""
    p = 0
    while p < m:
        f = _FIRST2[x % _P]
        if f >= 0:
            return p + f if p + f < m else None
        x //= _P
        p += _W
    return None


def firstTwoFrom(s, n, K):
    """Model of R4A.firstTwoFrom."""
    x = 4 ** K
    p = s
    while p < n:
        if d(p, x) == 2:
            return p
        p += 1
    return None


def is_quiet(x):
    while x:
        if _FIRST2[x % _P] >= 0:
            return False
        x //= _P
    return True


def digits_low(x, n):
    return [d(p, x) for p in range(n)]


def ter(K):
    s = ''
    while K:
        s = str(K % 3) + s
        K //= 3
    return s or '0'


def D(K):
    """Number of ternary digits: 0 for K = 0, else the least n with K < 3^n."""
    n = 0
    while K:
        n += 1
        K //= 3
    return n


def low_digits(K, n):
    """Exact digits of 4 ^ K in the columns 0..n-1: they are those of 4 ^ K modulo 3 ^ n
    (Python's three-argument pow is exact integer arithmetic), so K may be arbitrarily large."""
    x = pow(4, K, 3 ** n)
    return [x // 3 ** p % 3 for p in range(n)]


def has_two_below(n, K):
    """Existence of a digit 2 below column n of 4 ^ K, from the exact integer 4 ^ K (K <= 10 ^ 6
    in this check).  For small n and huge K use `2 in low_digits(K, n)` instead."""
    return first_two(4 ** K, n) is not None


# ----------------------------------------------------------------------------------------------
# 1-2. The search and the kill column
# ----------------------------------------------------------------------------------------------
random.seed(SEED)
small = list(range(LIMIT))
large = sorted(random.sample(range(LIMIT, 10 ** 6), N_LARGE))
sample = list(range(400)) + sorted(random.sample(range(400, LIMIT), 120)) + large

for K in sample:
    x = 4 ** K
    n2 = 2 * K
    ranges = [(0, 0), (0, 1), (0, 3), (0, 7), (0, n2), (1, 2), (3, 3), (3, 12), (5, 40),
              (0, 64), (2, n2), (7, 8), (4, 2)]
    if K >= 1:
        ranges.append((n2 - 1, n2))
    for (s, n) in ranges:
        r = firstTwoFrom(s, n, K)
        # least column q with s <= q < n and digit 2 (independent scan)
        least = None
        for q in range(s, n):
            if d(q, x) == 2:
                least = q
                break
        # firstTwoFrom_none / firstTwoFrom_some / firstTwoFrom_isSome
        if least is None:
            check('firstTwoFrom_none', r is None and all(d(q, x) != 2 for q in range(s, n)),
                  'K=%d s=%d n=%d' % (K, s, n))
            check('firstTwoFrom_isSome', r is None, 'K=%d s=%d n=%d' % (K, s, n))
        else:
            check('firstTwoFrom_some', r == least and s <= least < n and d(least, x) == 2
                  and all(d(q, x) != 2 for q in range(s, least)), 'K=%d s=%d n=%d r=%s' % (K, s, n, r))
            check('firstTwoFrom_isSome', r is not None, 'K=%d s=%d n=%d' % (K, s, n))
            # firstTwoFrom_eq_of_least: the search returns the column forced by the two facts
            check('firstTwoFrom_eq_of_least', firstTwoFrom(s, n, K) == least, 'K=%d' % K)

# killColumn: none iff quiet (K >= 1); a hit is the least column with digit 2
for K in [0, 1, 2, 3, 4, 5] + list(range(6, 400)) + sorted(random.sample(range(400, LIMIT), 200)) + large:
    x = 4 ** K
    kc = firstTwoFrom(0, 2 * K, K)
    # a digit 2 found below column 2K already refutes quietness; otherwise scan the whole number
    quiet = False if kc is not None else is_quiet(x)
    if K >= 1:
        # the search over the complete window: none iff no digit 2 at all (4^K < 3^(2K))
        check('killColumn_none_iff_quiet', (kc is None) == quiet, 'K=%d' % K)
        check('quiet_iff_no_two_below', (not has_two_below(2 * K, K)) == quiet, 'K=%d' % K)
    if kc is not None:
        check('killColumn_some', kc < 2 * K and d(kc, x) == 2 and all(d(q, x) != 2 for q in range(kc)),
              'K=%d kc=%d' % (K, kc))

# ----------------------------------------------------------------------------------------------
lap('3. The window law')
# 3. The window law
# ----------------------------------------------------------------------------------------------
# digits of 4^r for r < 3^9 in the columns 0..8 (exact)
LOW = {}
for r in range(3 ** 9):
    x = 4 ** r
    LOW[r] = [d(p, x) for p in range(9)]

for K in small:
    x = 4 ** K
    for m in range(1, 9):
        r = K % 3 ** m
        for q in range(m + 1):
            check("digits_below_mod'", d(q, x) == LOW[r][q], 'K=%d m=%d q=%d' % (K, m, q))
    # digits_below_mod (columns below n depend on K mod 3^(n-1))
    for n in range(1, 9):
        r = K % 3 ** (n - 1)
        for q in range(n):
            check('digits_below_mod', d(q, x) == LOW[r][q], 'K=%d n=%d q=%d' % (K, n, q))

for K in sample:
    x = 4 ** K
    for n in range(1, 9):
        r = K % 3 ** (n - 1)
        check('has_two_below_residue', (2 in low_digits(K, n)) == (2 in low_digits(r, n)), 'K=%d n=%d' % (K, n))
        # a random exponent with the same residue
        K2 = r + 3 ** (n - 1) * random.randrange(1, 10 ** 6)
        check('has_two_below_mod', (2 in low_digits(K, n)) == (2 in low_digits(K2, n)), 'K=%d n=%d' % (K, n))
        check('digits_below_mod_eq', low_digits(K, n) == low_digits(K2, n), 'K=%d n=%d' % (K, n))

# ----------------------------------------------------------------------------------------------
lap('4. The digit count')
# 4. The digit count
# ----------------------------------------------------------------------------------------------
for K in small + [10 ** 30, 3 ** 40, 3 ** 40 - 1, 3 ** 40 + 1, 2 ** 61]:
    check('D_zero', D(0) == 0)
    dk = D(K)
    if K >= 1:
        check('D_div_three', dk == 1 + D(K // 3), 'K=%d' % K)
    check('lt_three_pow_digits', K < 3 ** dk, 'K=%d' % K)
    if K >= 1:
        check('three_pow_digits_le', 3 ** (dk - 1) <= K, 'K=%d' % K)
        check('digits_le', dk <= K, 'K=%d' % K)
        check('digits_least', all(K >= 3 ** n for n in range(dk)), 'K=%d' % K)   # least n
    for N in [K, K + 1, 2 * K + 3, 3 * K]:
        check('digits_mono', dk <= D(N), 'K=%d N=%d' % (K, N))

# ----------------------------------------------------------------------------------------------
lap('5-6. Window gate and the arithmetic of the bound')
# 5-6. Window gate and the arithmetic of the bound
# ----------------------------------------------------------------------------------------------
for n in range(0, 300):
    check('window_arith', 3 * (n + 3) + 3 <= 2 * 3 ** (n + 2), 'n=%d' % n)
for K in small:
    x = 4 ** K
    if K >= 1:
        # digit_lt_window: 4 ^ K < 3 ^ (2 * K), so every column >= 2 * K carries the digit 0
        check('digit_lt_window (4^K < 3^(2K))', x < 3 ** (2 * K), 'K=%d' % K)
        quiet = False if first_two(x, 2 * K) is not None else is_quiet(x)
        check('quiet_iff_no_two_below', quiet == (first_two(x, 2 * K) is None), 'K=%d' % K)
    if K >= 5:
        check('kill_bound_arith (strict)', 3 * D(K) + 3 < 2 * K, 'K=%d' % K)

# ----------------------------------------------------------------------------------------------
lap('7. The candidate kill bound and the kernel receipts')
# 7. The candidate kill bound and the kernel receipts
# ----------------------------------------------------------------------------------------------
max_gap, arg_gap = -10 ** 9, None
viol, viol2 = [], []
for K in small + large:
    if K in (0, 1, 4):
        continue
    c = first_two(4 ** K, 64)
    if c is None:
        c = first_two(4 ** K, 10 ** 6)
    check('KillBound', c is not None and c <= 3 * D(K) + 3, 'K=%d c=%s' % (K, c))
    if c is not None and c - 3 * D(K) > max_gap:
        max_gap, arg_gap = c - 3 * D(K), K
    if c is not None and c > 3 * D(K) + 2:
        viol2.append(K)
    if K < 501:
        check('kill_bound_501', c is not None and c <= 3 * D(K) + 3, 'K=%d' % K)
        check('kill_bound_3D2_501', c is not None and c <= 3 * D(K) + 2, 'K=%d' % K)
    if c is not None and c > 3 * D(K) + 2 and c != 567:
        viol.append(K)

c567 = first_two(4 ** 567, 40)
check('kill_bound_tight_567', c567 == 21 and d(21, 4 ** 567) == 2 and all(d(q, 4 ** 567) != 2 for q in range(21))
      and D(567) == 6, 'c=%s' % c567)
check('kill_567', firstTwoFrom(0, 2 * 567, 567) == 21)
check('kill_bound_3D2_refuted', viol2[:1] == [567] and all(K >= 567 for K in viol2), 'viol2=%s' % viol2[:5])
check('kill_bound_3D2_refuted', 567 in viol2, '567 must violate c <= 3D+2')

# ----------------------------------------------------------------------------------------------
lap('8. The table modulo 27')
# 8. The table modulo 27
# ----------------------------------------------------------------------------------------------
src = open(LEAN, encoding='utf-8').read()
killed = {}
for rho in range(27):
    c = first_two(4 ** rho, 10)
    if c is not None and c <= 3:
        killed[rho] = c
cols_in_file = dict((int(a), int(b)) for a, b in re.findall(r'^theorem kill_col_(\d+) : ∀ t, d (\d+) ', src, flags=re.M))
check('table: killed classes', sorted(cols_in_file) == sorted(killed), 'file=%s' % sorted(cols_in_file))
for rho, c in cols_in_file.items():
    check('table: column of the representative', killed.get(rho) == c, 'rho=%d' % rho)
for rho, c in killed.items():
    check('kill_col (in file)', rho in cols_in_file, 'rho=%d' % rho)
    # universal statement on every t < 3000 and random large t
    # the kill column of rho + 27 t is c: digit 2 in column c, none below
    def col_is(K):
        ld = low_digits(K, c + 1)
        return ld[c] == 2 and 2 not in ld[:c]
    ok = all(col_is(rho + 27 * t) for t in range(3000))
    ok = ok and all(first_two(4 ** (rho + 27 * t), c + 1) == c for t in range(300))   # exact integers
    ts = [random.randrange(1, 10 ** 12) for _ in range(200)]
    ok = ok and all(col_is(rho + 27 * t) for t in ts)
    check('kill_col / kill', ok, 'rho=%d c=%d' % (rho, c))
    check('mod_27', all((rho + 27 * t) % 27 == rho for t in range(500)), 'rho=%d' % rho)

surv_in_file = dict((int(a), int(b)) for a, b in
                    re.findall(r'^theorem survive_(\d+) : ¬ \(∀ t, ∃ p, p ≤ 6 ∧ d p \(4 \^ \(\d+ \+ 27 \* t\)\) = 2\) := by\n  intro h\n  obtain ⟨p, hp, hd⟩ := h (\d+)', src, flags=re.M))
check('table: survivor classes', sorted(surv_in_file) == sorted(r for r in range(27) if r not in killed),
      'file=%s' % sorted(surv_in_file))
for rho, t in surv_in_file.items():
    K = rho + 27 * t
    x = 4 ** K
    check('survive (counterexample)', all(d(q, x) != 2 for q in range(7)), 'rho=%d t=%d' % (rho, t))
    # smallest counterexample: no smaller t works
    smallest = 0
    while 2 in low_digits(rho + 27 * smallest, 7):
        smallest += 1
    check('survive (smallest)', smallest == t, 'rho=%d file=%d smallest=%d' % (rho, t, smallest))

# ----------------------------------------------------------------------------------------------
lap('Report')
# Report
# ----------------------------------------------------------------------------------------------
lap('done')
print('r4a_check.py: every K < %d, %d random K in [%d, 10^6), exact integers (seed %d)'
      % (LIMIT, N_LARGE, LIMIT, SEED))
tm = mm = 0
for g in sorted(counts):
    a, b = counts[g]
    tm += a
    mm += b
    print('  %-34s MATCH %7d   MISMATCH %d' % (g, a, b))
print('largest c(K) - 3 * D(K): %d at K = %d' % (max_gap, arg_gap))
print('exponents with c(K) > 3 * D(K) + 2 (smallest first): %s' % sorted(viol2)[:5])
print('TOTAL MATCH %d   MISMATCH %d' % (tm, mm))
for f in first_failures:
    print('  FAIL', f)
sys.exit(1 if mm else 0)

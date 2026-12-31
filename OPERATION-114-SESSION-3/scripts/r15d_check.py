#!/usr/bin/env python3
"""r15d_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA15d_adjacent.lean.

Seat r15d (selector round 15, seat d): no adjacent shadows beyond the paid pair.

Everything is plain Python integer arithmetic with the semantics of ℕ (run with `python3 -I`).  The
Lean definitions are mirrored one by one:

  d p x                 = x // 3 ** p % 3                              (spine.lean)
  quiet x               : no ternary digit of x equals 2               (R1D.quiet)
  level n + 1           : surv (n + 1) = the classes r < 3 ** n with 4 ^ r quiet in columns 0..n
  digitMod K p          = pow(4, K, 3 ** (p + 1)) // 3 ** p % 3        (R4C2.digitMod; = d p (4 ^ K))
  carry4 X p            = 4 * (X % 3 ** p) // 3 ** p                   (R10A.carry4)
  lift n r t            = r + t * 3 ** n                               (quiet_tree.lean)
  passState X p         = (X // 3 ** p) % 4 ; passAccepted X : every pass state is at most 1 (R9B)
  fib                   : fib 0 = 0, fib 1 = 1, fib (n + 2) = fib (n + 1) + fib n
  killFrom K s c        : the first column in s..s+c-1 with digitMod K = 2, else s + c
  NoAdjacentShadows     : for every K >= 1, not (quiet (4 ** K) and quiet (4 ** (K + 1)))

Digits of 4 ^ K are read from residues (binary modular exponentiation), so every K < 3 ** 13 is
reachable; the quiet exponents below 3 ** 16 are known to be exactly 0, 1, 4 (the survivor tree of
level 17 is recomputed here and its members below 3 ** 12 are checked with the exact integers).

Checks (each line prints MATCH / MISMATCH counts):
  1. the statement and its relations: `paid_pair`, `no_adjacent_iff_adjacent_ones` (all K < 3 ** 13),
     `no_adjacent_iff_cycle_rejection` and `cycle_rejection_of_no_adjacent` (all K < 3 ** 13 through
     the pass automaton on the exact integers), `no_adjacent_of_gate` (the conclusion on all
     1 <= K < 3 ** 13), `no_adjacent_below_501` (exact integers 4 ** K, K <= 501),
     `no_adjacent_below_three_pow_twelve` (all K < 3 ** 12);
  2. the pair tree for every level n + 1 with n <= 12 and every class of the level:
     `count_pairs_level` (and its refuted form at n = 0), `carry_new_column`, `digit_succ_top`,
     `lift_mem_iff`, `pair_lift_iff`, `pair_children` (and the refuted form at (n, r) = (2, 3)),
     `pair_child_digits`, `pair_parent` (and its refuted form at n = 0);
  3. the portrait on every pair of classes of level 14 (the classes below 3 ** 13) and on the paid
     pair: `mod_three_of_digit_one`, `quiet_pair_levels`, the finite-depth form of `pair_portrait`
     (residues, digits, levels, the loud neighbours and dead distances of the actual exponents,
     the residues mod 9, the tiling prefix of 4 ^ (r + 1), no Happy cell below the level);
  4. the receipts parsed from the Lean source: `record_pair_sixteen`, `pairs_thirteen` (the list of
     the 233 pairs against the survivor tree), `pairs_thirteen_die`, `pairs_thirteen_kill_table`,
     `mem_pairsThirteen_iff`.

Usage: python3 -I r15d_check.py [--fast]      (--fast: levels <= 9, K < 3 ** 9)
"""

import os
import re
import sys
import time

T0 = time.time()
FAST = '--fast' in sys.argv
NMAX = 8 if FAST else 13          # the levels tested: n + 1 for n <= NMAX (classes below 3 ** 13)
KEXP = 9 if FAST else 13          # the exponents tested: K < 3 ** KEXP
MATCH = {}
MISMATCH = {}
FAILS = []


def check(name, ok, info=''):
    if ok:
        MATCH[name] = MATCH.get(name, 0) + 1
    else:
        MISMATCH[name] = MISMATCH.get(name, 0) + 1
        if len(FAILS) < 20:
            FAILS.append(f"{name}: {info}")


def tick(msg):
    print(f"[{time.time() - T0:7.1f} s] {msg}", file=sys.stderr, flush=True)


# ---------------------------------------------------------------- the definitions

def dig(K, p):
    """Digit p of 4 ^ K through the residue modulo 3 ^ (p + 1)."""
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3


def quiet_below(K, n):
    return all(dig(K, p) != 2 for p in range(n))


def kill(K, cap):
    """First column with digit 2 in 4 ^ K below the cap, else None."""
    for p in range(cap):
        if dig(K, p) == 2:
            return p
    return None


def killFrom(K, s, c):
    if c == 0:
        return s
    if dig(K, s) == 2:
        return s
    return killFrom(K, s + 1, c - 1)


def quiet(K):
    """quiet (4 ^ K) for K >= 1: decided below column 2 K (R1C.quiet_iff_finite); K = 0 is quiet."""
    if K == 0:
        return True
    return kill(K, 2 * K) is None


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def carry4_res(K, p):
    """carry4 (4 ^ K) p from the residue of 4 ^ K modulo 3 ^ (p + 1)."""
    m = 3 ** p
    return 4 * (pow(4, K, 3 ** (p + 1)) % m) // m


def surv_level(L):
    """Ascending list of the classes r < 3 ^ L with 4 ^ r quiet in columns 0..L (surv (L + 1))."""
    cur = [0]
    for n in range(1, L + 1):
        P = 3 ** (n - 1)
        nxt = []
        for r in cur:
            for t in range(3):
                r2 = r + t * P
                if dig(r2, n) != 2:
                    nxt.append(r2)
        nxt.sort()
        cur = nxt
    return cur


def pairs_of(S):
    SS = set(S)
    return [r for r in S if r + 1 in SS]


def pass_state(X, p):
    return (X // 3 ** p) % 4


def pass_accepted_small(X):
    """passAccepted X for a small exact integer X (the states vanish above the digits of X)."""
    B = 0
    while 3 ** B <= X:
        B += 1
    return all(pass_state(X, p) <= 1 for p in range(B + 2))


def has_adjacent_ones(K, n):
    """Two adjacent digits 1 in columns 0..n of 4 ^ K."""
    return any(dig(K, p) == 1 and dig(K, p + 1) == 1 for p in range(n + 1))


def digits(K, n):
    """Digits of 4 ^ K in columns 0..n-1."""
    v = pow(4, K, 3 ** n)
    out = []
    for _ in range(n):
        out.append(v % 3)
        v //= 3
    return out


# ---------------------------------------------------------------- the Lean source

LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'rA15d_adjacent.lean')
src = open(LEAN).read() if os.path.exists(LEAN) else ''


def parse_list(defname):
    m = re.search(r'def ' + defname + r' : List(?: \(Nat × Nat\)| Nat) :=\s*\[(.*?)\]', src, re.S)
    if not m:
        return None
    body = m.group(1)
    if 'Nat × Nat' in m.group(0).split(':=')[0] or '(' in body:
        return [tuple(int(x) for x in p.split(',')) for p in re.findall(r'\((\s*\d+,\s*\d+)\)', body)]
    return [int(x) for x in re.findall(r'\d+', body)]


# ---------------------------------------------------------------- 1. the statement

tick("1. the statement and its relations")
check('paid_pair', quiet_below(0, 1) and not kill(0, 60) and not kill(1, 60), 'the paid pair')

quiet_exp = {}  # K -> quiet (4 ^ K), for K < 3 ** KEXP + 2
# the survivor tree of level 17 decides quietness below 3 ** 16: a quiet K is a member at every level
S16 = surv_level(16) if not FAST else surv_level(KEXP + 4)
S16set = set(S16)
for K in range(0, 3 ** KEXP + 2):
    if K in S16set:
        quiet_exp[K] = quiet(K)       # at most three members below 3 ** 13: exact integers
    else:
        quiet_exp[K] = False          # a digit 2 below column 16
check('quiet_exponents_below_3^13', sorted(K for K in quiet_exp if quiet_exp[K]) == [0, 1, 4],
      'the quiet exponents below 3 ** 13 are 0, 1, 4')

for K in range(0, 3 ** KEXP):
    pair = quiet_exp[K] and quiet_exp[K + 1]
    # NoAdjacentShadows at K (K >= 1) versus the adjacent-ones form
    if K >= 1:
        rhs = (not quiet_exp[K]) or has_adjacent_ones(K, 2 * K + 2 if K < 5 else 16)
        check('no_adjacent_iff_adjacent_ones', (not pair) == rhs, f'K = {K}')
    # the cycle rejection at m = K + 1: a quiet 4 ^ (K + 1) is accepted by the pass iff 4 ^ K is quiet
    lhs = quiet_exp[K + 1] and pass_accepted_small(4 ** (K + 1))
    check('no_adjacent_iff_cycle_rejection', lhs == pair, f'K = {K}')
    check('cycle_rejection_of_no_adjacent', (not lhs) or pair, f'K = {K}')
    # the conclusion of no_adjacent_of_gate on the range
    if K >= 1:
        check('no_adjacent_of_gate', not pair, f'K = {K}')
    check('no_adjacent_below_three_pow_twelve', (K >= 3 ** 12) or (K == 0) or (not pair), f'K = {K}')

# no_adjacent_below_501 with the exact integers
for K in range(1, 501):
    qk = all(d != 2 for d in digits(K, 2 * K))
    qk1 = all(d != 2 for d in digits(K + 1, 2 * (K + 1)))
    check('no_adjacent_below_501', not (qk and qk1), f'K = {K}')

# ---------------------------------------------------------------- 2. the pair tree

tick("2. the pair tree")
levels = {n: surv_level(n) for n in range(0, NMAX + 3)}
# the count at level 1 (n = 0): no pair, fib 1 = 1 (the refuted form)
check('count_pairs_level_refuted_n0', len(pairs_of(levels[0])) == 0 and fib(1) == 1, 'n = 0')
for n in range(1, NMAX + 1):
    Sn = levels[n]
    SSn = set(Sn)
    Pn = pairs_of(Sn)
    check('count_pairs_level', len(Pn) == fib(n + 1), f'n = {n}')
    Sn2 = set(levels[n + 1])
    for r in Sn:
        a, dl = dig(r, n + 1), dig(r, n)
        # carry_new_column, digit_succ_top
        check('carry_new_column', carry4_res(r, n + 1) == dl, f'n = {n}, r = {r}')
        check('digit_succ_top', dig(r + 1, n + 1) == (a + dl) % 3, f'n = {n}, r = {r}')
        for t in range(3):
            x = r + t * 3 ** n
            check('lift_mem_iff', (x in Sn2) == (dig(x, n + 1) != 2), f'n = {n}, r = {r}, t = {t}')
        if r + 1 in SSn:
            good = []
            for t in range(3):
                x = r + t * 3 ** n
                both = x in Sn2 and x + 1 in Sn2
                cond = (a + t) % 3 != 2 and (a + t + dl) % 3 != 2
                check('pair_lift_iff', both == cond, f'n = {n}, r = {r}, t = {t}')
                digits_form = t == (3 - a) % 3 or (dl == 0 and t == (4 - a) % 3)
                check('pair_child_digits', both == digits_form, f'n = {n}, r = {r}, t = {t}')
                if cond:
                    good.append(t)
            check('pair_children', len(good) == (2 if dl == 0 else 1), f'n = {n}, r = {r}')
            # the lift n r t + 1 is the lift of r + 1
            for t in range(3):
                check('lift_succ_commutes', (r + t * 3 ** n) + 1 == (r + 1) + t * 3 ** n, f'n, r, t')
# the refuted form of pair_children: the pair (3, 4) of level 3 (n = 2) has one child
r0, n0 = 3, 2
children0 = [t for t in range(3)
             if (r0 + t * 3 ** n0) in set(levels[n0 + 1]) and (r0 + t * 3 ** n0 + 1) in set(levels[n0 + 1])]
check('pair_children_refuted', children0 == [1] and r0 in set(levels[n0]) and r0 + 1 in set(levels[n0]),
      f'the pair (3, 4) at n = 2 has the children {children0}')
# the parents
for n in range(0, NMAX + 1):
    Sn1 = set(levels[n])
    for r in pairs_of(levels[n + 1]):
        par = (r % 3 ** n) in Sn1 and (r % 3 ** n + 1) in Sn1
        if n == 0:
            check('pair_parent_refuted_n0', r == 0 and not par, f'n = 0, r = {r}')
        else:
            check('pair_parent', par, f'n = {n}, r = {r}')

# ---------------------------------------------------------------- 3. the portrait

tick("3. the portrait of a pair")
dead = [6, 10, 13, 17, 21]
L = NMAX
SL = levels[L]
pairsL = pairs_of(SL)
for r in pairsL:
    # the class pair (r, r + 1) is quiet through column L; the actual exponents r, r + 1
    # mod_three_of_digit_one
    if dig(r, 1) == 0:
        check('mod_three_of_digit_one', r % 3 == 0, f'r = {r}')
    # the finite-depth portrait of the class
    ok = (r % 3 == 0 and dig(r, 1) == 0 and not has_adjacent_ones(r, L - 1))
    check('portrait_digits', ok, f'r = {r}')
    y = digits(r, L + 1)
    x = digits(r + 1, L + 1)
    check('portrait_digit_law', all(x[j] == (y[j] + y[j - 1]) % 3 for j in range(1, L + 1)), f'r = {r}')
    check('portrait_levels', all((r % 3 ** n) in set(levels[n]) for n in range(0, L + 1)) and
          all((r % 3 ** n + 1) in set(levels[n]) for n in range(1, L + 1)), f'r = {r}')
    check('quiet_pair_levels', all((r % 3 ** n) in set(levels[n]) for n in range(0, L + 1)) and
          all((r % 3 ** n + 1) in set(levels[n]) for n in range(1, L + 1)), f'r = {r}')
    if r >= 1:
        # the actual exponents r + j are loud for the forced neighbours
        for j in [-1, 2, 3] + dead:
            check('portrait_loud_neighbours', kill(r + j, 2 * (r + j) + 2) is not None, f'r = {r}, j = {j}')
        for j in [2] + dead:
            check('portrait_loud_neighbours', kill(r + 1 + j, 2 * (r + 1 + j) + 2) is not None, f'r = {r}, j = {j} (K + 1)')
        check('portrait_mod9', r % 9 not in (5, 6, 7) and r % 9 in (0, 3), f'r = {r}, r % 9 = {r % 9}')
        # the runs of 1s of 4 ^ (r + 1) below the level are even, except possibly the last (cut by the level)
        runs, c = [], 0
        for dg in x:
            if dg == 1:
                c += 1
            elif c:
                runs.append(c)
                c = 0
        if c:
            runs.append(c)
        check('portrait_tiling_prefix', all(run % 2 == 0 for run in runs[:-1]), f'r = {r}')
        # no Happy cell and no shared digit 2 below the level
        check('portrait_no_happy', all(not (dig(r, p) == 2 and carry4_res(r, p) in (0, 3)) for p in range(L + 1)),
              f'r = {r}')
        check('portrait_no_shared_two', not any(dig(r, p) == 2 and dig(r + 1, p) == 2 for p in range(L + 1)), f'r = {r}')

# ---------------------------------------------------------------- 4. the receipts

tick("4. the receipts")
K = 10905609
check('record_pair_sixteen', all(dig(K, p) != 2 for p in range(28)) and dig(K, 28) == 2 and
      all(dig(K + 1, p) != 2 for p in range(36)) and dig(K + 1, 36) == 2, 'the record pair')
if FAST:
    print("[fast] the level-13 receipts are not checked in fast mode", file=sys.stderr)
else:
    pairs_lean = parse_list('pairsThirteen')
    S13 = surv_level(12)
    pairs_py = pairs_of(S13)
    check('pairs_thirteen', pairs_lean == pairs_py,
          f'the Lean list has {None if pairs_lean is None else len(pairs_lean)} entries, the tree {len(pairs_py)}')
    kills_lean = parse_list('killsThirteen')
    kills_py = [(killFrom(r, 13, 64), killFrom(r + 1, 13, 64)) for r in pairs_py]
    check('pairs_thirteen_kill_table', kills_lean == kills_py, 'the kill columns of the 233 pairs')
    if pairs_lean is not None:
        for r, (ka, kb) in zip(pairs_lean, kills_py):
            check('pairs_thirteen_die', r == 0 or min(ka, kb) <= 23, f'r = {r}, kills = {(ka, kb)}')
        # the filter of the level-12 table: r in the list iff r and r + 1 are quiet through column 12
        S13set = set(S13)
        for r in range(0, 3 ** 8):
            in_list = r in set(pairs_lean)
            both = r in S13set and r + 1 in S13set
            check('mem_pairsThirteen_iff', in_list == both, f'r = {r}')
        # the deepest pair of the list and the largest kill column
        best = max(((r, ka, kb) for r, (ka, kb) in zip(pairs_lean, kills_py) if r != 0), key=lambda t: min(t[1], t[2]))
        print(f"    level 13: {len(pairs_lean)} pairs; deepest pair r = {best[0]} with kill columns "
              f"({best[1]}, {best[2]}); largest kill column {max(max(k) for r, k in zip(pairs_py, kills_py) if r != 0)}", file=sys.stderr)

# ---------------------------------------------------------------- summary

total_m = total_x = 0
for name in sorted(set(MATCH) | set(MISMATCH)):
    total_m += MATCH.get(name, 0)
    total_x += MISMATCH.get(name, 0)
    print(f"{name}: MATCH {MATCH.get(name, 0)} MISMATCH {MISMATCH.get(name, 0)}")
print(f"TOTAL MATCH {total_m} MISMATCH {total_x}")
for f in FAILS:
    print("MISMATCH", f)
print(f"[{time.time() - T0:7.1f} s] done", file=sys.stderr)
sys.exit(1 if total_x else 0)

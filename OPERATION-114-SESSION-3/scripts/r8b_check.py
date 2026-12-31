#!/usr/bin/env python3
"""
r8b_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/r4c2_modpow.lean (seat r8b).

Everything here is plain Python integer arithmetic (run with `python3 -I`). The Lean definitions are
mirrored exactly:

  modPowF f a b m  : fuelled binary modular exponentiation (structural in the fuel, exponent halved)
  modPow a b m    = modPowF b a b m
  digitMod K p    = modPow 4 K (3 ^ (p + 1)) / 3 ^ p % 3
  quietMod n K    : no modular digit 2 in the columns 0..n-1 of 4 ^ K
  lift n r t      = r + t * 3 ^ n
  lifts n r       : the digits t < 3 whose lift keeps column n + 1 of 4 ^ (lift n r t) free of 2
  liftRes n r     : the lifts of lifts n r
  surv n          : the survivor tree of quiet_tree.lean (surv 0 = surv 1 = [0]; lifts step by step)
  liftResM n r    : the same lift step through digitMod
  survM n         : the modular mirror of the survivor tree (same recursion as surv, through liftResM)

and compared with independent exact computations: Python's three-argument `pow`, the exact integer
4 ^ K, and the tables parsed from the Lean sources (R4D.level8 and R4D.candidates13 in
r4d_element.lean, R4C2.level8Up in r4c2_modpow.lean).

Checks (each line prints MATCH/MISMATCH counts):
  1. modPow against pow for 2000 random (a, b, m); modulus 0; the defining equations; the fuel law.
  2. digitMod against the exact digits of 4 ^ K: all K < 3 ^ 10 in the columns 0..15; all K < 300
     in every column up to 2 K + 1; the two record exponents 124984 and 4538457 in the columns 0..60.
  3. quietMod against exact quietness (quietMod_iff) for all K < 3 ^ 10 (8 and 13 columns).
  4. survM n = surv n as ordered lists for every n <= 10 (exact reimplementation of both), the
     lift step liftResM n r = liftRes n r on every class of every level n <= 10, and the lengths.
  5. The level-7 table: surv 8 = survM 8 = R4D.level8 (tree order); the range filter by quietMod 8
     equals level8Up (ascending); the refuted form (the range filter equals the tree-order table).
  6. The transfers used by r4d_element.lean: the digit filter on a level equals the modular filter
     on the mirror (n <= 10, k <= 14); the level-13 candidates; the 13 loud (exponent, column) pairs.

Usage: python3 -I r8b_check.py
"""
import random
import re
import sys
import time
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent.parent / 'lean'

MATCH = {}
MISMATCH = {}


def check(name, ok):
    MATCH[name] = MATCH.get(name, 0) + (1 if ok else 0)
    MISMATCH[name] = MISMATCH.get(name, 0) + (0 if ok else 1)
    return ok


def mod(x, m):
    """Lean's `%` (x % 0 = x)."""
    return x if m == 0 else x % m


def modPowF(f, a, b, m):
    """The fuelled core, exactly as in the Lean file."""
    if f == 0:
        return mod(1, m)
    if b == 0:
        return mod(1, m)
    return mod((mod(a, m) if b % 2 == 1 else 1) * modPowF(f - 1, mod(a * a, m), b // 2, m), m)


def modPow(a, b, m):
    return modPowF(b, a, b, m)


def d(p, x):
    """d p x = x / 3 ^ p % 3 (spine.lean)."""
    return x // 3 ** p % 3


def digitMod(K, p):
    return modPow(4, K, 3 ** (p + 1)) // 3 ** p % 3


def quietMod(n, K):
    return all(digitMod(K, p) != 2 for p in range(n))


def quietN(n, K):
    return all(d(p, 4 ** K) != 2 for p in range(n))


def lift(n, r, t):
    return r + t * 3 ** n


def lifts(n, r):
    return [t for t in range(3) if d(n + 1, 4 ** lift(n, r, t)) != 2]


def liftRes(n, r):
    return [lift(n, r, t) for t in lifts(n, r)]


def surv(n):
    """The survivor tree of quiet_tree.lean, in list order."""
    if n == 0 or n == 1:
        return [0]
    return [x for r in surv(n - 1) for x in liftRes(n - 2, r)]


def liftResM(n, r):
    return [lift(n, r, t) for t in range(3) if digitMod(lift(n, r, t), n + 1) != 2]


def survM(n):
    """The modular mirror, same recursion as surv."""
    if n == 0 or n == 1:
        return [0]
    return [x for r in survM(n - 1) for x in liftResM(n - 2, r)]


def parse_list(path, name):
    """Parse `def <name> : List Nat := [ ... ]` from a Lean source into a list of ints."""
    text = Path(path).read_text(encoding='utf-8')
    m = re.search(r'def\s+' + re.escape(name) + r'\s*:\s*List Nat\s*:=\s*\[(.*?)\]', text, flags=re.S)
    if m is None:
        raise SystemExit(f'cannot find the list {name} in {path}')
    return [int(tok) for tok in re.findall(r'\d+', m.group(1))]


def parse_loud_columns(path):
    """Parse the (exponent, column) pairs of `candidates13_loud` from r4d_element.lean."""
    text = Path(path).read_text(encoding='utf-8')
    body = text.split('theorem candidates13_loud', 1)[1].split('theorem', 1)[0]
    cands = parse_list(path, 'candidates13')
    pairs = []
    idx = 0   # number of dispatches seen so far; the current `rfl` branch is candidate idx - 1
    for line in body.splitlines():
        mm = re.search(r'rcases List\.mem_(?:cons|singleton)\.mp hc\d* with rfl', line)
        if mm:
            idx += 1
        mm = re.search(r'hq (\d+) \(', line)
        if mm:
            pairs.append((cands[idx - 1], int(mm.group(1))))
    return pairs


level8 = parse_list(LEAN_DIR / 'r4d_element.lean', 'level8')
candidates13 = parse_list(LEAN_DIR / 'r4d_element.lean', 'candidates13')
level8Up = parse_list(LEAN_DIR / 'r4c2_modpow.lean', 'level8Up')
loud_pairs = parse_loud_columns(LEAN_DIR / 'r4d_element.lean')

# ----------------------------------------------------------------------------------------------
print('=== 1. modPow against Python pow')
rng = random.Random(20261231)
for _ in range(2000):
    a = rng.randrange(0, 10 ** 6 + 1)
    b = rng.randrange(0, 10 ** 5 + 1)
    m = rng.randrange(1, 10 ** 9 + 1)
    check('1a modPow a b m = pow(a, b, m)                 [2000 random a, b, m]', modPow(a, b, m) == pow(a, b, m))
for _ in range(200):
    a = rng.randrange(0, 10 ** 4)
    b = rng.randrange(0, 40)
    check('1b modPow a b 0 = a ^ b (modulus 0)           [200 random a, b]', modPow(a, b, 0) == a ** b)
for _ in range(2000):
    a = rng.randrange(0, 10 ** 6 + 1)
    b = rng.randrange(0, 10 ** 5 + 1)
    m = rng.randrange(1, 10 ** 9 + 1)
    check('1c modPow_zero                               [2000 random a, m]', modPow(a, 0, m) == 1 % m)
    check('1d modPow_even                               [2000 random a, b, m]',
          modPow(a, 2 * b, m) == (modPow(a, b, m) * modPow(a, b, m)) % m)
    check('1e modPow_odd                                [2000 random a, b, m]',
          modPow(a, 2 * b + 1, m) == (a * modPow(a, 2 * b, m)) % m)
    check('1f fuel law b <= f -> modPowF f a b m = a ^ b % m   [2000 random]',
          modPowF(b + rng.randrange(0, 5), a, b, m) == pow(a, b, m))

# ----------------------------------------------------------------------------------------------
print('=== 2. digitMod against the exact digits of 4 ^ K')
t0 = time.time()
for K in range(3 ** 10):
    x = 4 ** K
    ok = all(digitMod(K, p) == d(p, x) for p in range(16))
    check('2a digitMod K p = d p (4 ^ K), all K < 3 ^ 10, p < 16', ok)
print(f'    ({time.time() - t0:.1f} s)')
for K in range(300):
    x = 4 ** K
    ok = all(digitMod(K, p) == d(p, x) for p in range(2 * K + 2))
    check('2b digitMod K p = d p (4 ^ K), all K < 300, p <= 2 K + 1', ok)
for K in (124984, 4538457):
    x = 4 ** K
    ok = all(digitMod(K, p) == d(p, x) for p in range(61))
    check(f'2c digitMod K p = d p (4 ^ K), K = {K}, p <= 60', ok)

# ----------------------------------------------------------------------------------------------
print('=== 3. quietMod against exact quietness (quietMod_iff)')
t0 = time.time()
for K in range(3 ** 10):
    x = 4 ** K
    for n in (8, 13):
        check(f'3a quietMod {n} K = true <-> quietN {n} K, all K < 3 ^ 10',
              quietMod(n, K) == all(d(p, x) != 2 for p in range(n)))
print(f'    ({time.time() - t0:.1f} s)')

# ----------------------------------------------------------------------------------------------
print('=== 4. survM against surv (exact reimplementation of both)')
trees = {}
mirrors = {}
for n in range(11):
    trees[n] = surv(n)
    mirrors[n] = survM(n)
    check(f'4a survM {n} = surv {n} (ordered lists)', mirrors[n] == trees[n])
    if n >= 1:
        check(f'4b (surv {n}).length = 2 ^ {n - 1}', len(trees[n]) == 2 ** (n - 1))
for n in range(9):
    ok = all(liftResM(n, r) == liftRes(n, r) for r in trees[n + 1])
    check(f'4c liftResM {n} r = liftRes {n} r for every class r of surv {n + 1}', ok)
    nxt = [x for r in mirrors[n + 1] for x in liftResM(n, r)]
    check(f'4d survM {n + 2} = (survM {n + 1}).flatMap (liftResM {n})', nxt == mirrors[n + 2])
for n in range(1, 11):
    ok = all((x < 3 ** (n - 1) and quietN(n, x)) for x in mirrors[n]) and len(set(mirrors[n])) == len(mirrors[n])
    check(f'4e every member of survM {n} is below 3 ^ {n - 1}, quiet below column {n}, distinct', ok)

# ----------------------------------------------------------------------------------------------
print('=== 5. the level-7 table')
check('5a surv 8 = R4D.level8 (tree order)', trees[8] == level8)
check('5b survM 8 = R4D.level8 (tree order)', mirrors[8] == level8)
check('5c level8Up is ascending with 128 distinct entries',
      len(level8Up) == 128 and len(set(level8Up)) == 128 and level8Up == sorted(level8Up))
range_filter = [r for r in range(2187) if quietMod(8, r)]
check('5d (range 2187).filter quietMod 8 = level8Up (range_filter_mod)', range_filter == level8Up)
exact_filter = [r for r in range(2187) if quietN(8, r)]
check('5e the exact survivors below 2187 = level8Up', exact_filter == level8Up)
check('5f sorted (survM 8) = level8Up', sorted(mirrors[8]) == level8Up)
check('5g REFUTED FORM: (range 2187).filter quietMod 8 = R4D.level8 (tree order)',
      range_filter != level8)
if range_filter != level8:
    first = next(i for i in range(128) if range_filter[i] != level8[i])
    print(f'    refuted form: the lists differ first at index {first} '
          f'({range_filter[first]} against {level8[first]})')
for r in range(2187):
    check('5h quietMod 8 r = true <-> r in survM 8, all r < 2187 (quietMod_survM8_iff)',
          quietMod(8, r) == (r in set(mirrors[8])))
    check('5i r in level8Up <-> quietMod 8 r = true, all r < 2187 (mem_level8Up_iff)',
          (r in set(level8Up)) == quietMod(8, r))
check('5j REFUTED FORM: quietMod 8 r = true <-> r in survM 8 without r < 2187 (smallest counterexample 2187)',
      quietMod(8, 2187) and 2187 not in set(mirrors[8]))

# ----------------------------------------------------------------------------------------------
print('=== 6. the transfers used by r4d_element.lean')
for n in range(11):
    for k in range(15):
        lhs = [c for c in trees[n] if quietN(k, c)]
        rhs = [c for c in mirrors[n] if quietMod(k, c)]
        check(f'6a (surv {n}).filter quietB {k} = (survM {n}).filter quietMod {k}', lhs == rhs)
check('6b (surv 8).filter quietB 13 = candidates13',
      [c for c in trees[8] if quietN(13, c)] == candidates13)
check('6c (survM 8).filter quietMod 13 = candidates13',
      [c for c in mirrors[8] if quietMod(13, c)] == candidates13)
check('6d candidates13 has 16 entries, 0, 1, 4 among them', len(candidates13) == 16 and {0, 1, 4} <= set(candidates13))
loud = [c for c in candidates13 if c not in (0, 1, 4)]
check('6e the loud pairs cover the 13 other candidates exactly once',
      sorted(K for K, _ in loud_pairs) == sorted(loud) and len(loud_pairs) == 13)
for K, p in loud_pairs:
    check(f'6f digitMod {K} {p} = 2 and d {p} (4 ^ {K}) = 2',
          digitMod(K, p) == 2 and d(p, 4 ** K) == 2)
check('6g 0, 1, 4 are quiet below column 13', all(quietN(13, K) for K in (0, 1, 4)))
# the loud column of every candidate below 2187 outside the table: the modular route kills all of them
killed = [r for r in range(2187) if not quietMod(8, r)]
check('6h 2059 classes below 2187 fail quietMod 8', len(killed) == 2059)

# ----------------------------------------------------------------------------------------------
print()
total_m = total_x = 0
for name in MATCH:
    total_m += MATCH[name]
    total_x += MISMATCH[name]
    print(f'{"MATCH" if MISMATCH[name] == 0 else "MISMATCH"}  {name}: {MATCH[name]} match, {MISMATCH[name]} mismatch')
print(f'TOTAL: {total_m} MATCH, {total_x} MISMATCH')
sys.exit(1 if total_x else 0)

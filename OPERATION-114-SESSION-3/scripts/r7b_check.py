#!/usr/bin/env python3
"""
r7b_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/r7b_modpow.lean (seat r7b).

Everything here is plain Python integer arithmetic (run with `python3 -I`). The Lean definitions are
mirrored literally:

  modPowF f a b m  : fuelled binary modular exponentiation (structural in the fuel, exponent halved)
  modPow a b m    = modPowF b a b m
  digitMod K p    = modPow 4 K (3 ^ (p + 1)) / 3 ^ p % 3
  quietMod n K    : no modular digit 2 in the columns 0..n-1 of 4 ^ K
  D K             : number of ternary digits of K (D 0 = 0)

and compared with independent exact computations: Python's three-argument `pow`, the exact integer
4 ^ K, the survivor tree built by the lift law of quiet_tree.lean, and the tables parsed from the
Lean sources (R4D.level8 in r4d_element.lean, level8Up in r7b_modpow.lean).

Checks (each line prints MATCH/MISMATCH counts):
  1. modPow against pow for 2000 random (a, b, m); modulus 0; the three defining equations; the
     fuel law `b <= f -> modPowF f a b m = a ^ b % m`; the logarithmic step count; the residue
     lemma `mul_mod_right_cancel`; `digit_of_mod`.
  2. digitMod against the exact digits of 4 ^ K: all K < 3 ^ 12 in the columns 0..12; all K < 729
     and 300 random K < 3 ^ 12 in every column up to 2 K + 1 (or 0..40 for the large ones); the
     two record exponents in the columns 0..60.
  3. quietMod against exact quietness (quietMod_iff) for all K < 3 ^ 12.
  4. The level-7 table: the modular survivors of (List.range 2187) against the exact survivors,
     the survivor tree, R4D.level8 and level8Up; the refuted form of the table statement; the
     level-seven class constraint on the quiet exponents.
  5. The receipts: kill column and digit count of 124984 and 4538457 (and the refuted form
     `D 4538457 = 13`), the record scan of the kill column below 3 ^ 14, and quiet 256.

Usage: python3 -I r7b_check.py [--fast]     (--fast skips the record scan)
"""
import random
import re
import sys
import time
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent.parent / 'lean'
FAST = '--fast' in sys.argv

MATCH = {}
MISMATCH = {}


def check(name, ok):
    MATCH[name] = MATCH.get(name, 0) + (1 if ok else 0)
    MISMATCH[name] = MISMATCH.get(name, 0) + (0 if ok else 1)
    return ok


def mod(x, m):
    """Lean's `%` (x % 0 = x)."""
    return x if m == 0 else x % m


STEPS = 0


def modPowF(f, a, b, m):
    """The fuelled core, exactly as in the Lean file."""
    global STEPS
    STEPS += 1
    if f == 0 or b == 0:
        return mod(1, m)
    c = mod(a, m) if b % 2 == 1 else 1
    return mod(c * modPowF(f - 1, mod(a * a, m), b // 2, m), m)


def modPow(a, b, m):
    return modPowF(b, a, b, m)


def digitMod(K, p):
    return modPow(4, K, 3 ** (p + 1)) // 3 ** p % 3


def quietMod(n, K):
    return all(digitMod(K, p) != 2 for p in range(n))


def digits_low(x, n):
    """The exact ternary digits 0..n-1 of the integer x (x is first reduced modulo 3 ^ n)."""
    r = x % 3 ** n
    out = []
    for _ in range(n):
        out.append(r % 3)
        r //= 3
    return out


def digit_count(K):
    """R4A.D."""
    n = 0
    while K > 0:
        K //= 3
        n += 1
    return n


def kill_column_mod(K, limit=60):
    """The least column carrying the digit 2 in 4 ^ K (modular arithmetic), None below `limit`."""
    r = modPow(4, K, 3 ** (limit + 1))
    for p in range(limit + 1):
        if r % 3 == 2:
            return p
        r //= 3
    return None


# ----------------------------------------------------------------------------------------------
print('=== 1. modPow against Python pow')
rng = random.Random(20261231)
for _ in range(2000):
    a = rng.randrange(0, 10 ** 6 + 1)
    b = rng.randrange(0, 10 ** 5 + 1)
    m = rng.randrange(1, 10 ** 9 + 1)
    STEPS = 0
    got = modPow(a, b, m)
    check('1a modPow a b m = pow(a, b, m)              [2000 random a, b, m]', got == pow(a, b, m))
    check('1b number of steps <= log2(b) + 1            [2000 random a, b, m]', STEPS <= b.bit_length() + 1)
for _ in range(200):
    a = rng.randrange(0, 10 ** 4)
    b = rng.randrange(0, 40)
    check('1c modPow a b 0 = a ^ b (modulus 0)          [200 random a, b]', modPow(a, b, 0) == a ** b)
for _ in range(2000):
    a = rng.randrange(0, 10 ** 6 + 1)
    b = rng.randrange(0, 10 ** 5 + 1)
    m = rng.randrange(1, 10 ** 9 + 1)
    check('1d modPow_zero                                [2000 random a, m]', modPow(a, 0, m) == 1 % m)
    check('1e modPow_even                               [2000 random a, b, m]',
          modPow(a, 2 * b, m) == (modPow(a, b, m) * modPow(a, b, m)) % m)
    check('1f modPow_odd                                [2000 random a, b, m]',
          modPow(a, 2 * b + 1, m) == (a * modPow(a, 2 * b, m)) % m)
    check('1g fuel law b <= f -> modPowF f a b m = a ^ b % m [2000 random]',
          modPowF(b + rng.randrange(0, 5), a, b, m) == pow(a, b, m))
for _ in range(2000):
    x = rng.randrange(0, 10 ** 12 + 1)
    y = rng.randrange(0, 10 ** 12 + 1)
    m = rng.randrange(1, 10 ** 9 + 1)
    check('1h mul_mod_right_cancel (x * (y % m)) % m = (x * y) % m [2000 random]',
          mod(x * mod(y, m), m) == mod(x * y, m))
for _ in range(2000):
    x = rng.randrange(0, 10 ** 15 + 1)
    p = rng.randrange(0, 30)
    check('1i digit_of_mod: digit p of (x % 3 ^ (p + 1)) = digit p of x [2000 random x, p]',
          digits_low(x % 3 ** (p + 1), p + 1)[p] == digits_low(x, p + 1)[p])

# ----------------------------------------------------------------------------------------------
print('=== 2. digitMod against the exact digits of 4 ^ K   === 3. quietMod against exact quietness')
N12 = 3 ** 12
x = 1
t0 = time.time()
for K in range(N12):
    exact = digits_low(x, 13)                      # exact digits 0..12 of the integer 4 ^ K
    if K < 3000:
        check('2a digitMod K p = exact digit, all K < 3000, p < 13 (literal definition)',
              all(digitMod(K, p) == exact[p] for p in range(13)))
        check('3  quietMod 13 K = exact quietness, all K < 3000', quietMod(13, K) == (2 not in exact))
    R = modPow(4, K, 3 ** 13)                      # one modular power with modulus 3 ^ 13
    check("2a' digitMod K p = exact digit, all K < 3 ^ 12, p < 13 (modulus 3 ^ 13)",
          all((R % 3 ** (p + 1)) // 3 ** p % 3 == exact[p] for p in range(13)))
    x *= 4
print(f'    ({time.time() - t0:.1f} s)')
for K in range(0, 729):
    full = digits_low(1 << (2 * K), 2 * K + 2)
    check('2b digitMod K p = exact digit, all K < 729, every column <= 2 K + 1',
          all(digitMod(K, p) == full[p] for p in range(2 * K + 2)))
for K in rng.sample(range(729, N12), 300):
    xK = 1 << (2 * K)
    low = digits_low(xK, 41)
    check('2c digitMod K p = exact digit, 300 random K < 3 ^ 12, columns 0..40, and 4 ^ K < 3 ^ (2 K)',
          all(digitMod(K, p) == low[p] for p in range(41)) and xK < 3 ** (2 * K))
for K in (124984, 4538457):
    low = digits_low(1 << (2 * K), 61)
    check(f'2d digitMod K p = exact digit, K = {K}, columns 0..60',
          all(digitMod(K, p) == low[p] for p in range(61)))

# ----------------------------------------------------------------------------------------------
print('=== 4. the level-7 table')


def parse_list(path, name):
    src = path.read_text()
    m = re.search(r'def ' + name + r' : List Nat :=\s*\[(.*?)\]', src, re.S)
    return [int(t) for t in re.findall(r'\d+', m.group(1))]


level8 = parse_list(LEAN_DIR / 'r4d_element.lean', 'level8')
level8Up = parse_list(LEAN_DIR / 'r7b_modpow.lean', 'level8Up')
exact_survivors = [r for r in range(2187) if 2 not in digits_low(1 << (2 * r), 8)]
mod_survivors = [r for r in range(2187) if quietMod(8, r)]
tree = [0]
for n in range(7):
    tree = [r + t * 3 ** n for r in tree for t in range(3)
            if digits_low(1 << (2 * (r + t * 3 ** n)), n + 2)[n + 1] != 2]
check('4a modular survivors of range 2187 = exact survivors (ascending)', mod_survivors == exact_survivors)
check('4b survivor tree (lift law, exact digits) = R4D.level8 parsed from r4d_element.lean', tree == level8)
check('4c ascending survivors = level8Up parsed from r7b_modpow.lean', mod_survivors == level8Up)
check('4d level8Up has the members of R4D.level8, 128 of them', sorted(level8) == level8Up and len(level8Up) == 128)
check('4e REFUTED form: ascending filter = R4D.level8 is false (index 1: 1 against 729)',
      mod_survivors != level8 and mod_survivors[1] == 1 and level8[1] == 729)
# shadow_survivor_seven: every exponent whose power of 4 is quiet (exact, every column) has its
# residue modulo 2187 in the table. All K < 729 are checked in full; above, the three known quiet
# exponents 0, 1, 4 (the data seat found no other below 3 ^ 16).
quiet_exponents = sorted({K for K in range(729) if 2 not in digits_low(1 << (2 * K), 2 * K + 1)} | {0, 1, 4})
check('4f shadow_survivor_seven: K % 2187 in R4D.level8 for every quiet exponent checked',
      quiet_exponents == [0, 1, 4] and all(K % 2187 in level8 for K in quiet_exponents))

# ----------------------------------------------------------------------------------------------
print('=== 5. receipts')
for K, c, D in ((124984, 36, 11), (4538457, 42, 14)):
    exact = digits_low(1 << (2 * K), 61)
    check(f'5a record_{K}: exact kill column {c} (columns 0..{c - 1} free of 2, column {c} = 2)',
          all(exact[p] != 2 for p in range(c)) and exact[c] == 2)
    check(f'5b record_{K}: digit count {D}', digit_count(K) == D)
    check(f'5c record_{K}: 3 ^ (D - 1) <= K < 3 ^ D', 3 ** (D - 1) <= K < 3 ** D)
check('5d REFUTED form: D 4538457 = 13 is false (3 ^ 13 <= 4538457 < 3 ^ 14)',
      digit_count(4538457) == 14 and 3 ** 13 <= 4538457 < 3 ** 14)
check('5e quiet 256: every ternary digit of 256 differs from 2 and 256 < 3 ^ 6',
      2 not in digits_low(256, 6) and 256 < 3 ** 6)
check('5f quietMod 6 4 = true (the modular window of 256 = 4 ^ 4)', quietMod(6, 4))
check('5g digitMod 4 p = digit p of 256 for p < 6',
      all(digitMod(4, p) == digits_low(256, 6)[p] for p in range(6)))
for K, c, D in ((124984, 36, 11), (4538457, 42, 14)):
    check(f'5j kill_{K}: 4 ^ K < 3 ^ (2 K) (the search window 0..2 K - 1 is complete) and c <= 3 D + 3',
          (1 << (2 * K)) < 3 ** (2 * K) and c <= 3 * D + 3)
if not FAST:
    t0 = time.time()
    best, records = -1, []
    for K in range(1, 3 ** 14):
        c = kill_column_mod(K)
        if c is not None and c > best:
            best = c
            records.append((K, c))
    check('5h kill column records below 3 ^ 14: the first exponent at column 36 is 124984, at column 42 is 4538457',
          [K for K, c in records if c == 36][:1] == [124984] and
          [K for K, c in records if c == 42][:1] == [4538457])
    check('5i c(K) <= 3 D(K) + 3 for every 1 <= K < 3 ^ 14',
          all((lambda c: c is None or c <= 3 * digit_count(K) + 3)(kill_column_mod(K, 3 * digit_count(K) + 4))
              for K in range(1, 3 ** 14)))
    print(f'    kill column records (K, c): {records} ({time.time() - t0:.1f} s)')

# ----------------------------------------------------------------------------------------------
print()
total_m = total_x = 0
for name in sorted(MATCH):
    print(f'MATCH {MATCH[name]:>8}  MISMATCH {MISMATCH[name]:>3}  {name}')
    total_m += MATCH[name]
    total_x += MISMATCH[name]
print(f'TOTAL MATCH {total_m}  MISMATCH {total_x}')
sys.exit(1 if total_x else 0)

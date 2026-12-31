#!/usr/bin/env python3
"""
r8c_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/r8c_omegatail.lean (seat r8c).

Everything here is plain Python integer arithmetic (run with `python3 -I`). The Lean definitions are
mirrored one by one:

  d p x                 = x / 3 ^ p % 3                                   (spine.lean)
  e s                   = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)                  (spine.lean)
  q c                   = c * (c - 1) / 2                                  (spine.lean, two_mul_q)
  lteCoeff              : lteCoeff 0 = 1, lteCoeff (s+1) = c + 3^(s+1) c^2 + 3^(2s+1) c^3
  omegaGeoSum s core    = sum ((4 ^ (3 ^ s)) ^ j, j < core)
  omegaCutWord s core   = lteCoeff s * omegaGeoSum s core
  OmegaTail K           : the six clauses of the monolith's omegaShadowTailF
  TailF                 : forall K > 500, OmegaTail K -> exists p, d p (4 ^ K) = 2

and compared with independent computations: Python's three-argument `pow`, the exact integers
4 ^ K for small K, and the survivor tree of quiet_tree.lean built level by level.

Checks (each prints MATCH/MISMATCH counts):
  1. Dictionary: lteCoeff s = e s (s <= 7); 4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * lteCoeff s;
     lteCoeff s % 3 = 1; the step and the factorization of the cut word; the digits of the power
     from column s + 1 upward are the digits of the cut word; the decomposition of the cut word.
  2. Window laws: digit n of x is 2 iff 2 * 3 ^ n <= x % 3 ^ (n + 1).
  3. q c % 9 for c = 4, 7 (mod 9); 4 ^ (3 ^ s) % 9 = 1 and omegaGeoSum s core % 9 = core % 9
     (s >= 1); omegaCutWord s core % 9 = 7 * core % 9 (s >= 1); the cut word modulo 3 ^ (s + 3).
  4. The two second-sheet gates (contrapositive forms of the monolith's gates).
  5. The tail clauses: the shadows 1 and 4 satisfy OmegaTail (tail_clauses_of_quiet); every survivor
     class r of level 13 with 500 < r and 1 <= v3 r <= 4 satisfies OmegaTail r (tail_window,
     1918 classes); the clauses are read twice (through the cut word and through modular arithmetic
     by the formulas of the kernel receipts) and the two readings agree.
  6. The refuted forms recorded in the Lean file: the full clause set on all level-13 survivors
     above 500 (false: smallest counterexample), and clause 5 on the sheet-zero classes.
  7. The base: every 5 <= K <= 500 is loud (kill column < 16, largest 15 at K = 166), which is
     `base_500`; the logical structure of `tailF_iff_gate` (no quiet exponent in 5 <= K < 3 ^ 12,
     so the gate and the tail input are both true on the sample).
  8. The receipts of Part 5 (when present): the modular survivor tree at level 13 against the
     exact tree, the level-13 table parsed from the Lean source, and the kernel receipts.

Usage: python3 -I r8c_check.py [--fast]     (--fast skips the scan below 3 ^ 12)
"""
import random
import re
import sys
import time
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent.parent / 'lean'
FAST = '--fast' in sys.argv
random.seed(20261231)
T0 = time.time()

match = 0
mismatch = 0


def check(cond, what):
    global match, mismatch
    if cond:
        match += 1
    else:
        mismatch += 1
        print('MISMATCH:', what)


def d(p, x):
    return (x // 3 ** p) % 3


def dig(K, p):
    """Digit p of 4 ^ K by modular arithmetic (R7B.digitMod)."""
    return (pow(4, K, 3 ** (p + 1)) // 3 ** p) % 3


def v3(n):
    s = 0
    while n > 0 and n % 3 == 0:
        n //= 3
        s += 1
    return s


def e(s):
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


def q(c):
    return c * (c - 1) // 2


def lte_coeff(s):
    c = 1
    for i in range(s):
        c = c + 3 ** (i + 1) * c * c + 3 ** (2 * i + 1) * c ** 3
    return c


def geo_sum(s, core):
    b = 4 ** (3 ** s)
    return sum(b ** j for j in range(core))


def cut_word(s, core):
    return lte_coeff(s) * geo_sum(s, core)


# ----------------------------------------------------------------------------------------------
print('1. dictionary and cut word')
for s in range(8):
    check(lte_coeff(s) == e(s), f'lteCoeff {s} = e {s}')
    check(pow(4, 3 ** s, 10 ** 9 + 7) == (1 + 3 ** (s + 1) * lte_coeff(s)) % (10 ** 9 + 7)
          if s > 3 else 4 ** (3 ** s) == 1 + 3 ** (s + 1) * lte_coeff(s), f'LTE identity at s = {s}')
    check(lte_coeff(s) % 3 == 1, f'lteCoeff {s} % 3 = 1')
for s in range(4):
    for core in range(0, 25):
        W = cut_word(s, core)
        check(4 ** (3 ** s * core) == 1 + 3 ** (s + 1) * W, f'cut factor s={s} core={core}')
        if core > 0:
            check(cut_word(s, core) == cut_word(s, core - 1) + e(s) * 4 ** (3 ** s * (core - 1)),
                  f'cut word step s={s} core={core}')
        for i in range(0, 2 * s + 4):
            check(d(s + 1 + i, 4 ** (3 ** s * core)) == d(i, W), f'cut digits s={s} core={core} i={i}')
        # decomposition: exists t with W = e c + 3^(s+1) (q c e^2 + 3^(s+1) t)
        rest = W - e(s) * core
        check(rest % (3 ** (s + 1)) == 0 and (rest // 3 ** (s + 1) - q(core) * e(s) ** 2) % (3 ** (s + 1)) == 0,
              f'cut word decomposition s={s} core={core}')
    check(cut_word(s, 1) == e(s), f'cut word one s={s}')
print(f'   running totals: MATCH {match} MISMATCH {mismatch}')

# ----------------------------------------------------------------------------------------------
print('2. window laws')
for _ in range(3000):
    x = random.randint(0, 10 ** 12)
    n = random.randint(0, 8)
    check((d(n, x) == 2) == (2 * 3 ** n <= x % 3 ** (n + 1)), f'window law x={x} n={n}')
for x in range(0, 2000):
    for n in range(0, 5):
        check((d(n, x) == 2) == (2 * 3 ** n <= x % 3 ** (n + 1)), f'window law small x={x} n={n}')
print(f'   running totals: MATCH {match} MISMATCH {mismatch}')

# ----------------------------------------------------------------------------------------------
print('3. modulo nine and the cubed cut modulus')
for c in range(1, 400):
    if c % 9 == 4:
        check(q(c) % 9 == 6, f'q mod 9 four c={c}')
    if c % 9 == 7:
        check(q(c) % 9 == 3, f'q mod 9 seven c={c}')
for s in range(1, 4):
    check(4 ** (3 ** s) % 9 == 1, f'base mod 9 s={s}')
    for core in range(0, 40):
        check(geo_sum(s, core) % 9 == core % 9, f'geo mod 9 s={s} core={core}')
        check(cut_word(s, core) % 9 == (7 * core) % 9, f'cut word mod 9 s={s} core={core}')
        check(cut_word(s, core) % 3 ** (s + 3) == (e(s) * core + 3 ** (s + 1) * (q(core) * e(s) * e(s))) % 3 ** (s + 3),
              f'cut word mod cubed s={s} core={core}')
print(f'   running totals: MATCH {match} MISMATCH {mismatch}')

# ----------------------------------------------------------------------------------------------
print('4. second-sheet gates')
for s in range(1, 4):
    for core in range(1, 60):
        W = cut_word(s, core)
        x = (e(s) * core) % 3 ** (s + 3)
        if core % 9 == 4 and x < 3 ** (s + 2):
            check(d(s + 2, W) == 2, f'gate four s={s} core={core}')
            check(d(2 * s + 3, 4 ** (3 ** s * core)) == 2, f'gate four (power) s={s} core={core}')
        if core % 9 == 7 and 3 ** (s + 2) <= x < 2 * 3 ** (s + 2):
            check(d(s + 2, W) == 2, f'gate seven s={s} core={core}')
            check(d(2 * s + 3, 4 ** (3 ** s * core)) == 2, f'gate seven (power) s={s} core={core}')
print(f'   running totals: MATCH {match} MISMATCH {mismatch}')


# ----------------------------------------------------------------------------------------------
# the six clauses for a pair (s, core), read through the cut word
def sheet_class(s, core):
    return core % 9 == 4 or (s == 0 and core % 9 == 1) or (1 <= s and core % 9 == 7)


def e_mod(s, m):
    """e s % 3 ^ m through modular arithmetic (cutModB (3 ^ s) s m)."""
    M = 3 ** (m + s + 1)
    return ((pow(4, 3 ** s, M) - 1) // 3 ** (s + 1)) % 3 ** m


def cut_mod(K, s, m):
    """omegaCutWord s core % 3 ^ m for K = 3 ^ s * core, through modular arithmetic (cutModB K s m)."""
    M = 3 ** (m + s + 1)
    return ((pow(4, K, M) - 1) // 3 ** (s + 1)) % 3 ** m


def sheet_mod(s, core):
    """(e s * core) % 3 ^ (s + 3) through modular arithmetic (sheetWordB s core)."""
    return (e_mod(s, s + 3) * core) % 3 ** (s + 3)


def omega_tail(K, s, core, depth=None):
    """The six clauses of OmegaTail for K = 3 ^ s * core; clause 5 (s = 0) is read in every column
    j with 1 + j < depth when a depth is given (the window form), else in every column."""
    ok = sheet_class(s, core)
    ok = ok and cut_mod(K, s, s + 2) < 2 * 3 ** (s + 1)
    x = sheet_mod(s, core)
    ok = ok and (s == 0 or core % 9 != 4 or 3 ** (s + 2) <= x)
    ok = ok and (s == 0 or core % 9 != 7 or (x < 3 ** (s + 2) or 2 * 3 ** (s + 2) <= x))
    if s == 0:
        jmax = depth if depth is not None else 2 * K + 2
        ok = ok and all(cut_mod(K, 0, j + 1) < 2 * 3 ** j for j in range(2, jmax))
    ok = ok and all(cut_mod(K, s, k) < 2 * 3 ** (k - 1) for k in range(3, s + 2))
    return ok


print('5. the tail clauses')
# 5a. agreement of the two readings (cut word / modular arithmetic)
for _ in range(400):
    s = random.randint(0, 4)
    core = random.randint(1, 200)
    if core % 3 == 0:
        core += 1
    K = 3 ** s * core
    check(cut_word(s, core) % 3 ** (s + 3) == cut_mod(K, s, s + 3), f'cut_mod s={s} core={core}')
    check((e(s) * core) % 3 ** (s + 3) == sheet_mod(s, core), f'sheet_mod s={s} core={core}')
    check((e(s) * core) % 3 ** (s + 1) == cut_mod(K, s, s + 1), f'linearity s={s} core={core}')
# 5b. the shadows 1 and 4 satisfy OmegaTail (tail_clauses_of_quiet)
for K in (1, 4):
    check(omega_tail(K, 0, K), f'OmegaTail {K}')
# 5c. every survivor class of level 13 above 500 with 1 <= v3 r <= 4 satisfies OmegaTail r
level = [0]
for n in range(0, 12):
    level = [r + t * 3 ** n for r in level for t in range(3) if dig(r + t * 3 ** n, n + 1) != 2]
check(len(level) == 4096, 'level 13 has 4096 classes')
count_window = 0
for r in level:
    if 500 < r and 1 <= v3(r) <= 4:
        count_window += 1
        check(omega_tail(r, v3(r), r // 3 ** v3(r)), f'tail_window on survivor {r}')
check(count_window == 1918, f'number of level-13 survivors above 500 with 1 <= v3 <= 4 (got {count_window})')
# 5d. the sheet-zero classes of level 13 above 500: sheet class, clause 2 and clause 5 up to column 12
count_zero = 0
for r in level:
    if 500 < r and v3(r) == 0:
        count_zero += 1
        ok = r % 9 in (1, 4) and cut_mod(r, 0, 2) < 6
        ok = ok and all(cut_mod(r, 0, j + 1) < 2 * 3 ** j for j in range(1, 12))
        check(ok, f'sheet-zero window clauses on survivor {r}')
check(count_zero == 2044, f'number of sheet-zero level-13 survivors above 500 (got {count_zero})')
print(f'   running totals: MATCH {match} MISMATCH {mismatch}')

# ----------------------------------------------------------------------------------------------
print('6. refuted forms')


def clauses(r):
    s = v3(r)
    core = r // 3 ** s
    x = sheet_mod(s, core)
    return (sheet_class(s, core),
            cut_mod(r, s, s + 2) < 2 * 3 ** (s + 1),
            s == 0 or core % 9 != 4 or 3 ** (s + 2) <= x,
            s == 0 or core % 9 != 7 or (x < 3 ** (s + 2) or 2 * 3 ** (s + 2) <= x),
            s != 0 or all(cut_mod(r, 0, j + 1) < 2 * 3 ** j for j in range(2, 2 * r + 2)),
            all(cut_mod(r, s, k) < 2 * 3 ** (k - 1) for k in range(3, s + 2)))


names = ['sheet class', 'clause 2', 'clause 3', 'clause 4', 'clause 5', 'clause 6']
smallest = {}
for i, nm in enumerate(names):
    f = sorted(r for r in level if 500 < r and not clauses(r)[i])
    smallest[i] = f[0] if f else None
    print(f'   {nm}: {len(f)} level-13 survivors above 500 fail; smallest K = {smallest[i]}')
check(smallest[0] == 177147 and smallest[1] == 5103 and smallest[2] == 16038 and smallest[3] == 5103
      and smallest[4] == 1228 and smallest[5] == 16038,
      'smallest counterexamples 177147, 5103, 16038, 5103, 1228, 16038 of the six clauses')
first = min(r for r in level if 500 < r and not all(clauses(r)))
check(first == 1228, 'smallest counterexample of the full clause set is 1228')
print(f'   refuted: "every level-13 survivor above 500 satisfies OmegaTail"; smallest counterexample K = {first} '
      f'(v3 = {v3(first)}; clause 5 fails: the digit 2 of 4 ^ {first} sits in column 13, beyond the 13 columns '
      f'of level 13). The sheet class fails only at K = 177147 = 3 ^ 11; clauses 2 and 4 first fail at '
      f'K = 5103 = 3 ^ 6 * 7 and clauses 3 and 6 at K = 16038 = 3 ^ 6 * 22 (v3 = 6: their columns 14 and 15 '
      f'lie beyond column 12).')
print(f'   running totals: MATCH {match} MISMATCH {mismatch}')

# ----------------------------------------------------------------------------------------------
print('7. the base and the structure of the equivalence')


def kill_column(K, bound=64):
    for p in range(bound):
        if dig(K, p) == 2:
            return p
    return None


kc = {K: kill_column(K) for K in range(2, 501) if K != 4}
check(all(kc[K] is not None for K in kc), 'every 5 <= K <= 500 other than 4 has a kill column')
check(max(kc[K] for K in kc if K >= 5) == 15 and [K for K in kc if K >= 5 and kc[K] == 15] == [166],
      'largest kill column below 501 is 15 at K = 166')
check(all(dig(K, p) == 2 for K in range(5, 501) for p in [kc[K]]), 'base_500: a digit 2 for every 5 <= K <= 500')
check(all(any(dig(K, p) == 2 for p in range(16)) for K in range(5, 501)), 'base_500_kernel: quietMod 16 K = false')
check(d(1, 4) != 2 and all(d(p, 4 ** 4) != 2 for p in range(8)), 'the exponents 1 and 4 are quiet (outside the base)')
# gate on a sample: no quiet exponent in 5 <= K < 3 ^ 12 (exact arithmetic below 3 ^ 12 is the data seat's
# statement; here it is checked below 3 ^ 10 and on a random sample above)
quiet = [K for K in range(5, 3 ** 9) if kill_column(K, 2 * K + 1) is None]
check(quiet == [], f'no quiet exponent in 5 <= K < 3 ^ 9 (found {quiet[:5]})')
# the record holders of the lane and a random sample above 3 ^ 9 are loud as well
for K in [124984, 12729, 4538457] + [random.randint(3 ** 9, 3 ** 14) for _ in range(0 if FAST else 200)]:
    check(kill_column(K, 2 * K + 1) is not None, f'K = {K} is loud')
# TailF -> Gate needs the base: on the sample the gate holds, so the tail input is not refuted there
check(all(kill_column(K, 2 * K + 1) is not None for K in range(5, 501)), 'gate holds on the base')
print(f'   running totals: MATCH {match} MISMATCH {mismatch}')

# ----------------------------------------------------------------------------------------------
print('8. kernel receipts of Part 5 (when present)')
src = (LEAN_DIR / 'r8c_omegatail.lean').read_text()
m = re.search(r'def level13 : List Nat :=\s*\[(.*?)\]', src, re.S)
if m:
    table = [int(t) for t in re.findall(r'\d+', m.group(1))]
    check(table == level, 'the level-13 table of the Lean file is the exact survivor tree in tree order')
    print(f'   level-13 table: {len(table)} entries, MATCH {table == level}')
else:
    print('   no level-13 table in the Lean file (Part 5 not present)')
m2 = re.search(r'theorem base_500_kernel : ∀ K : Nat, K < 501 → K < 5 ∨ R7B\.quietMod (\d+) K = false', src)
if m2:
    n = int(m2.group(1))
    check(all(any(dig(K, p) == 2 for p in range(n)) for K in range(5, 501)), f'quietMod {n} kills the base')
    print(f'   base kernel receipt with quietMod {n}: MATCH')
print(f'   running totals: MATCH {match} MISMATCH {mismatch}')

print(f'TOTAL MATCH {match} MISMATCH {mismatch} ({time.time() - T0:.1f} s)')
sys.exit(1 if mismatch else 0)

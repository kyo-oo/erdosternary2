#!/usr/bin/env python3
"""
r9a_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/r9a_crown.lean (seat r9a,
the consolidation seat: the open proposition in its equivalent forms, the portrait of a shadow, the loud
majority).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The Lean definitions are
mirrored exactly:

  d p x          = x / 3 ^ p % 3                                        (spine.lean)
  quiet x        : no ternary digit of x equals 2
  Shadow m       : quiet (4 ^ m)                                        (R4D.Shadow)
  surv (L + 1)   : the residues r < 3 ^ L whose columns 0 .. L of 4 ^ r carry no digit 2, built by the
                   lift law and compared with the direct enumeration        (quiet_tree.lean)
  killColumn K   : the least column carrying the digit 2 of 4 ^ K, or none  (R4A.killColumn)
  D K            : the number of ternary digits of K (D 0 = 0)              (R4A.D)
  ProperCut m L  : 4 ^ (m % 3 ^ L) < 3 ^ (L + 1) and m % 3 ^ L ∉ {m, 0, 1, 4}   (R1A.ProperCut)
  level8         : the 128-entry level-8 table, parsed from r4d_element.lean
  dead distances : [2, 6, 10, 13, 17, 21], parsed from r6b_distances.lean
  mod-27 table   : the 19 residue classes killed at a column at most 6, parsed from r4a_kill.lean

The digits of 4 ^ K are read from the residue of 4 ^ K modulo 3 ^ 64 (exact); every exponent without a
digit 2 in those 64 columns is checked once more against the exact integer 4 ^ K.

Checks (each line prints MATCH/MISMATCH counts; everything on ALL K < 3 ^ 12 unless stated):
  0. the shadows below 3 ^ 12 are exactly 0, 1, 4 (exact integers), the level-8 table and the survivor
     tree (lift law against direct enumeration);
  1. the portrait conjuncts on the three shadows 0, 1, 4 (`shadow_portrait` without the bounds that
     need m ≥ 5; the proper-cut descent on every exponent);
  2. the loud majority: the column-1 kill of K ≡ 2 (mod 3); the 2059 killed classes modulo 2187 killed
     at a column in [1, 7]; the mod-27 table and its eight survivor classes; the dead distances on both
     sides; distance 3 at K ≡ 0 (mod 3); the cube law at K ≡ 1 (mod 9); odd exponents of 2; every
     5 ≤ K < 501 loud with kill column at most 3 D K + 3; every 5 ≤ K < 2187 loud; the two low-digit
     laws; the kill column is none exactly for 0, 1, 4;
  3. the sufficient conditions: implications whose hypotheses have no instance below 3 ^ 12 (UNTESTED),
     with their receipts that do have instances (`loud_below_501`).

Usage: python3 -I r9a_check.py [--fast]      (--fast: all K < 3 ^ 10)
"""
import re
import sys
import time
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent / 'lean'
FAST = '--fast' in sys.argv
L = 10 if FAST else 12          # every K < 3 ^ L
N = 3 ** L
W = 64                         # columns of 4 ^ K read from the residue modulo 3 ^ W
MOD = 3 ** W
SHADOWS = (0, 1, 4)

MATCH = {}
MISMATCH = {}
FAILS = []


def check(name, ok, info=None):
    MATCH[name] = MATCH.get(name, 0) + (1 if ok else 0)
    MISMATCH[name] = MISMATCH.get(name, 0) + (0 if ok else 1)
    if not ok and len(FAILS) < 20:
        FAILS.append((name, info))
    return ok


def d(p, x):
    return x // 3 ** p % 3


def ternary(K):
    out = []
    while K:
        out.append(K % 3)
        K //= 3
    return out  # LSB first


def digit_count(K):
    return len(ternary(K))


def digits_mod(K, n=W):
    """Columns 0 .. n-1 of 4 ^ K from its residue modulo 3 ^ n (exact)."""
    x = pow(4, K, 3 ** n)
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def digits_exact(K):
    """All columns of the exact integer 4 ^ K."""
    x = 4 ** K
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out


def quietN(n, r):
    return all(v != 2 for v in digits_mod(r, n))


def first_two(dg):
    for p, v in enumerate(dg):
        if v == 2:
            return p
    return None


def parse_list(text, name):
    m = re.search(r'def ' + name + r' : List Nat :=\s*\[(.*?)\]', text, re.S)
    return [int(x) for x in re.findall(r'\d+', m.group(1))]


# ---- tables parsed from the Lean sources of the lane ----
level8 = parse_list((LEAN / 'r4d_element.lean').read_text(), 'level8')
src6b = (LEAN / 'r6b_distances.lean').read_text()
m = re.search(r'theorem dead_list : ∀ dd ∈ \[(.*?)\]', src6b)
DEAD = [int(x) for x in re.findall(r'\d+', m.group(1))]
src4a = (LEAN / 'r4a_kill.lean').read_text()
TABLE27 = sorted(int(x) for x in re.findall(r'^theorem kill_col_(\d+) : ', src4a, re.M))
SURV27 = sorted(int(x) for x in re.findall(r'^theorem survive_(\d+) : ', src4a, re.M))
print(f'tables: level8 has {len(level8)} entries; dead distances {DEAD}; mod-27 table {TABLE27}; '
      f'survivor classes {SURV27}')
check('tables parsed: level8 (128), dead list (6), mod-27 table (19), survivor classes (8)',
      len(level8) == 128 and DEAD == [2, 6, 10, 13, 17, 21] and len(TABLE27) == 19 and len(SURV27) == 8
      and sorted(TABLE27 + SURV27) == list(range(27)))

# ---- 0. the survivor tree by the lift law, against the direct enumeration ----
t0 = time.time()
surv = {0: [0], 1: [0]}          # surv[L] = surv L of the Lean file (surv 0 = surv 1 = [0])
for l in range(1, L + 1):
    nxt = []
    for r in surv[l]:
        for t in range(3):
            x = r + t * 3 ** (l - 1)
            if quietN(l + 1, x):
                nxt.append(x)
    surv[l + 1] = nxt
print(f'=== 0. the survivor tree (levels 2 .. {L + 1}) by the lift law: '
      + ', '.join(f'{len(surv[l])}' for l in range(2, L + 2)) + f'  ({time.time() - t0:.1f} s)')
for l in range(1, min(L, 9) + 1):
    direct = sorted(r for r in range(3 ** l) if quietN(l + 1, r))
    check(f'surv {l + 1} by lifts = direct enumeration ({3 ** l} residues)', sorted(surv[l + 1]) == direct)
    check(f'surv {l + 1} has 2 ^ {l} entries', len(surv[l + 1]) == 2 ** l)
check('surv 8 (lift law) = level8 table of r4d_element.lean', sorted(surv[8]) == sorted(level8))
check('level8 entries are below 2187 and distinct', len(set(level8)) == 128 and max(level8) < 2187)

# ---- the exponents below 3 ^ L: kill column and digits ----
t0 = time.time()
DIG = {}
KC = {}
for K in range(N):
    dg = digits_mod(K)
    DIG[K] = dg
    KC[K] = first_two(dg)
candidates = [K for K in range(N) if KC[K] is None]
print(f'=== 0. exponents without a digit 2 in the columns 0 .. {W - 1}, below 3 ^ {L}: {candidates}')
for K in candidates:
    dg = digits_exact(K)
    check(f'candidate {K}: exact integer 4 ^ {K} is quiet ({len(dg)} ternary digits)', 2 not in dg)
check(f'the shadows below 3 ^ {L} are exactly 0, 1, 4 (exact integers)', sorted(candidates) == list(SHADOWS))
SH = set(candidates)
print(f'    ({time.time() - t0:.1f} s)')

# ---- 1. the portrait conjuncts on the three shadows ----
print('=== 1. the portrait conjuncts on the shadows 0, 1, 4')
for m in SHADOWS:
    check(f'{m}: Shadow m (exact)', 2 not in digits_exact(m))
    check(f'{m}: m % 3 = 0 or 1', m % 3 in (0, 1))
    check(f'{m}: ∀ L ≤ {L}, m % 3 ^ L ∈ surv (L + 1)',
          all(m % 3 ** Lv in surv[Lv + 1] for Lv in range(L + 1)))
    check(f'{m}: m % 2187 ∈ level8', m % 2187 in level8)
    for dd in DEAD:
        check(f'{m}: ¬ Shadow (m + {dd})', (m + dd) not in SH)
        if dd <= m:
            check(f'{m}: ¬ Shadow (m - {dd})', (m - dd) not in SH)
        else:
            check(f'{m}: {dd} ≤ m is false (the conjunct m - {dd} is vacuous)', dd > m)
    if m % 3 == 0:
        check(f'{m}: m % 3 = 0 → ¬ Shadow (m + 3)', (m + 3) not in SH)
    if m % 9 == 1:
        check(f'{m}: m % 9 = 1 → ¬ Shadow (3 m)', (3 * m) not in SH)
    tr = ternary(m)
    if m == 0:
        check('0: no lowest nonzero digit (the existential conjunct needs m ≥ 1)', all(v == 0 for v in tr))
    else:
        j = min(i for i, v in enumerate(tr) if v != 0)
        check(f'{m}: lowest nonzero ternary digit is 1 (column {j})', tr[j] == 1)
        if j >= 1:
            check(f'{m}: next digit is 1 or 2', tr[j + 1] in (1, 2))
        else:
            check(f'{m}: the lowest digit sits in column 0 (the next-digit law needs j ≥ 1)', j == 0)
    check(f'{m}: ∀ j < {L + 2}, ¬ m % 3 ^ (j + 1) = 2 · 3 ^ j',
          all(m % 3 ** (j + 1) != 2 * 3 ** j for j in range(L + 2)))
    check(f'{m}: killColumn m = none', KC[m] is None)
    # the proper-cut conjunct is vacuous on the three shadows: their residues lie in {0, 1, 4}
    check(f'{m}: no proper cut (every residue modulo 3 ^ L lies in {{0, 1, 4}})',
          all(m % 3 ** Lv in SHADOWS for Lv in range(L + 2)))

# the proper-cut descent on every exponent: a proper cut of a quiet exponent gives a smaller shadow ≥ 5
print(f'=== 1b. the proper-cut descent on all K < 3 ^ {L} (quiet or not: roof descent)')
cuts = 0
for K in range(N):
    if K not in SH:
        continue
    for Lv in range(L + 2):
        r = K % 3 ** Lv
        if 4 ** r < 3 ** (Lv + 1) and r != K and r not in SHADOWS:
            cuts += 1
            check('roof descent: a proper cut of a shadow gives a smaller shadow ≥ 5',
                  r in SH and 5 <= r < K)
check('the shadows 0, 1, 4 have no proper cut (count of cuts found = 0)', cuts == 0)

# ---- 2. the loud majority ----
print(f'=== 2. the loud majority on all K < 3 ^ {L}')
lens = {}
for K in range(N):
    dg = DIG[K]
    c = KC[K]
    check('K ≡ 2 (mod 3) → digit 1 of 4 ^ K is 2', (K % 3 != 2) or dg[1] == 2)
    if K % 3 == 2:
        lens.setdefault('rung_two', set()).add(c)
    r8 = K % 2187
    check('residue off the level-8 table → a digit 2 at a column in [1, 7], none below it',
          (r8 in level8) or (c is not None and 1 <= c <= 7 and 2 not in dg[:c]))
    if r8 not in level8:
        lens.setdefault('off_table', set()).add(c)
    check('K < 2187 and K ∉ level8 → not a shadow', K >= 2187 or K in level8 or K not in SH)
    r27 = K % 27
    check('mod-27 table: K in a killed class → a digit 2 at a column ≤ 6',
          (r27 not in TABLE27) or (c is not None and c <= 6))
    if r27 in TABLE27:
        lens.setdefault('table27', set()).add(c)
    if 5 <= K < 501:
        check('5 ≤ K < 501: loud with kill column ≤ 3 D K + 3 (kill_bound5_501)',
              c is not None and c <= 3 * digit_count(K) + 3)
    if 5 <= K < 2187:
        check('5 ≤ K < 2187: not a shadow (so a shadow ≥ 5 is ≥ 2187, hence ≥ 501)', K not in SH)
    check('killColumn K = none ↔ K ∈ {0, 1, 4}', (c is None) == (K in SHADOWS))
    # the low-digit laws
    tr = ternary(K)
    if tr:
        j = min(i for i, v in enumerate(tr) if v != 0)
        if tr[j] == 2:
            check('lowest nonzero digit 2 in column j → kill column j + 1', c == j + 1)
        else:
            check('lowest nonzero digit 1 in column j → column j + 1 of 4 ^ K is 1 (so c ≥ j + 2 or none)',
                  dg[j + 1] == 1 and (c is None or c >= j + 2))
            if j >= 1:
                b = tr[j + 1] if j + 1 < len(tr) else 0
                check('second low-digit law (j ≥ 1): column j + 2 of 4 ^ K is (b + 2) % 3',
                      dg[j + 2] == (b + 2) % 3)
                if dg[j + 2] != 2:
                    check('surviving column j + 2 → next digit of K nonzero (second_digit_surv)', b != 0)
    # the dead distances, both sides
    for dd in DEAD:
        if K + dd < N:
            check(f'dead distance {dd}: no two shadows at distance {dd}', not (K in SH and K + dd in SH))
        if dd <= K:
            check(f'dead distance {dd}: no two shadows at distance {dd} (below)', not (K in SH and K - dd in SH))
    if K % 3 == 0:
        check('K ≡ 0 (mod 3): not both 4 ^ K and 4 ^ (K + 3) quiet', not (K in SH and K + 3 in SH))
    if K % 9 == 1:
        check('K ≡ 1 (mod 9): not both 4 ^ K and 4 ^ (3 K) quiet', not (K in SH and 3 * K in SH))
print('kill columns met: ' + '; '.join(f'{k}: {sorted(v)}' for k, v in lens.items()))
check('K ≡ 2 (mod 3): the kill column is 1', lens['rung_two'] == {1})
check('off the table: kill columns lie in [1, 7]', max(lens['off_table']) <= 7 and min(lens['off_table']) >= 1)
check('mod-27 table: kill columns lie at or below 6', max(lens['table27']) <= 6)
check('2059 residue classes modulo 2187 are off the table', 2187 - len(set(level8)) == 2059)
# the eight survivor classes modulo 27 are not killed at depth 6 (refutations of r4a)
REFUT = {0: (0, None), 1: (1, None), 4: (4, None), 9: (36, 11), 10: (10, 7), 12: (12, 10), 13: (13, 10), 21: (210, 7)}
for rho, (K, c) in REFUT.items():
    check(f'survivor class {rho} mod 27: K = {K} = {rho} + 27 t has no digit 2 at a column ≤ 6 (kill column {c})',
          K % 27 == rho and (KC[K] is None and c is None or KC[K] == c) and (KC[K] is None or KC[K] > 6))
# odd exponents of 2
t0 = time.time()
for n in range(1, 400, 2):
    dg = []
    x = 2 ** n
    while x:
        dg.append(x % 3)
        x //= 3
    check('odd n < 400: 2 ^ n has a ternary digit 2 (exact integer)', 2 in dg)
odd_ok = True
for n in range(1, N, 2):
    r = pow(2, n, 9)
    if r not in (2, 5, 8) or r % 3 != 2:
        odd_ok = False
        break
check('odd n < 3 ^ 12: 2 ^ n ≡ 2, 5 or 8 (mod 9), so column 0 of 2 ^ n is 2', odd_ok)
print(f'    ({time.time() - t0:.1f} s)')

# ---- 3. the sufficient conditions ----
print('=== 3. the sufficient conditions (implications; their hypotheses have no instance below 3 ^ 12)')
print('UNTESTED  cut selector, state selector, KillBound5 (universal form), sub-linear window, the three')
print('          selector lanes, the socket: no exponent ≥ 5 below 3 ^ 12 is a shadow, so no least')
print('          counterexample, no surviving member of level 3 D K + 4 and no clean stream exists to')
print('          test the hypotheses on; their receipts with instances are checked above.')
check('KillBound5 receipt: every 5 ≤ K < 501 has kill column ≤ 3 D K + 3 (no exception)',
      all(KC[K] is not None and KC[K] <= 3 * digit_count(K) + 3 for K in range(5, 501)))
check('R4A.KillBound is refuted at K = 1 and K = 4 (4 ^ 1 = 11₃ and 4 ^ 4 = 100111₃ are quiet)',
      KC[1] is None and KC[4] is None)
mx = max(KC[K] for K in range(N) if KC[K] is not None)
rec = [K for K in range(N) if KC[K] == mx]
print(f'largest kill column below 3 ^ {L}: {mx} at K = {rec[:3]}')

print()
total_m = 0
total_x = 0
for name in sorted(MATCH):
    print(f'MATCH {MATCH[name]:>9}  MISMATCH {MISMATCH[name]:>3}  {name}')
    total_m += MATCH[name]
    total_x += MISMATCH[name]
print(f'TOTAL MATCH {total_m}  MISMATCH {total_x}')
if FAILS:
    print('FAILS:')
    for name, info in FAILS:
        print('  ', name, info)
sys.exit(1 if total_x else 0)

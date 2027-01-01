#!/usr/bin/env python3
"""r18b_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA18b_kernel12.lean.

Seat r18b (selector round 18, seat b): the kernel base raised from 3 ^ 7 to 3 ^ 12, 3 ^ 13 and 3 ^ 14.

Everything is plain Python integer arithmetic with the semantics of N (run with `python3 -I`).  The
Lean definitions are mirrored one by one:

  d p x                 = x // 3 ** p % 3                              (spine.lean)
  quiet x               : no ternary digit of x equals 2               (R1D.quiet, R1C.quiet, R4D.Shadow)
  CantorianPower K      : no ternary digit of 4 ^ K at a column >= 1 equals 2 (R14B; = quiet (4 ^ K))
  noTernaryTwo x        : x = 0 or x % 3 != 2 and noTernaryTwo (x / 3)  (R1D; false iff some digit is 2)
  level L + 1           : surv (L + 1) = the classes r < 3 ** L with 4 ^ r quiet in columns 0..L
                          (the table R11B.levelUp L for L = 12, 13, 14; also classesOf L in r18b)
  digitMod K p          = pow(4, K, 3 ** (p + 1)) // 3 ** p % 3        (R4C2.digitMod; = d p (4 ^ K))
  quietMod n K          : no digitMod K p = 2 for p < n                 (R4C2.quietMod)
  D K                   : the number of ternary digits of K            (R4A.D)
  killColumn K          : the least column c with d c (4 ^ K) = 2, none if quiet (R4A.killColumn)
  killFrom K s c        : the first column in s..s+c-1 with digitMod K = 2, else s + c (R15D.killFrom)
  fib                   : fib 0 = 0, fib 1 = 1, fib (n + 2) = fib (n + 1) + fib n

Digits of 4 ^ K are read from residues (binary modular exponentiation), so every K < 3 ** 14 is
reachable; the three paid exponents are checked with the exact integers 4 ** 0, 4 ** 1, 4 ** 4.
A column with the digit 2 is searched below column 80: the exact integers 4 ** K for K < 3 ** 14
are far beyond any direct search, so the quiet exponents are identified as the exponents without a
digit 2 below column 80 (the search cap of the lane's receipts) and the three of them are then
confirmed on the exact integers.

The literals of the Lean file (the kill tables, the pair lists and the pair kill tables) are parsed
from the source and compared entry by entry with the regeneration of this script; the numeric
parameters of every kernel receipt (caps, maxima, maximisers, dying columns) are parsed as well.

usage: python3 -I r18b_check.py            check every level of the Lean file (all K below the base)
       python3 -I r18b_check.py --gen 13   print the Lean literals of level 13
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / 'lean' / 'rA18b_kernel12.lean'
LEAN11B = HERE.parent / 'lean' / 'rA11b_tables.lean'
LEAN15D = HERE.parent / 'lean' / 'rA15d_adjacent.lean'
CAP = 80           # the search cap for the kill column of every exponent below the base
NAME = {12: 'Twelve', 13: 'Thirteen', 14: 'Fourteen'}
LOW = {12: 'twelve', 13: 'thirteen', 14: 'fourteen'}
PAID = (0, 1, 4)
CHILDREN = {}     # the pair lists of the levels checked so far (level 12: the R15D pairs)


# ---------------------------------------------------------------- exact arithmetic

def digit_mod(K, p):
    """The p-th ternary digit of 4 ^ K, from the residue of 4 ^ K modulo 3 ^ (p + 1)."""
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3


def digit(x, p):
    """The p-th ternary digit of the integer x."""
    return x // 3 ** p % 3


def quiet_n(n, K):
    """quietN n K: no digit 2 in the columns 0..n-1 of 4 ^ K."""
    return all(digit_mod(K, p) != 2 for p in range(n))


def quiet_mod(n, K):
    return quiet_n(n, K)


def digit_count(K):
    """D K: the number of ternary digits of K (D 0 = 0)."""
    n = 0
    while K:
        K //= 3
        n += 1
    return n


def kill_column(K, cap=CAP):
    """The least column below `cap` with digit 2 in 4 ^ K, None when there is none."""
    for p in range(cap):
        if digit_mod(K, p) == 2:
            return p
    return None


def kill_from(K, s, c):
    """R15D.killFrom K s c."""
    for i in range(c):
        if digit_mod(K, s + i) == 2:
            return s + i
    return s + c


def survivors(L):
    """The classes of level L + 1: r < 3 ^ L with 4 ^ r quiet in the columns 0..L (R11B.levelUp L)."""
    return [r for r in range(3 ** L) if quiet_n(L + 1, r)]


def quiet_exact(x):
    """quiet x on the exact integer."""
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


FIB = [0, 1]
for _ in range(40):
    FIB.append(FIB[-1] + FIB[-2])


# ---------------------------------------------------------------- the Lean source

def levels_of(text):
    """The levels with a section in the Lean file (the section headers)."""
    return sorted(int(m) for m in re.findall(r'^/-! ### Level (\d+): the exponents below 3 \^', text, re.M))


def parse_nat_list(text, name):
    m = re.search(r'def ' + name + r' : List Nat :=\s*\[(.*?)\]', text, re.S)
    if not m:
        raise SystemExit(f'literal {name} not found')
    return [int(x) for x in re.findall(r'\d+', m.group(1))]


def parse_pair_list(text, name):
    m = re.search(r'def ' + name + r' : List \(Nat × Nat\) :=\s*\[(.*?)\]', text, re.S)
    if not m:
        raise SystemExit(f'literal {name} not found')
    return [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', m.group(1))]


def parse_receipt(text, name):
    """The right-hand side numeral of a receipt `... = NUM` or `... < NUM` inside theorem `name`."""
    m = re.search(r'theorem ' + name + r'\b.*?:=\s*by\s*decide', text, re.S)
    return m is not None


# ---------------------------------------------------------------- the checks

class Tally:
    def __init__(self):
        self.match = {}
        self.mismatch = {}

    def check(self, name, ok, info=''):
        if ok:
            self.match[name] = self.match.get(name, 0) + 1
        else:
            self.mismatch[name] = self.mismatch.get(name, 0) + 1
            print(f'MISMATCH {name} {info}')

    def report(self, name):
        m, x = self.match.get(name, 0), self.mismatch.get(name, 0)
        print(f'{name}: MATCH {m} MISMATCH {x}')

    def total(self):
        return sum(self.match.values()), sum(self.mismatch.values())


def check_level(T, L, text):
    base = 3 ** L
    Up, low = NAME[L], LOW[L]
    cap = 3 * L + 4
    n = cap - (L + 1)
    # ---- the survivor table of the level (the table R11B.levelUp L, parsed and regenerated)
    m = re.search(r'def table' + str(L) + r' : List Nat :=\s*\[(.*?)\]', LEAN11B.read_text(encoding='utf8'), re.S)
    table = [int(x) for x in re.findall(r'\d+', m.group(1))]
    S = survivors(L)
    T.check(f'levelUp {L} (R11B) = the classes below 3 ^ {L}', table == S, f'{len(table)} vs {len(S)}')
    # ---- the kill column of every exponent below the base
    kc = {}
    sset = set(S)
    for K in range(base):
        if K in sset:
            kc[K] = kill_column(K)
        else:
            kc[K] = kill_column(K, L + 1)
    # the paid exponents are quiet on the exact integers
    for K in PAID:
        T.check('quiet (4 ^ K) for the paid exponents (exact integers)', quiet_exact(4 ** K) and kc[K] is None,
                f'K = {K}')
    # ---- the receipts of the level
    qname = f'quiet_{low}_mod'
    qm = re.search(r'theorem ' + qname + r' : \(classesOf ' + str(L) + r'\)\.filter \(fun r => R4C2\.quietMod (\d+) r\) = \[0, 1, 4\] := by\s*decide', text)
    if L == 12:
        T.check(f'{qname}: the receipt is stated with the cap {cap}', qm is not None and int(qm.group(1)) == cap)
        if qm:
            N = int(qm.group(1))
            T.check(f'{qname}: the classes passing quietMod {N} are 0, 1, 4', [r for r in S if quiet_mod(N, r)] == list(PAID))
    else:
        T.check(f'the quiet set below 3 ^ {L} from the kill table: the classes without a digit 2 in the columns {L + 1}..{cap - 1} are 0, 1, 4',
                [r for r in S if kill_from(r, L + 1, n) == cap] == list(PAID))
        T.check(f'(data) the classes passing quietMod {cap} are 0, 1, 4', [r for r in S if quiet_mod(cap, r)] == list(PAID))
    kills = parse_pair_list(text, f'kills{Up}')
    kname = f'kills_{low}'
    km = re.search(r'theorem ' + kname + r' : \(classesOf ' + str(L) + r'\)\.map \(fun r => \(r, R15D\.killFrom r (\d+) (\d+)\)\) = kills' + Up + r' := by\s*decide', text)
    T.check(f'{kname}: the receipt searches from column {L + 1} over {n} columns', km is not None and int(km.group(1)) == L + 1 and int(km.group(2)) == n)
    regen = [(r, kill_from(r, L + 1, n)) for r in S]
    T.check(f'{kname}: the kill table ({len(kills)} entries)', kills == regen,
            f'{len(kills)} vs {len(regen)}' + ('' if kills == regen else f' first difference {[ (a, b) for a, b in zip(kills, regen) if a != b][:3]}'))
    capm = re.search(r'theorem kills_' + low + r'_cap :.*?decide \(rc\.2 < (\d+) ∨ rc\.1 = 0 ∨ rc\.1 = 1 ∨ rc\.1 = 4\)', text, re.S)
    T.check(f'kills_{low}_cap: the cap is {cap}', capm is not None and int(capm.group(1)) == cap)
    T.check(f'kills_{low}_cap: the entries at the cap are the paid classes',
            all((c < cap) or r in PAID for r, c in kills) and sorted(r for r, c in kills if c >= cap) == list(PAID))
    T.check(f'kills_{low}_bound: every other entry lies at a column at most 3 * D + 3',
            all(c <= 3 * digit_count(r) + 3 or r in PAID for r, c in kills))
    maxm = re.search(r'theorem kills_' + low + r'_max :.*?decide \(rc\.2 ≤ (\d+) ∨', text, re.S)
    T.check(f'kills_{low}_max: the maximum is {max(c for r, c in kills if r not in PAID)}',
            maxm is not None and int(maxm.group(1)) == max(c for r, c in kills if r not in PAID))
    M = int(maxm.group(1)) if maxm else max(c for r, c in kills if r not in PAID)
    maxs = sorted(set(r for r, c in kills if c == M and r not in PAID))
    T.check(f'the maximiser of the kill column below 3 ^ {L} is unique', len(maxs) == 1, str(maxs))
    MAX = maxs[0] if maxs else -1
    sm = re.search(r'theorem kills_' + low + r'_maximiser :.*?decide \(rc\.1 = (\d+) ∨ rc\.2 < (\d+) ∨', text, re.S)
    T.check(f'kills_{low}_maximiser: the maximiser is {MAX} at column {M}', sm is not None and int(sm.group(1)) == MAX and int(sm.group(2)) == M)
    T.check(f'kills_{low}_maximiser: every entry at or beyond {M} is {MAX} or paid',
            all(r == MAX or c < M or r in PAID for r, c in kills))
    # ---- the theorems of the level, for every K below the base
    for K in range(base):
        quiet = kc[K] is None
        paid = K in PAID
        T.check(f'quiet_below_three_pow_{low}', quiet == paid, f'K = {K}')
        T.check(f'shadow_below_three_pow_{low} / cantorian_below_three_pow_{low}',
                (kc[K] is None or kc[K] == 0) == paid, f'K = {K}')
        if K >= 5:
            T.check(f'gate_below_three_pow_{low} / not_quiet_below_three_pow_{low}', kc[K] is not None, f'K = {K}')
            T.check(f'kill_bound5_below_three_pow_{low}', kc[K] is not None and kc[K] <= 3 * digit_count(K) + 3,
                    f'K = {K} kc = {kc[K]} D = {digit_count(K)}')
        if kc[K] is not None:
            T.check(f'kill_column_max_{low}', kc[K] <= M, f'K = {K} kc = {kc[K]}')
            if kc[K] == M:
                T.check(f'maximiser_{low}_unique', K == MAX, f'K = {K}')
        if 1 <= K:
            k1 = kc[K + 1] if K + 1 in kc else kill_column(K + 1)
            T.check(f'no_adjacent_below_three_pow_{low}', not (kc[K] is None and k1 is None), f'K = {K}')
    T.check(f'maximiser_{low}: {MAX} < 3 ^ {L} and its kill column is {M}', MAX < base and kc[MAX] == M)
    T.check(f'kill_bound_3D2_below_three_pow_{low}_refuted: 567 is a counterexample to 3 * D + 2',
            kc[567] == 21 and digit_count(567) == 6 and 21 > 3 * 6 + 2)
    T.check(f'kill_bound_3D2_below_three_pow_{low}_refuted: the counterexamples below 3 ^ {L}',
            [K for K in range(5, base) if kc[K] is not None and kc[K] > 3 * digit_count(K) + 2] == [567, 124984])
    # the Erdős receipts: noTernaryTwo (2 ^ n) = false iff 2 ^ n has a digit 2.  An odd n has the
    # digit 2 in column 0 or 1 (2 ^ n = 2, 5 or 8 modulo 9); an even n = 2 K is the power 4 ^ K.
    for n in range(9, 2 * base):
        if n % 2 == 1:
            r9 = pow(2, n, 9)
            ok = digit(r9, 0) == 2 or digit(r9, 1) == 2
        else:
            K = n // 2
            ok = K >= 5 and kc[K] is not None
        T.check(f'erdos_receipt_{low}', ok, f'n = {n}')
    litmax = base.bit_length() - 1

    def two_pow_loud(n):
        x = 2 ** n
        return any(digit(x, p) == 2 for p in range(n + 1))
    for n in range(9, litmax + 1):
        T.check(f'erdos_receipt_{low}_literal', two_pow_loud(n), f'n = {n}')
    T.check(f'erdos_receipt_{low}_literal: the hypothesis 2 ^ n < 3 ^ {L} stops at n = {litmax}',
            2 ** litmax < base <= 2 ** (litmax + 1))
    # ---- the adjacent pairs of the classes below the base
    pairs = [r for r in S if quiet_n(L + 1, r + 1)]
    T.check(f'the adjacent pairs of the classes below 3 ^ {L} number fib {L + 1}', len(pairs) == FIB[L + 1], str(len(pairs)))
    T.check(f'every pair has r + 1 < 3 ^ {L} and both members are classes', all(r + 1 < base and (r + 1) in sset for r in pairs))
    if L == 12:
        t15 = LEAN15D.read_text(encoding='utf8')
        lp = parse_nat_list(t15, 'pairsThirteen')
        lk = parse_pair_list(t15, 'killsThirteen')
        T.check('R15D.pairsThirteen = the adjacent pairs of the classes below 3 ^ 12', lp == pairs)
        CHILDREN[12] = pairs
        T.check('R15D.killsThirteen = the kill columns of both members (search from 13 over 64 columns)',
                lk == [(kill_from(r, 13, 64), kill_from(r + 1, 13, 64)) for r in pairs])
        T.check('R15D.pairs_thirteen_die: one member of every pair other than the paid pair dies by column 23',
                all(r == 0 or min(kc[r], kc[r + 1]) <= 23 for r in pairs))
    else:
        if re.search(r'def pairsBelow' + Up + r' : List Nat :=\s*\[', text):
            # the literal pair list with the modular filter receipt (the form of the first lane runs)
            lp = parse_nat_list(text, f'pairsBelow{Up}')
            lk = parse_pair_list(text, f'pairKillsBelow{Up}') if re.search(r'def pairKillsBelow' + Up, text) else None
            T.check(f'pairs_below_{low}: the pair list ({len(lp)} entries)', lp == pairs)
            T.check(f'pairs_below_{low}_count: fib {L + 1}', len(lp) == FIB[L + 1])
            if lk is not None:
                T.check(f'pair_kills_below_{low}: the kill columns of both members',
                        lk == [(kill_from(r, L + 1, 64), kill_from(r + 1, L + 1, 64)) for r in pairs])
            dm = re.search(r'theorem pairs_below_' + low + r'_die :.*?pairDiesFrom r (\d+) (\d+) (\d+)\)\)\) = true', text, re.S)
            T.check(f'pairs_below_{low}_die: the receipt searches from column {L + 1} to the dying column',
                    dm is not None and int(dm.group(1)) == L + 1)
            if dm:
                s0, n0, M0 = int(dm.group(1)), int(dm.group(2)), int(dm.group(3))
                T.check(f'pairs_below_{low}_die: the dying column {M0} is below the cap {s0 + n0}', M0 < s0 + n0)
                T.check(f'pairs_below_{low}_die: one member of every pair other than the paid pair dies by column {M0}',
                        all(r == 0 or kill_from(r, s0, n0) <= M0 or kill_from(r + 1, s0, n0) <= M0 for r in pairs))
                T.check(f'pairs_below_{low}_die: the dying column {M0} is the smallest one',
                        max(min(kc[r], kc[r + 1]) for r in pairs if r != 0) == M0)
            T.check(f'no_adjacent_below_three_pow_{low}: the finite form on all pairs',
                    all(min(kc[r], kc[r + 1]) is not None for r in pairs if r != 0))
            CHILDREN[L] = pairs
        else:
            # the pair list of the level is the merge sort of the children of the pairs of the level
            # below (the odometer law on two modular digits of 4 ^ r), parsed from the Lean source
            prev = 'R15D.pairsThirteen' if L == 13 else f'pairsBelow{NAME[L - 1]}'
            dm = re.search(r'def pairsBelow' + Up + r' : List Nat :=\s*R11B\.msort \((' + re.escape(prev) +
                           r'\.flatMap \(pairChildren (\d+)\)\))', text)
            T.check(f'pairsBelow{Up}: the children of the pairs of the level below (lift digit {L - 1})',
                    dm is not None and dm.group(1).startswith(prev) and int(dm.group(2)) == L - 1)
            if L == 13:
                t15 = LEAN15D.read_text(encoding='utf8')
                prev_pairs = parse_nat_list(t15, 'pairsThirteen')
            else:
                prev_pairs = CHILDREN[L - 1]

            def kids(r):
                a, d = digit_mod(r, L), digit_mod(r, L - 1)
                return [r + t * 3 ** (L - 1) for t in range(3) if (a + t) % 3 != 2 and (a + t + d) % 3 != 2]
            children = sorted(x for r in prev_pairs for x in kids(r))
            CHILDREN[L] = children
            T.check(f'the children of the {len(prev_pairs)} pairs of the level below are the {len(pairs)} pairs below 3 ^ {L}',
                    children == pairs)
            T.check(f'pairs_below_{low}_count: fib {L + 1}', len(children) == FIB[L + 1])
            dm = re.search(r'theorem pairs_below_' + low + r'_die :.*?pairDiesFrom r (\d+) (\d+) (\d+)\)\)\) = true', text, re.S)
            T.check(f'pairs_below_{low}_die: the receipt searches from column {L + 1} to the dying column',
                    dm is not None and int(dm.group(1)) == L + 1)
            if dm:
                s0, n0, M0 = int(dm.group(1)), int(dm.group(2)), int(dm.group(3))
                T.check(f'pairs_below_{low}_die: the dying column {M0} is below the cap {s0 + n0}', M0 < s0 + n0)
                T.check(f'pairs_below_{low}_die: one member of every pair other than the paid pair dies by column {M0}',
                        all(r == 0 or kill_from(r, s0, n0) <= M0 or kill_from(r + 1, s0, n0) <= M0 for r in children))
                T.check(f'pairs_below_{low}_die: the dying column {M0} is the smallest one',
                        max(min(kc[r], kc[r + 1]) for r in children if r != 0) == M0)
            T.check(f'no_adjacent_below_three_pow_{low}: the finite form on all pairs',
                    all(min(kc[r], kc[r + 1]) is not None for r in children if r != 0))
    return S, kc


def gen(L):
    """Print the Lean literals of level L."""
    S = survivors(L)
    cap = 3 * L + 4
    n = cap - (L + 1)
    Up = NAME[L]
    print(f'def kills{Up} : List (Nat × Nat) :=')
    print(fmt_pairs([(r, kill_from(r, L + 1, n)) for r in S]))
    if L == 12:
        return
    pairs = [r for r in S if quiet_n(L + 1, r + 1)]
    print(f'\ndef pairsBelow{Up} : List Nat :=')
    print(fmt_nums(pairs))
    print(f'\ndef pairKillsBelow{Up} : List (Nat × Nat) :=')
    print(fmt_pairs([(kill_from(r, L + 1, 64), kill_from(r + 1, L + 1, 64)) for r in pairs]))


def fmt_nums(lst, per=12, width=7):
    out = ['[']
    for i in range(0, len(lst), per):
        out.append('    ' + ', '.join(f'{x:{width}d}' for x in lst[i:i + per]) + ',')
    out.append('  ]')
    return '\n'.join(out)


def fmt_pairs(lst, per=8):
    out = ['[']
    for i in range(0, len(lst), per):
        out.append('    ' + ', '.join(f'({a}, {b})' for a, b in lst[i:i + per]) + ',')
    out.append('  ]')
    return '\n'.join(out)


def main():
    args = sys.argv[1:]
    if args and args[0] == '--gen':
        for L in ([int(a) for a in args[1:]] or [12, 13, 14]):
            gen(L)
            print()
        return 0
    text = LEAN.read_text(encoding='utf8')
    levels = levels_of(text)
    print('levels with a section in', LEAN.name, ':', levels)
    T = Tally()
    for L in levels:
        check_level(T, L, text)
        print(f'level {L} done')
    total_m, total_x = T.total()
    for name in sorted(T.match):
        T.report(name)
    for name in sorted(T.mismatch):
        if name not in T.match:
            T.report(name)
    print(f'TOTAL MATCH {total_m} MISMATCH {total_x}')
    return 1 if total_x else 0


if __name__ == '__main__':
    sys.exit(main())

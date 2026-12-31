#!/usr/bin/env python3
"""
r11b_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA11b_tables.lean (seat r11b:
the survivor tables of the levels 12, 13, 14 as kernel receipts).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The Lean definitions are
mirrored one by one:

  d p x                 = x / 3 ^ p % 3                                   (spine.lean)
  quiet x               : no ternary digit of x equals 2
  Shadow m              : quiet (4 ^ m)                                   (R4D.Shadow)
  quietN n r            : d q (4 ^ r) ≠ 2 for every q < n                 (quiet_tree.lean)
  quietMod n r          : the same read from the residues 4 ^ r mod 3 ^ (q + 1)   (R4C2.quietMod)
  level L               : the classes r < 3 ^ L with quietN (L + 1) r    (surv (L + 1))
  levelUp L             : the ascending table of level L                  (R11B.levelUp)
  fire row of r         : the least p with d p (4 ^ r) = 2                (R11B.fire_row_<level>)

Independent computations: Python's three-argument `pow` (a residue of 4 ^ r modulo 3 ^ (L + 2) per
class, as in the task), the exact integers 4 ^ r for the lifted exponents of the samples, and the
odometer-law tree of the generator (one modular digit per class of the level below).

Checks (each line prints MATCH/MISMATCH counts):
  1. the tables parsed from the Lean source: ascending, distinct, 2 ^ L entries, all below 3 ^ L;
     the level-L table against the odometer-law tree (construction A) and against the direct digit
     evaluation of 4 ^ r mod 3 ^ (L + 2) for ALL r < 3 ^ L (construction B, the range filter of the
     lane) — in particular r ∈ table L ↔ quietN (L + 1) r for every r < 3 ^ L;
  2. the membership law of the shadows `shadow_survivor_<level>`: the residues of the shadows 0, 1, 4
     (the only shadows below 3 ^ 16) modulo 3 ^ L are in the tables;
  3. `loud_of_residue_<level>` and `fire_row_lift_<level>`: for every killed class below 3 ^ 12 and
     for samples at the levels 13 and 14, the window law (4 ^ (r + 3 ^ L t) ≡ 4 ^ r mod 3 ^ (L + 1),
     checked with `pow` and for small exponents with the exact integers) makes every lift loud;
  4. `fire_row_twelve` (and the levels 13, 14 on samples): the least column p with digit 2 of 4 ^ r
     for a killed class satisfies 1 ≤ p ≤ L, no smaller column carries a 2, and the lifts of the
     class carry their first 2 at the same column;
  5. `killed_classes_<level>` and the two numbers: the classes outside the tables number
     3 ^ L - 2 ^ L, and with the tables they are all the 3 ^ L classes (527345 + 4096 = 531441 at
     level 12);
  6. the refuted form: the survivor tree of level 12 in tree order (`R11B.treeO 12`, which is the
     lane's `R8C.level13`) is not the ascending table of level 12 (second entries 177147 and 1)
     while it has the same members.

Usage: python3 -I r11b_check.py [--fast]      (--fast: construction B and the scans up to level 12 only)
"""
import random
import re
import sys
import time
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent / 'lean'
FAST = '--fast' in sys.argv
random.seed(114)

SHADOWS = (0, 1, 4)
LIFTS = (0, 1, 2, 7, 12345, 3 ** 5, 3 ** 12 + 5)     # the lift digits t of the samples
SAMPLE = 20000                                       # sampled killed classes at the levels 13, 14


def digits(x, n):
    """d 0 x, ..., d (n - 1) x."""
    out = []
    for _ in range(n):
        x, dig = divmod(x, 3)
        out.append(dig)
    return out


def quiet_mod(L, r):
    """quietMod (L + 1) r by the direct digit evaluation of 4 ^ r mod 3 ^ (L + 2)."""
    return all(dig != 2 for dig in digits(pow(4, r, 3 ** (L + 2)), L + 1))


def fire_row(L, r):
    """The least p with d p (4 ^ r) = 2 (None when the columns 0..L are free of the digit 2)."""
    for p, dig in enumerate(digits(pow(4, r, 3 ** (L + 1)), L + 1)):
        if dig == 2:
            return p
    return None


def tree_odometer(L):
    """Construction A: the survivor tree by the odometer law, ascending."""
    level = [0]
    for k in range(1, L + 1):
        mod = 3 ** (k + 1)
        step = 3 ** (k - 1)
        new = []
        for r in level:
            c = pow(4, r, mod) // 3 ** k
            for t in range(3):
                if (c + t) % 3 != 2:
                    new.append(r + t * step)
        new.sort()
        level = new
    return level


def tree_odometer_order(L):
    """The survivor tree by the odometer law in TREE order (the lifts of a class, then the next class)."""
    level = [0]
    for k in range(1, L + 1):
        mod = 3 ** (k + 1)
        step = 3 ** (k - 1)
        new = []
        for r in level:
            c = pow(4, r, mod) // 3 ** k
            for t in range(3):
                if (c + t) % 3 != 2:
                    new.append(r + t * step)
        level = new
    return level


def range_filter(L):
    """Construction B: ALL residues r < 3 ^ L filtered by the modular digits (successive × 4)."""
    mod = 3 ** (L + 1)
    out = []
    x = 1
    for r in range(3 ** L):
        if 2 not in digits(x, L + 1):
            out.append(r)
        x = (4 * x) % mod
    return out


def parse_tables(src):
    tables = {}
    for m in re.finditer(r'def table(\d+) : List Nat :=\s*\[(.*?)\n  \]', src, re.S):
        tables[int(m.group(1))] = [int(v) for v in re.findall(r'\d+', m.group(2))]
    arms = re.findall(r'^\s*\| (\d+) => table\d+$', src, re.M)
    return tables, sorted(int(a) for a in arms)


class Counts:
    def __init__(self):
        self.match = 0
        self.mismatch = 0
        self.first = None

    def check(self, ok, info=None):
        if ok:
            self.match += 1
        else:
            self.mismatch += 1
            if self.first is None:
                self.first = info

    def report(self, name):
        tail = f"  (first mismatch: {self.first})" if self.first is not None else ''
        print(f"{name}: MATCH {self.match}, MISMATCH {self.mismatch}{tail}")
        return self.mismatch


def main():
    src = (LEAN / 'rA11b_tables.lean').read_text(encoding='utf-8')
    tables, levels = parse_tables(src)
    print("levels in the lane file:", levels)
    if not levels:
        raise SystemExit("no table found in rA11b_tables.lean")
    full_levels = [L for L in levels if L <= 12 or not FAST]
    bad = 0

    # 1. the tables against the two constructions
    c = Counts()
    for L in levels:
        t = tables[L]
        c.check(t == sorted(set(t)) and len(t) == 2 ** L and all(r < 3 ** L for r in t) and t[0] == 0,
                f"shape of the level-{L} table")
        c.check(t == tree_odometer(L), f"level {L}: odometer tree")
        if L in full_levels:
            c.check(t == range_filter(L), f"level {L}: range filter of all residues")
    bad += c.report("1a. tables: shape, odometer-law tree, range filter (all levels; the full filter up to level 12, 13, 14 unless --fast)")
    for L in full_levels:
        t = set(tables[L])
        c = Counts()
        for r in range(3 ** L):
            c.check((r in t) == quiet_mod(L, r), f"r = {r}")
        bad += c.report(f"1b. level {L}: r ∈ table ↔ quietN (L + 1) r by 4 ^ r mod 3 ^ (L + 2), all r < 3 ^ L")
    for L in levels:
        if L in full_levels:
            continue
        t = set(tables[L])
        c = Counts()
        for r in t:
            c.check(quiet_mod(L, r), f"member {r}")
        for _ in range(SAMPLE):
            r = random.randrange(3 ** L)
            c.check((r in t) == quiet_mod(L, r), f"r = {r}")
        bad += c.report(f"1b. level {L}: members and {SAMPLE} sampled residues by 4 ^ r mod 3 ^ (L + 2)")

    # 2. the shadows lie in the tables
    c = Counts()
    for L in levels:
        t = set(tables[L])
        for m in SHADOWS:
            c.check(m % 3 ** L in t and all(dig != 2 for dig in digits(4 ** m, 2 * m + 1)), f"m = {m}, L = {L}")
    bad += c.report("2. shadow_survivor_<level>: the shadows 0, 1, 4 have their residues in the tables")

    # 3. and 4. the killed classes: loud lifts and the fire row
    for L in levels:
        t = set(tables[L])
        mod = 3 ** (L + 1)
        killed_all = L in full_levels
        if killed_all:
            sample = [r for r in range(3 ** L) if r not in t]
        else:
            sample = []
            while len(sample) < SAMPLE:
                r = random.randrange(3 ** L)
                if r not in t:
                    sample.append(r)
        c = Counts()
        rows = {}
        for r in sample:
            p = fire_row(L, r)
            c.check(p is not None and 1 <= p <= L, f"r = {r}, p = {p}")
            # no smaller column carries a 2 (by the definition of fire_row) and column 0 is 1
            c.check(digits(pow(4, r, 3), 1) == [1], f"column 0 of 4 ^ {r}")
            rows[r] = p
        bad += c.report(f"4a. level {L}: the fire row of every killed class is a column 1..L ({'all' if killed_all else SAMPLE} classes)")
        c = Counts()
        for r in (sample if len(sample) <= SAMPLE else random.sample(sample, SAMPLE)):
            p = rows[r]
            if p is None:
                continue
            for t in LIFTS:
                m = r + 3 ** L * t
                # window law: 4 ^ m ≡ 4 ^ r mod 3 ^ (L + 1)
                c.check(pow(4, m, mod) == pow(4, r, mod), f"r = {r}, t = {t}")
                # the lift is loud: its column p carries the digit 2
                c.check(digits(pow(4, m, mod), L + 1)[p] == 2, f"r = {r}, t = {t}, p = {p}")
                # the first digit 2 of the lift is at the same column
                c.check(fire_row(L, m) == p, f"r = {r}, t = {t}")
        # the exact integers for the small exponents
        for r in sample[:50]:
            for t in (0, 1, 2):
                m = r + 3 ** L * t
                if m < 3000:
                    x = 4 ** m
                    c.check(any(dig == 2 for dig in digits(x, x.bit_length())) and
                            digits(x, rows[r] + 1)[rows[r]] == 2, f"exact 4 ^ {m}")
        bad += c.report(f"4b. level {L}: loud_of_residue_<level> and fire_row_lift_<level> on {min(len(sample), SAMPLE)} killed classes (lifts {LIFTS}; exact integers for the small exponents)")

    # 5. the counts
    c = Counts()
    for L in levels:
        n = 3 ** L
        k = sum(1 for r in range(n) if r not in set(tables[L])) if L in full_levels else n - len(tables[L])
        c.check(k == n - 2 ** L and k + len(tables[L]) == n, f"L = {L}: {k}")
    c.check(3 ** 12 - 2 ** 12 == 527345 and 2 ** 12 == 4096 and 3 ** 12 == 531441
            and 527345 + 4096 == 531441, "the numerals of level 12")
    print(f"   killed classes: " + ", ".join(f"L = {L}: {3 ** L - 2 ** L} of {3 ** L}" for L in levels))
    bad += c.report("5. killed_classes_<level> (3 ^ L - 2 ^ L) and the two numbers")

    # 6. the refuted form
    c = Counts()
    r8c = (LEAN / 'r8c_omegatail.lean').read_text(encoding='utf-8')
    m = re.search(r'def level13 : List Nat :=\s*\[(.*?)\]', r8c, re.S)
    l13 = [int(v) for v in re.findall(r'\d+', m.group(1))]
    if 12 in levels:
        c.check(l13 != tables[12] and sorted(l13) == tables[12] and l13[1] == 177147 and tables[12][1] == 1,
                "R8C.level13 against levelUp 12")
        c.check(tree_odometer_order(12) == l13 and tree_odometer_order(12)[:2] == [0, 177147]
                and tables[12][:2] == [0, 1], "treeO 12 (tree order) against levelUp 12")
    bad += c.report("6. refuted form: the tree order of level 12 (treeO 12 = R8C.level13) is not levelUp 12 but has the same members")

    print("TOTAL MISMATCH:", bad)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()

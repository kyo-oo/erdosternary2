#!/usr/bin/env python3
"""
r9c_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/r9c_separation.lean
(seat r9c: the separation attack and the perfect binary tree of the monolith in core Lean).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The Lean definitions are
mirrored exactly:

  d p x             = x / 3 ^ p % 3                                           (spine.lean)
  cleanQuot m       = (4 ^ m - 1) / 3                                         (R9C)
  geomSum m         = 0, geomSum m + 4 ^ m                                    (R9C)
  Quiet x           : every ternary digit of x is 0 or 1                      (R9C)
  EternallyShadowed m / R4D.Shadow m : no ternary digit of 4 ^ m equals 2
  mod_pow_split     : n % 3 ^ (k + 1) = n % 3 ^ k + 3 ^ k * d k n
  half k            = (3 ^ k - 1) / 2   (the bottom half of the window at scale k)
  lift L r t        = r + t * 3 ^ L
  surv (L + 1)      : the residues r < 3 ^ L whose columns 0 .. L of 4 ^ r carry no digit 2
  survivorClasses L : surv (L + 1)          (the classes of the clean words, r7a_generator.lean)
  winClean w B      : no digit 2 in the columns 0 .. B-1 of w (a Bool scan)
  survivorTable5 / survivorTable6 / survivorTable7 : the tables of the monolith, parsed from
                      r9c_separation.lean and compared with GSTShadowSeparationAttack.lean,
                      GSTShadowPerfectTree.lean, r4c2_modpow.lean (level8Up) and r4d_element.lean
                      (level8)

The digits of 4 ^ K are read from its residue modulo 3 ^ 65 (exact); every exponent without a digit
2 in the columns 0 .. 64 is checked once more against the exact integer 4 ^ K.  The quotient word
identity `4 ^ m = 3 * ((4 ^ m - 1) / 3) + 1` is checked on the exact integers 4 ^ m for every
m < 3 ^ L, and every digit statement is checked on all columns of the exact integers for m < 1500.

Checks (each line prints MATCH/MISMATCH counts; everything on all m < 3 ^ L, L = 12, unless stated):
  0. the tables: the three tables of the monolith against the direct enumeration, level8Up, level8;
  1. the clean quotient on the exact integers 4 ^ m (all m); the digit shift, the geometric sum and
     the clean-word reduction (columns < 64 for all m; all columns for m < 1500);
  2. the window laws (window scales k ≤ 65 for all m; every scale for m < 1500; arbitrary n < 20000);
  3. the perfect tree: the LTE unit law, the child laws, two children, the perfect tree, the killed
     classes (levels 0 .. 7), for every survivor class of every level L ≤ 8 and every m < 3 ^ L;
  4. the tables at levels 5, 6, 7: the winClean receipts, the identification with the survivor
     classes and with level8, the counts, the separations and the reach, for every m < 3 ^ L;
  5. the receipt THE_REMAINING_CONTENT and its forms (odd exponents, even exponents).

Usage: python3 -I r9c_check.py [--fast]      (--fast: all m < 3 ^ 10)
"""
import re
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / 'lean'
ROOT = HERE.parent.parent
FAST = '--fast' in sys.argv
L = 10 if FAST else 12           # every m < 3 ^ L
N = 3 ** L
W = 64                          # window columns read from the residue modulo 3 ^ (W + 1)
M0 = 1500                       # exponents checked on the exact integer 4 ^ m (every column)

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


def tern(x):
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out  # LSB first, without leading zeros


def digits_mod(K, n=W):
    """Columns 0 .. n-1 of 4 ^ K from its residue modulo 3 ^ n (exact)."""
    x = pow(4, K, 3 ** n)
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def quietN(n, r):
    return all(v != 2 for v in digits_mod(r, n))


def half(k):
    return (3 ** k - 1) // 2


def win_clean(w, B):
    for _ in range(B):
        if w % 3 == 2:
            return False
        w //= 3
    return True


def geom_sum(m):
    g = 0
    for i in range(m):
        g += 4 ** i
    return g


def parse_list(text, name):
    m = re.search(r'def ' + name + r' : List Nat :=\s*\[(.*?)\]', text, re.S)
    return [int(x) for x in re.findall(r'\d+', m.group(1))]


# ---- 0. the tables ----
src = (LEAN / 'r9c_separation.lean').read_text()
mono = (ROOT / 'GSTShadowPerfectTree.lean').read_text()
mono5 = (ROOT / 'GSTShadowSeparationAttack.lean').read_text()
table5 = parse_list(src, 'survivorTable5')
table6 = parse_list(src, 'survivorTable6')
table7 = parse_list(src, 'survivorTable7')
level8Up = parse_list((LEAN / 'r4c2_modpow.lean').read_text(), 'level8Up')
level8 = parse_list((LEAN / 'r4d_element.lean').read_text(), 'level8')
print(f'=== 0. the tables: level 5 {len(table5)} entries, level 6 {len(table6)}, level 7 {len(table7)}')
t0 = time.time()
direct5 = sorted(r for r in range(243) if quietN(6, r))
direct6 = sorted(r for r in range(729) if quietN(7, r))
direct7 = sorted(r for r in range(2187) if quietN(8, r))
check('survivorTable5 = monolith table = the 32 classes quiet below column 6',
      table5 == parse_list(mono5, 'survivorTable5') == direct5 and len(table5) == 32)
check('survivorTable6 = monolith table = the 64 classes quiet below column 7',
      table6 == parse_list(mono, 'survivorTable6') == direct6 and len(table6) == 64)
check('survivorTable7 = monolith table = the 128 classes quiet below column 8 = R4C2.level8Up',
      table7 == parse_list(mono, 'survivorTable7') == direct7 == level8Up and len(table7) == 128)
check('survivorTable7 is the level-8 table of r4d_element.lean as a set', sorted(level8) == table7)
check('counts of the killed classes: 211 (of 243), 665 (of 729), 2059 (of 2187)',
      (243 - len(table5), 729 - len(table6), 2187 - len(table7)) == (211, 665, 2059))
print(f'    ({time.time() - t0:.1f} s)')

# the survivor tree by the lift law (surv[L] = surv L of quiet_tree.lean; surv 0 = surv 1 = [0])
surv = {0: [0], 1: [0]}
for Lv in range(0, 8):                  # surv (Lv + 2) = the lifts of surv (Lv + 1) by t * 3 ^ Lv
    nxt = []
    for r in surv[Lv + 1]:
        for t in range(3):
            y = r + t * 3 ** Lv
            if quietN(Lv + 2, y):
                nxt.append(y)
    surv[Lv + 2] = nxt
ssets = {Lv: set(surv[Lv]) for Lv in surv}
for Lv in range(1, 8):
    check(f'surv {Lv + 1} by lifts = direct enumeration ({3 ** Lv} residues)',
          sorted(surv[Lv + 1]) == sorted(r for r in range(3 ** Lv) if quietN(Lv + 1, r)))
    check(f'surv {Lv + 1} has 2 ^ {Lv} entries', len(surv[Lv + 1]) == 2 ** Lv)
check('surv 7 = survivorTable6 as sets (the level-6 table is the lane\'s surv 7)', ssets[7] == set(table6))
check('surv 8 = survivorTable7 = level8 as sets', ssets[8] == set(table7) == set(level8))
check('surv 6 = survivorTable5 as sets', ssets[6] == set(table5))

# ---- 1. the clean quotient on the exact integers ----
print(f'=== 1. the clean quotient: 4 ^ m = 3 * ((4 ^ m - 1) / 3) + 1 on the exact integers, all m < 3 ^ {L}')
t0 = time.time()
x = 1
ok = True
first_bad = None
for m in range(N):
    if x != 3 * ((x - 1) // 3) + 1:
        ok = False
        first_bad = m
        break
    x *= 4
check('pow4_eq_succ_three_mul_cleanQuot on the exact integers 4 ^ m', ok, first_bad)
print(f'    ({time.time() - t0:.1f} s)')

print(f'=== 1b. the quotient word, the geometric sum and the clean-word reduction '
      f'(columns < {W} for all m < 3 ^ {L}; all columns for m < {M0})')
t0 = time.time()
ok = {'zero': True, 'shift': True, 'geom': True, 'shadow': True, 'quiet': True, 'gate': True}
for m in range(M0):
    x = 4 ** m
    tx = tern(x)
    cq = (x - 1) // 3
    tc = tern(cq)
    ok['zero'] &= tx[0] == 1
    ok['shift'] &= tx[1:] == tc
    ok['geom'] &= cq == geom_sum(m)
    ok['shadow'] &= (2 not in tx) == (2 not in tc)
    ok['quiet'] &= (2 not in tc) == (max(tc) <= 1 if tc else True)
    ok['gate'] &= (2 in tx) == (2 in tc)
check('digit3_pow4_zero: column 0 of 4 ^ m is 1 (exact, all columns)', ok['zero'])
check('digit3_pow4_succ: columns 1.. of 4 ^ m are the columns 0.. of the quotient word (exact)',
      ok['shift'])
check('cleanQuot_eq_geomSum (exact)', ok['geom'])
check('Shadow m ↔ Quiet (cleanQuot m) (exact)', ok['shadow'])
check('Quiet (cleanQuot m) ↔ every digit of the quotient word is 0 or 1 (exact)', ok['quiet'])
check('the clean-word equation: 4 ^ m has a digit 2 ↔ the quotient word has a digit 2 (exact)', ok['gate'])
print(f'    ({time.time() - t0:.1f} s)')

# ---- the exponent loop: window digits and window values ----
t0 = time.time()
SH = []
cnt = {k: 0 for k in ('zero', 'shift', 'shadow', 'gate', 'split', 'cleanhalf', 'dirty', 'bottom',
                      'dirtysep', 'split2')}
for m in range(N):
    dg = digits_mod(m, W + 1)            # columns 0 .. W of 4 ^ m
    r = value = 0
    for b in reversed(dg):
        r = 3 * r + b
    # r = 4 ^ m % 3 ^ (W + 1); the window values 4 ^ m % 3 ^ k for k ≤ W + 1 are r % 3 ^ k
    vk = [r % 3 ** k for k in range(W + 2)]
    if dg[0] != 1:
        cnt['zero'] += 1
    # the quotient word modulo 3 ^ W is (r - 1) / 3; its column q is column q + 1 of 4 ^ m
    cq = (r - 1) // 3
    if any(d(q, cq) != dg[q + 1] for q in range(W)):
        cnt['shift'] += 1
    shadow = 2 not in dg
    quiet_cq = 2 not in dg[1:]
    if shadow != quiet_cq:
        cnt['shadow'] += 1
    if (2 in dg) != (2 in dg[1:]):
        cnt['gate'] += 1
    if any(vk[k + 1] != vk[k] + 3 ** k * d(k, r) for k in range(W + 1)):
        cnt['split'] += 1
    if any(vk[k] > half(k) for k in range(W + 2) if 2 not in dg[:k]):
        cnt['cleanhalf'] += 1
    p = next((i for i, b in enumerate(dg[:W]) if b == 2), None)
    if p is not None and not half(p + 1) < vk[p + 1]:
        cnt['dirty'] += 1
    bottom = all(vk[k] <= half(k) for k in range(W + 2))
    if (2 not in dg[:W]) != bottom:
        cnt['bottom'] += 1
    if shadow and not bottom:
        cnt['dirtysep'] += 1
    if any(r % 3 ** (k + 1) != r % 3 ** k + 3 ** k * d(k, r) for k in (0, 1, 2, 5, 17, 40, 63)):
        cnt['split2'] += 1
    if shadow:
        SH.append(m)
check('digit3_pow4_zero (window): column 0 of 4 ^ m is 1', cnt['zero'] == 0, cnt['zero'])
check('digit3_pow4_succ (window): column q of (4 ^ m - 1) / 3 is column q + 1 of 4 ^ m, q < 64',
      cnt['shift'] == 0, cnt['shift'])
check('Shadow m ↔ Quiet (cleanQuot m) (window)', cnt['shadow'] == 0, cnt['shadow'])
check('gate form (window): 4 ^ m has a digit 2 ↔ the quotient word has a digit 2', cnt['gate'] == 0,
      cnt['gate'])
check('mod_pow_split (window): 4 ^ m % 3 ^ (k+1) = 4 ^ m % 3 ^ k + 3 ^ k * d k (4 ^ m), k ≤ 64',
      cnt['split'] == 0, cnt['split'])
check('mod_pow_split (window, python % and // on the residue), k ∈ {0, 1, 2, 5, 17, 40, 63}',
      cnt['split2'] == 0, cnt['split2'])
check('clean_window_bottom_half (window): no digit 2 below k → 4 ^ m % 3 ^ k ≤ (3 ^ k - 1) / 2',
      cnt['cleanhalf'] == 0, cnt['cleanhalf'])
check('dirty_digit_top_escape (window): digit 2 in column p → (3 ^ (p+1) - 1) / 2 < 4 ^ m % 3 ^ (p+1)',
      cnt['dirty'] == 0, cnt['dirty'])
check('eternally_shadowed_iff_bottom_half (window): no digit 2 in columns 0..64 ↔ every window in '
      'the bottom half', cnt['bottom'] == 0, cnt['bottom'])
check('separated_of_dirty_digit / eternally_shadowed_iff_bottom_half: a quiet window has every '
      'window in the bottom half', cnt['dirtysep'] == 0, cnt['dirtysep'])
print(f'    ({time.time() - t0:.1f} s); {len(SH)} exponents without a digit 2 in the window: {SH[:8]}')
check('the exponents without a digit 2 in the columns 0..64 are quiet on the exact integers',
      all(2 not in tern(4 ** m) for m in SH))
check(f'the shadows below 3 ^ {L} are exactly 0, 1, 4', sorted(SH) == [0, 1, 4])
check('separated_of_leading_digit_two: the shadows 0, 1, 4 satisfy 2 * 3 ^ ℓ ≤ 4 ^ m < 3 ^ (ℓ + 1) '
      'for no ℓ < 20', all(not (2 * 3 ** l <= 4 ** m < 3 ** (l + 1)) for m in SH for l in range(20)))
check('every m with 5 ≤ m < 3 ^ L has a digit 2 (so the gate and the clean-word equation hold below '
      '3 ^ L)', SH == [0, 1, 4])

# ---- 2. the window laws on every scale and on arbitrary numbers ----
print(f'=== 2. the window laws on every scale (m < {M0}) and on arbitrary numbers n < 20000')
t0 = time.time()
ok = {'bottom': True, 'clean': True, 'split': True, 'dirty': True, 'lead': True, 'leadsep': True}
for m in range(M0):
    x = 4 ** m
    tx = tern(x)
    nb = len(tx)
    shadow = 2 not in tx
    ok['bottom'] &= shadow == all(x % 3 ** k <= half(k) for k in range(nb + 2))
    for k in range(nb + 2):
        if 2 not in tx[:k]:
            ok['clean'] &= x % 3 ** k <= half(k)
        ok['split'] &= x % 3 ** (k + 1) == x % 3 ** k + 3 ** k * d(k, x)
    first = next((p for p, b in enumerate(tx) if b == 2), None)
    if first is not None:
        ok['dirty'] &= half(first + 1) < x % 3 ** (first + 1)
    ell = nb - 1
    lead_two = 2 * 3 ** ell <= x
    ok['lead'] &= (tx[ell] == 2) == lead_two
    if lead_two:
        ok['leadsep'] &= not shadow
check('eternally_shadowed_iff_bottom_half (every scale, exact)', ok['bottom'])
check('clean_window_bottom_half (every scale, exact)', ok['clean'])
check('mod_pow_split (every scale, exact)', ok['split'])
check('dirty_digit_top_escape (exact): the first dirty window escapes the bottom half', ok['dirty'])
check('the leading ternary digit of 4 ^ m is 2 exactly when 2 * 3 ^ ℓ ≤ 4 ^ m < 3 ^ (ℓ + 1)', ok['lead'])
check('separated_of_leading_digit_two: a leading digit 2 → not a shadow', ok['leadsep'])
ok_split = ok_clean = True
for n in range(20000):
    tx = tern(n)
    for k in range(13):
        ok_split &= n % 3 ** (k + 1) == n % 3 ** k + 3 ** k * d(k, n)
    for k in range(len(tx) + 2):
        if 2 not in tx[:k]:
            ok_clean &= n % 3 ** k <= half(k)
check('mod_pow_split on arbitrary n < 20000, k < 13', ok_split)
check('clean_window_bottom_half on arbitrary n < 20000 (every scale)', ok_clean)
check('three_pow_half: 2 * ((3 ^ k - 1) / 2) = 3 ^ k - 1 for k < 20',
      all(2 * half(k) == 3 ** k - 1 for k in range(20)))
check('three_pow_odd: 3 ^ k is odd for k < 20', all(3 ** k % 2 == 1 for k in range(20)))
print(f'    ({time.time() - t0:.1f} s)')

# ---- 3. the perfect tree ----
print('=== 3. the perfect tree: the LTE unit law, the child laws, two children, the killed classes')
t0 = time.time()
check('pow4_three_pow_unit: 4 ^ (3 ^ L) % 3 ^ (L + 2) = 1 + 3 ^ (L + 1) for L < 16',
      all(pow(4, 3 ** Lv, 3 ** (Lv + 2)) == 1 + 3 ** (Lv + 1) for Lv in range(16)))
ok = {'rows': True, 'top': True, 'two': True, 'child': True, 'above': True, 'killedlift': True}
for Lv in range(0, 8):
    nxt = ssets[Lv + 2]
    for r in surv[Lv + 1]:
        dr = digits_mod(r, Lv + 2)
        c = dr[Lv + 1]
        kids = []
        for t in range(3):
            y = r + t * 3 ** Lv
            dy = digits_mod(y, Lv + 2)
            ok['rows'] &= dy[:Lv + 1] == dr[:Lv + 1]
            ok['top'] &= dy[Lv + 1] == (c + t) % 3
            if 2 not in dy:
                kids.append(t)
                ok['child'] &= y in nxt and y < 3 ** (Lv + 1)
            else:
                ok['killedlift'] &= dy[Lv + 1] == 2 and 2 not in dy[:Lv + 1]
        ok['two'] &= kids == [t for t in range(3) if (c + t) % 3 != 2] and len(kids) == 2
        above = [rp for rp in range(r, 3 ** (Lv + 1), 3 ** Lv) if rp in nxt]
        ok['above'] &= above == [r + t * 3 ** Lv for t in kids]
check('shadow_child_rows: rows ≤ L of a child are the rows of the parent (levels 0..7)', ok['rows'])
check('shadow_child_top: row L + 1 of a child is (row L + 1 of the parent + t) % 3', ok['top'])
check('shadow_two_children: exactly two lifts survive, the ones with (c + t) % 3 ≠ 2', ok['two'])
check('shadow_perfect_binary_tree: a surviving child is a class of the next level', ok['child'])
check('shadow_perfect_binary_tree: every survivor above r is one of the two children', ok['above'])
check('the killed lift dies exactly in row L + 1', ok['killedlift'])
# the killed-class theorem on all m < N for the levels 0 .. 7 (residue tables)
killed_tab = {}
for Lv in range(8):
    # killed_tab[L][rr] : 4 ^ rr owns a digit 2 below column L + 1
    killed_tab[Lv] = [any(b == 2 for b in digits_mod(rr, Lv + 1)) for rr in range(3 ** Lv)]
bad = {Lv: 0 for Lv in range(8)}
for m in range(N):
    for Lv in range(8):
        cls = m % 3 ** Lv
        if cls not in ssets[Lv + 1] and not killed_tab[Lv][cls]:
            bad[Lv] += 1
for Lv in range(8):
    check(f'killed_class_early_digit_two at level {Lv}: m % 3 ^ L off level L + 1 → a digit 2 below '
          f'column L + 1 of 4 ^ m', bad[Lv] == 0, bad[Lv])
print(f'    ({time.time() - t0:.1f} s)')

# ---- 4. the tables at levels 5, 6, 7 ----
print(f'=== 4. the tables on all m < 3 ^ {L}')
t0 = time.time()
check('survivor_table6_receipt: winClean (modPow 4 r (3 ^ 7)) 7 = survivor6 r for r < 729',
      all(win_clean(pow(4, r, 3 ** 7), 7) == (r in table6) for r in range(729)))
check('survivor_table6_filter: the modular test quietMod 7 keeps the table',
      [r for r in range(729) if quietN(7, r)] == table6)
check('survivor6_iff_survivorClasses: survivor6 r ↔ r ∈ surv 7 for r < 729',
      all((r in table6) == (r in ssets[7]) for r in range(729)))
check('survivor7_iff_survivorClasses: survivor7 r ↔ r ∈ surv 8 for r < 2187',
      all((r in table7) == (r in ssets[8]) for r in range(2187)))
check('survivor_table7_filter / R4C2.range_filter_mod: the modular test quietMod 8 keeps the table',
      [r for r in range(2187) if quietN(8, r)] == table7 == level8Up)
check('survivor_table7_receipt: winClean (modPow 4 r (3 ^ 8)) 8 = survivor7 r for r < 2187',
      all(win_clean(pow(4, r, 3 ** 8), 8) == (r in table7) for r in range(2187)))
check('survivor7_iff_level8: survivor7 r ↔ r ∈ level8 for r < 2187',
      all((r in table7) == (r in level8) for r in range(2187)))
check('survivor_table5_receipt: winClean (modPow 4 r (3 ^ 6)) 6 = survivor5 r for r < 243',
      all(win_clean(pow(4, r, 3 ** 6), 6) == (r in table5) for r in range(243)))
check('survivor5_iff_survivorClasses: survivor5 r ↔ r ∈ surv 6 for r < 243',
      all((r in table5) == (r in ssets[6]) for r in range(243)))
check('winClean_iff: winClean w B = true ↔ no digit 2 below column B, w < 3 ^ 8, B ≤ 8',
      all(win_clean(w, B) == (2 not in tern(w)[:B]) for w in range(3 ** 8) for B in range(9)))
check('survivor6_count_receipt: 64 survivors, 665 killed', len(table6) == 64 and 729 - 64 == 665)
check('survivor7_count_receipt: 128 survivors, 2059 killed', len(table7) == 128 and 2187 - 128 == 2059)
check('survivor5_count_receipt: 32 survivors, 211 killed', len(table5) == 32 and 243 - 32 == 211)
# per-exponent statements from residue tables
q7 = [quietN(7, rr) for rr in range(729)]
q8 = [quietN(8, rr) for rr in range(2187)]
q6 = [quietN(6, rr) for rr in range(243)]
t6, t7, t5 = set(table6), set(table7), set(table5)
bad = {k: 0 for k in ('reach6', 'sep6', 'iff6', 'reach7', 'sep7', 'iff7', 'reach5', 'sep5', 'iff5')}
for m in range(N):
    r6, r7, r5 = m % 729, m % 2187, m % 243
    in6, in7, in5 = r6 in t6, r7 in t7, r5 in t5
    if not (in6 or not q7[r6]):
        bad['reach6'] += 1
    if (not in6) and q7[r6]:
        bad['sep6'] += 1
    if in6 != q7[r6]:
        bad['iff6'] += 1
    if not (in7 or not q8[r7]):
        bad['reach7'] += 1
    if (not in7) and q8[r7]:
        bad['sep7'] += 1
    if in7 != q8[r7]:
        bad['iff7'] += 1
    if not (in5 or not q6[r5]):
        bad['reach5'] += 1
    if (not in5) and q6[r5]:
        bad['sep5'] += 1
    if in5 != q6[r5]:
        bad['iff5'] += 1
check('level_six_reach: m % 729 in the table, or a digit 2 of 4 ^ m below column 7', bad['reach6'] == 0)
check('separation_level_six: m % 729 off the table → a digit 2 of 4 ^ m below column 7',
      bad['sep6'] == 0)
check('survivor6_iff_survivorClasses (all m): m % 729 in the table ↔ 4 ^ m quiet below column 7',
      bad['iff6'] == 0)
check('level_seven_reach: m % 2187 in the table, or a digit 2 of 4 ^ m below column 8',
      bad['reach7'] == 0)
check('separation_level_seven: m % 2187 off the table → a digit 2 of 4 ^ m below column 8',
      bad['sep7'] == 0)
check('survivor7_iff_survivorClasses (all m): m % 2187 in the table ↔ 4 ^ m quiet below column 8',
      bad['iff7'] == 0)
check('level_five_reach: m % 243 in the table, or a digit 2 of 4 ^ m below column 6', bad['reach5'] == 0)
check('separation_level_five: m % 243 off the table → a digit 2 of 4 ^ m below column 6',
      bad['sep5'] == 0)
check('survivor5_iff_survivorClasses (all m): m % 243 in the table ↔ 4 ^ m quiet below column 6',
      bad['iff5'] == 0)
check('the shadows 0, 1, 4 pass every table (survivor classes at every level)',
      all(all(m % 3 ** k in ssets[k + 1] for k in range(8)) for m in (0, 1, 4)))
print(f'    ({time.time() - t0:.1f} s)')

# ---- 5. the receipt ----
print(f'=== 5. THE_REMAINING_CONTENT: the odd rows and the even rows, n < 2 * 3 ^ {L}')
t0 = time.time()
check('odd n ≥ 9: 2 ^ n ≡ 2, 5 or 8 (mod 9), so column 0 of 2 ^ n is 2 (odd_loud)',
      all(pow(2, n, 9) in (2, 5, 8) for n in range(9, 2 * N, 2)))
check('odd n: 2 ^ n has a ternary digit 2 (exact, n < 3000)',
      all(2 in tern(2 ** n) for n in range(9, 3000, 2)))
check('comparator_iff_even_digit_two (exact): 2 ^ (2 m) = 4 ^ m has a digit 2 for m ≥ 5, m < 1500',
      all(2 in tern(2 ** (2 * m)) for m in range(5, M0)))
check('remaining_content_iff_gate / gate_iff_clean_word_equation: below 3 ^ L the shadows are 0, 1, 4 '
      'and every m ≥ 5 has a digit 2 in its quotient word (window)',
      SH == [0, 1, 4])
print(f'    ({time.time() - t0:.1f} s)')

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

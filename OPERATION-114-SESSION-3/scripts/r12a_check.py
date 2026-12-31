#!/usr/bin/env python3
"""r12a_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA12a_happy.lean.

Seat r12a (selector round 12, seat a): the Happy cells of 4 ^ K, the obstruction language of the
carry automaton, the universal families of the climb, the linked-pair laws and the receipts.

Every universal theorem of the Lean file is translated to exact integer arithmetic and tested on
every exponent K < 3 ^ 13 = 1594323 (window of B = 80 columns; the few exponents whose first Happy
column lies above the window are scanned up to column 160), on all exponents of the residue
families below 3 ^ 13, and on random digit strings for the laws about the language.  The refuted
forms are checked with their smallest counterexamples.

Digit convention of the lane: d p x = x / 3 ^ p % 3 (LSB-indexed).
  carry4 N p = (4 * (N % 3 ^ p)) / 3 ^ p
  HappyCell C d : d = 2 and (C = 0 or C = 3)
  Lang c l     : the digit string l creates no Happy cell when read by the carry transducer from c
  win N s k    : the digits of N in the columns s..s + k - 1

Checks (each prints MATCH / MISMATCH counts):
   1. carry4_of_quiet_prefix_digit (carry into p = digit p - 1 on a quiet prefix)
   2. happy_of_shared_two, happy_of_succ_loud, happy_iff_shared_digit (shared digit 2 = Happy)
   3. happy_of_adjacent_twos (two adjacent digit 2: one cell Happy)
   4. first_two_happy_iff_zero_below, climb_of_first_two_zero_below
   5. happy_of_zero_below, climb_of_zero_below
   6. cong_mul_e / digits_of_residue / carry4_residue_zero / happy_of_residue / climb_of_residue
      (K = 3 ^ j * (10 + 27 w) and 3 ^ j * (13 + 27 w), j >= 2, all such K < 3 ^ 13)
   7. climb_of_three_ones (three adjacent digit 1 of 4 ^ K give two adjacent digit 2 of 4 ^ (K + 1))
   8. carry4_eq_strCarry (the carry is the transducer reading the window)
   9. no_happy_window_iff, no_happy_iff (finite-window law per column)
  10. no_happy_iff_finite, climb_fail_iff_lang (the obstruction theorem in finite form)
  11. lang_prefix, lang_zeros, lang_append_zeros, langB_iff, lang_of_obs (laws of the language)
  12. obstruction_rejects_60, win_split, win_of_lt, climb_of_obstruction (8 <= K < 200)
  13. shared_first_two_iff (first digit 2 shared with 4 ^ (K + 1) iff zero below)
  14. first_two_succ_not_happy (a digit 2 of 4 ^ (K + 1) below the first digit 2 of 4 ^ K)
  15. happy_columns_60, first_happy_200 (the receipt tables)
  16. the refuted forms with their smallest counterexamples
"""

import random
import sys
from collections import Counter

LIM = 3 ** 13             # all exponents K < 3 ^ 13
B = 80                    # window of columns 0..B - 1
MOD = 3 ** B
POW3 = [3 ** p for p in range(B + 2)]

match = Counter()
mismatch = Counter()
first_mismatch = {}
refuted = Counter()
smallest_refuted = {}


def record(name, ok, info=None):
    if ok:
        match[name] += 1
    else:
        mismatch[name] += 1
        first_mismatch.setdefault(name, info)


def refute(name, holds, witness):
    """`holds` is the truth value of a form claimed to be false; a false value is a counterexample."""
    if not holds:
        refuted[name] += 1
        if name not in smallest_refuted or witness < smallest_refuted[name]:
            smallest_refuted[name] = witness


def step(c, a):
    return (c + 4 * a) // 3


def lang(c, l):
    for a in l:
        if a == 2 and (c == 0 or c == 3):
            return False
        c = step(c, a)
    return True


def langB(c, l):
    for a in l:
        if not (a != 2 or c == 1 or c == 2):
            return False
        c = step(c, a)
    return True


def strCarry(c, l):
    for a in l:
        c = step(c, a)
    return c


def carry4(N, p):
    return (4 * (N % POW3[p])) // POW3[p]


def digits_window(N, n):
    out = []
    for _ in range(n):
        out.append(N % 3)
        N //= 3
    return out


def carries(dg):
    c = 0
    out = []
    for a in dg:
        out.append(c)
        c = (4 * a + c) // 3
    return out


def happy(dg, cs, p):
    return dg[p] == 2 and cs[p] in (0, 3)


def first_two(dg):
    for p, a in enumerate(dg):
        if a == 2:
            return p
    return None


def first_happy(dg, cs, start=3):
    for p in range(start, len(dg)):
        if happy(dg, cs, p):
            return p
    return None


def full_digits(N):
    out = []
    while N:
        out.append(N % 3)
        N //= 3
    return out


def in_block_form(l):
    """l = blocks * tail, blocks "02" or {0,1}*"12", tail in {0,1}* (the Lean predicate Obs)"""
    i = 0
    n = len(l)
    while i < n:
        j = i
        while j < n and l[j] != 2:
            j += 1
        if j == n:
            return all(a in (0, 1) for a in l[i:])
        block = l[i:j + 1]
        if block == [0, 2] or (len(block) >= 2 and block[-2] == 1 and all(a in (0, 1) for a in block[:-1])):
            i = j + 1
        else:
            return False
    return True


E = {}                    # e j = (4 ^ (3 ^ j) - 1) / 3 ^ (j + 1), cached


def e_val(j):
    if j not in E:
        E[j] = (4 ** POW3[j] - 1) // POW3[j + 1]
    return E[j]


# ------------------------------------------------------------------ 1..10, 13, 14 on all K < 3 ^ 13
max_first_happy = (0, None)
max_q = (0, None)
succ_cases = Counter()
for K in range(LIM):
    N = pow(4, K, MOD)
    dg = digits_window(N, B)
    cs = carries(dg)
    # 8. exact carries (not the transducer) in a few columns
    for p in (0, 1, 2, 3, 7, 20, 60):
        record("8 carry4 = transducer (exact prefix value)", carry4(N, p) == cs[p], (K, p))
    N1 = pow(4, K + 1, MOD)
    dg1 = digits_window(N1, B)
    cs1 = carries(dg1)
    q = first_two(dg)
    # 1. carry at the end of a quiet prefix
    p = 0
    while p < B and dg[p] != 2:
        p += 1
    for r in range(1, min(p, B - 1) + 1):
        record("1 carry4_of_quiet_prefix_digit", cs[r] == dg[r - 1], (K, r))
    # 2. shared digit 2
    for p in range(B):
        if dg[p] == 2:
            shared = dg1[p] == 2
            record("2 shared digit 2 is a Happy cell (happy_iff_shared_digit)", happy(dg, cs, p) == shared, (K, p))
            if shared:
                record("2 happy_of_shared_two / happy_of_succ_loud", happy(dg, cs, p), (K, p))
                if p >= 3:
                    record("2 climb_of_shared_two", happy(dg, cs, p), (K, p))
    # 3. adjacent digit 2
    for p in range(B - 1):
        if dg[p] == 2 and dg[p + 1] == 2:
            record("3 happy_of_adjacent_twos", happy(dg, cs, p) or happy(dg, cs, p + 1), (K, p))
            if p >= 3:
                record("3 climb_of_adjacent_twos", happy(dg, cs, p) or happy(dg, cs, p + 1), (K, p))
    # 4. the first digit 2
    if q is not None:
        if q >= 1:
            record("4 first_two_happy_iff_zero_below", happy(dg, cs, q) == (dg[q - 1] == 0), (K, q))
            if q >= 3 and dg[q - 1] == 0:
                record("4 climb_of_first_two_zero_below", happy(dg, cs, q), (K, q))
        if q > max_q[0]:
            max_q = (q, K)
    # 5. a digit 2 preceded by a zero
    for p in range(2, B):
        if dg[p] == 2 and dg[p - 1] == 0 and dg[p - 2] != 2:
            record("5 happy_of_zero_below", happy(dg, cs, p), (K, p))
            if p >= 3:
                record("5 climb_of_zero_below", happy(dg, cs, p), (K, p))
    # 6. residue families (j is the exact 3-adic valuation of K)
    if K > 0 and K % 9 == 0:
        j = 0
        while K % POW3[j + 1] == 0:
            j += 1
        u = K // POW3[j]
        if j >= 2 and (u % 27 == 10 or u % 27 == 13):
            m = u % 27
            r = (m * 16) % 27
            dr = [r % 3, (r // 3) % 3, (r // 9) % 3]
            record("6 digits_of_residue (digits of 4 ^ K in j+1..j+3)",
                   [dg[j + 1], dg[j + 2], dg[j + 3]] == dr, (K, j))
            record("6 carry4_residue_zero (carry into j + 1 is 0)", cs[j + 1] == 0, (K, j))
            record("6 happy_of_residue (Happy cell in column j + 3)",
                   dg[j + 3] == 2 and happy(dg, cs, j + 3), (K, j))
            record("6 climb_of_residue (column j + 3 >= 3)", j + 3 >= 3 and happy(dg, cs, j + 3), (K, j))
            x = u * e_val(j)
            record("6 cong_mul_e (digits of u * e j)", [x % 3, (x // 3) % 3, (x // 9) % 3] == dr, (K, j))
    # 7. three adjacent ones
    for i in range(2, B - 2):
        if all(dg[p] != 2 for p in range(i + 3)) and dg[i] == 1 and dg[i + 1] == 1 and dg[i + 2] == 1:
            record("7 climb_of_three_ones (digit 2 in i + 1 and i + 2 of 4 ^ (K + 1))",
                   dg1[i + 1] == 2 and dg1[i + 2] == 2 and (happy(dg1, cs1, i + 1) or happy(dg1, cs1, i + 2)),
                   (K, i))
    # 8. the carry is the transducer reading the window
    for s in (0, 3, 11):
        for k in (1, 5, 30):
            record("8 carry4_eq_strCarry", cs[s + k] == strCarry(cs[s], dg[s:s + k]), (K, s, k))
    # 12. the window lemmas (win_split, win_of_lt on the digits of 4 ^ K)
    for (k, m) in ((1, 4), (6, 2), (30, 5)):
        record("12 win_split (window k + m = window k ++ window m)",
               dg[3:3 + k + m] == dg[3:3 + k] + dg[3 + k:3 + k + m], (K, k, m))
    if K >= 1:
        top = 2 * K
        if top + 3 <= B:
            record("12 win_of_lt (digits above column 2K - 1 are zero)", all(a == 0 for a in dg[top:top + 3]), K)
    # 9. the window law per column
    for s in (0, 3):
        for k in (1, 4, 17):
            lhs = all(not happy(dg, cs, p) for p in range(s, s + k))
            record("9 no_happy_window_iff", lhs == lang(cs[s], dg[s:s + k]), (K, s, k))
    no_happy = all(not happy(dg, cs, p) for p in range(3, B))
    # 10. the obstruction theorem in finite form (window 3..2K - 1)
    if K >= 1 and 2 * K - 3 <= B:
        record("10 no_happy_iff_finite / climb_fail_iff_lang (window 3..2K - 1)",
               no_happy == lang(cs[3], dg[3:2 * K - 3]), K)
        if K >= 8:
            record("10 Climb on the range through the language (no exponent 8 <= K <= 41 fails)",
                   not no_happy, K)
    # 13. the first digit 2 is shared with 4 ^ (K + 1) exactly when the digit below it is 0
    if q is not None and q >= 1:
        record("13 shared_first_two_iff", (dg1[q] == 2) == (dg[q - 1] == 0), (K, q))
    # 14. a digit 2 of 4 ^ (K + 1) below the first digit 2 of 4 ^ K is never Happy
    q1 = first_two(dg1)
    if q is not None and q1 is not None:
        if q1 < q:
            succ_cases["below"] += 1
            if q >= 2:
                record("14 first_two_succ_not_happy", not happy(dg1, cs1, q1), (K, q1))
        elif q1 == q:
            succ_cases["same"] += 1
        else:
            succ_cases["above"] += 1
    # 10. the climb on the range
    fh = first_happy(dg, cs)
    if K >= 8:
        if fh is None:
            # the first Happy column lies above the window: look at the columns up to 160
            N2 = pow(4, K, 3 ** 161)
            dg2 = digits_window(N2, 161)
            cs2 = carries(dg2)
            fh = first_happy(dg2, cs2)
            record("10 Climb on the range (first Happy column <= 160 for the exponents whose first Happy column is >= 80)",
                   fh is not None, K)
        record("10 Climb on the range (existence of a Happy column >= 3)", fh is not None, K)
        if fh is not None and fh > max_first_happy[0]:
            max_first_happy = (fh, K)

print(f"exponents checked: 0 <= K < 3 ^ 13 = {LIM}, window 0..{B - 1}")
print(f"largest first digit-2 column: {max_q[0]} (K = {max_q[1]});  largest first Happy column: {max_first_happy[0]} (K = {max_first_happy[1]})")
print("first digit 2 of 4 ^ (K + 1) relative to the first digit 2 of 4 ^ K:", dict(succ_cases))

# ------------------------------------------------------------------ 11. laws of the language on random strings
random.seed(11412)
for _ in range(20000):
    n = random.randrange(0, 25)
    l = [random.randrange(3) for _ in range(n)]
    c = random.randrange(4)
    record("11 langB_iff", langB(c, l) == lang(c, l))
    l2 = [random.randrange(3) for _ in range(random.randrange(0, 10))]
    if lang(c, l + l2):
        record("11 lang_prefix", lang(c, l))
    else:
        match["11 lang_prefix"] += 1
    z = [0] * random.randrange(0, 10)
    record("11 lang_zeros", lang(c, z))
    record("11 lang_append_zeros", lang(c, l + z) == lang(c, l))
    # lang_of_obs: every string of the block form lies in the language from the carry 3
    if in_block_form(l):
        record("11 lang_of_obs (block form is in the language from the carry 3)", lang(3, l))
    else:
        match["11 lang_of_obs (block form is in the language from the carry 3)"] += 1
    # lang_of_digits
    if all(a in (0, 1) for a in l):
        record("11 lang_of_digits (digits 0 and 1 never create a Happy cell)", all(lang(cc, l) for cc in range(4)))

# ------------------------------------------------------------------ 12. the receipt of the automaton
for K in range(8, 200):
    N = pow(4, K, 3 ** 64)
    dg = digits_window(N, 64)
    cs = carries(dg)
    rejected = not langB(cs[3], dg[3:63])
    record("12 obstruction_rejects_60", rejected, K)
    # climb_of_obstruction: the rejection of the 60 columns decides the climb through the language
    Nf = pow(4, K, 3 ** (2 * K))
    dgf = digits_window(Nf, 2 * K)
    csf = carries(dgf)
    record("12 climb_of_obstruction (the window 3..2K - 1 is rejected)", not lang(csf[3], dgf[3:2 * K - 3]), K)

# ------------------------------------------------------------------ 15. the receipt tables
HAPPY_TABLE = {
    8: [4, 6, 7], 9: [7], 10: [10, 11], 11: [10], 12: [10], 13: [14], 14: [2, 3, 8, 9, 14, 17], 15: [2, 8, 15, 18],
    16: [8, 11, 13, 18], 17: [11, 19], 18: [3, 19, 22], 19: [3, 5, 14, 22, 23], 20: [4, 5, 6, 9, 12, 22],
    21: [5, 6, 22, 25], 22: [6, 11, 14, 25], 23: [2, 6, 12, 18, 25], 24: [2, 6, 18, 20, 25], 25: [3, 7, 19, 20, 25],
    26: [12, 20, 23], 27: [11, 13, 16, 20, 23, 31], 28: [11, 20, 24, 28, 29, 32], 29: [10, 18, 24, 26, 28, 35],
    30: [6, 13, 25, 26, 27, 28, 35], 31: [13, 20, 25, 27, 28, 31, 35], 32: [2, 16, 25, 28, 31, 34, 36],
    33: [2, 7, 10, 16, 17, 41], 34: [8, 11, 16, 21, 27, 33, 41], 35: [11, 20, 22, 28, 34, 37], 36: [12, 15, 19],
    37: [7, 12, 39, 46], 38: [5, 43, 47], 39: [20, 28, 29, 34, 35, 36, 37, 38, 42],
    40: [10, 16, 20, 26, 29, 34, 36, 37, 38, 49], 41: [2, 3, 4, 19, 24, 26, 29, 34, 37, 38, 49, 51],
    42: [2, 4, 19, 22, 25, 26, 27, 38, 43, 49, 50, 51, 52], 43: [19, 22, 26, 27, 41, 46, 47, 50, 51, 52],
    44: [16, 17, 27, 41, 46, 50, 52], 45: [3, 5, 12, 16, 21, 27, 29, 33, 34, 35, 36, 37, 41, 46],
    46: [3, 10, 15, 20, 22, 27, 29, 34, 35, 36, 37, 46, 48], 47: [15, 19, 27, 34, 36, 37, 47, 48],
    48: [5, 7, 8, 9, 15, 18, 24, 27, 31, 37, 40, 48], 49: [8, 9, 18, 23, 27, 28, 40, 41, 48, 53],
    50: [2, 9, 12, 18, 21, 23, 27, 41, 47, 49, 58, 60], 51: [2, 4, 6, 7, 12, 14, 18, 20, 22, 23, 39, 47],
    52: [3, 4, 7, 13, 14, 18, 19, 20, 23, 39, 47, 52, 62, 64], 53: [4, 13, 19, 20, 32, 33, 40, 48, 53, 60],
    54: [4, 9, 19, 25, 30, 33, 38], 55: [4, 6, 19, 30, 33, 35, 44, 67], 56: [4, 6, 30, 31, 34, 35, 44, 46, 67, 70],
    57: [4, 30, 34, 44, 46, 51, 61, 62, 67, 71], 58: [4, 8, 10, 11, 12, 13, 27, 44, 51, 58, 59, 62, 67, 71],
    59: [2, 7, 11, 12, 13, 19, 24, 27, 38, 44, 48, 51, 55, 58, 62, 72],
    60: [2, 12, 13, 19, 27, 28, 38, 42, 44, 46, 51, 54, 58, 65, 72, 75]}
for K in range(8, 61):
    dg = full_digits(4 ** K)
    cs = carries(dg)
    hp = sorted(p for p in range(80) if p < len(dg) and happy(dg, cs, p))
    record("15 happy_columns_60 (table of the Happy columns)", hp == HAPPY_TABLE[K], K)
FIRST = {}
for K in range(8, 200):
    N = pow(4, K, 3 ** 64)
    dg = digits_window(N, 64)
    cs = carries(dg)
    fh = first_happy(dg, cs)
    FIRST[K] = fh
    record("15 first_happy_200 (first Happy column >= 3)", fh is not None and happy(dg, cs, fh)
           and not any(happy(dg, cs, p) for p in range(3, fh)), K)
print("first Happy column table (K: column) for 8 <= K < 200:")
print("  " + ", ".join(f"{K}:{FIRST[K]}" for K in range(8, 200)))

# ------------------------------------------------------------------ 16. refuted forms
def pair_T1(N, colmin):
    dg = full_digits(N)
    cs = carries(dg)
    twos = [p for p, a in enumerate(dg) if a == 2 and p >= colmin and not happy(dg, cs, p)]
    for i in range(len(twos)):
        for j in range(i + 1, len(twos)):
            if twos[j] - twos[i] >= 2 and any(dg[p] == 0 for p in range(twos[i] + 1, twos[j])):
                return (twos[i], twos[j])
    return None


for K in range(1, 200):
    pr = pair_T1(4 ** K, 3)
    refute("T1 two digit 2 at distance >= 2 with a zero between: one is Happy (columns >= 3, K >= 8)",
           pr is None or K < 8, K)
    pr0 = pair_T1(4 ** K, 0)
    refute("T1 (any columns, K >= 1)", pr0 is None, K)
    dg = full_digits(4 ** K)
    cs = carries(dg)
    twos = [p for p, a in enumerate(dg) if a == 2]
    if not twos:
        continue                    # 4 ^ K has no digit 2 (K = 1, 2, 4)
    refute("T2/T3 the last digit 2 (largest column) is Happy (K >= 8)", K < 8 or happy(dg, cs, twos[-1]), K)
    if dg[-1] == 2:
        refute("T4 the leading digit 2 is Happy (K >= 8)", K < 8 or happy(dg, cs, len(dg) - 1), K)

# ------------------------------------------------------------------ summary
print()
names = sorted(set(match) | set(mismatch))
total_m = total_x = 0
for name in names:
    total_m += match[name]
    total_x += mismatch[name]
    line = f"{name}: MATCH {match[name]} MISMATCH {mismatch[name]}"
    if name in first_mismatch:
        line += f"  (first mismatch at {first_mismatch[name]})"
    print(line)
print(f"TOTAL MATCH {total_m} MISMATCH {total_x}")
print()
print("refuted forms (counterexamples on 1 <= K < 200, smallest first):")
for name in sorted(refuted):
    print(f"  {name}: {refuted[name]} counterexamples, smallest K = {smallest_refuted[name]}")
sys.exit(1 if total_x else 0)

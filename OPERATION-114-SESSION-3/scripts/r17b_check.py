#!/usr/bin/env python3
"""
r17b_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA17b_rowlattice.lean
(seat r17b: the exact row lattice of the hard family and its comparison with the monolith's
survivor lists, GSTTailFFourthDimension.lean §6–§7).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The Lean definitions
are mirrored exactly:

  d p x            = x / 3 ^ p % 3                                              (spine.lean)
  quietN n r       = no digit 2 in the columns 0..n-1 of 4 ^ r                   (quiet_tree.lean)
  hard c           = c % 9 = 1 or c % 9 = 4                                      (R17B)
  lift n r t       = r + t * 3 ^ n                                               (quiet_tree.lean)
  rowSurv n        = { c < 3 ^ n : hard c and quietN (n + 1) c }                 (R17B, n = 5..8)
  RowExact n       = every c >= 5 with hard c and c % 3 ^ n in rowSurv n owns a digit 2 at a
                     column >= n + 1                                             (R17B, n = 5, 6, 7)
  monoSurv243 / 729 / 2187, monoFire243 / 729                                     = the monolith's lists, verbatim

Every digit is read from a residue: digit (E, p) = 4 ^ E mod 3 ^ (p + 1) / 3 ^ p % 3
(the lane's `R7B.digitMod`); no power 4 ^ E is formed.

Checks (each line prints MATCH/MISMATCH counts):
  1. the dead class 118: digit 5 of 4 ^ c is 2 for every c = 118 mod 243 below 3 ^ 10
     (in particular 118, 361, 604, 1819, 2062), and the exact counts |E n| = 2 ^ (n - 1) for
     n = 2..9, with the two-children law as the construction of E (n + 1) from E n;
  2. the exact lists rowSurv 5..9 (ascending), built two ways (the filter of the range and the
     lift step of the lane), and the membership law `mem_rowSurv` on all c < 3 ^ 9;
  3. the corrected level-5 fire law: 38 fired hard classes modulo 243, the 14 fired classes of
     the three levels (27, 81, 243) and the 8 classes that die exactly at digit 5;
  4. the comparison with the monolith: its 17 = 16 + 1, 34 = 32 + 2 and 68 = 64 + 4 survivor
     classes, its two fire lists (13 and 17 classes), the deadness of every extra class, and the
     failure of the "exactly one of three lifts fires, the other two survive" reading at 118;
  5. the two-children law at the row level for 2 <= n <= 9 on all exact survivors c < 3 ^ n;
  6. the receipts of RowExact 5, 6, 7 on all hard c < 3 ^ 10 that survive to level 5, 6, 7 (each
     owns a digit 2 beyond its level; the deepest kill column is reported), the chain
     RowExact 5 -> RowExact 6 -> RowExact 7 and the equivalence of the row-word fire with a digit 2
     of the power at column 1 + j (the bridge `mono243_of_exact5`, `mono729_of_exact6`,
     `mono2187_of_exact7`) on every real instance above 500;
  7. the refuted form of the row primitive with the bound 1 <= c (the counterexamples 1 and 4);
  8. the literal lists of the Lean file (parsed from the source) against the computed exact lists.

Usage: python3 -I r17b_check.py [--fast]      (--fast: receipts below 3 ^ 8 instead of 3 ^ 10)
"""
import os
import re
import sys

FAST = '--fast' in sys.argv
RECEIPT_EXP = 8 if FAST else 10           # range of the RowExact receipts (c < 3 ^ RECEIPT_EXP)
N_MAX = 9                                 # exact lists rowSurv 5..9

MATCH = {}
MISMATCH = {}
FAILS = []


def check(name, ok, info=None):
    MATCH[name] = MATCH.get(name, 0) + 1
    if not ok:
        MISMATCH[name] = MISMATCH.get(name, 0) + 1
        FAILS.append((name, info))


def digit(E, p):
    """Digit p of 4 ^ E, read from the residue modulo 3 ^ (p + 1)."""
    m = 3 ** (p + 1)
    return pow(4, E, m) // 3 ** p % 3


def quietN(n, r):
    return all(digit(r, q) != 2 for q in range(n))


def hard(c):
    return c % 9 in (1, 4)


def lift(n, r, t):
    return r + t * 3 ** n


def exact(n):
    """The exact survivor list of level n: c < 3 ^ n, hard, digits 0..n of 4 ^ c quiet."""
    return [c for c in range(3 ** n) if hard(c) and quietN(n + 1, c)]


def kill_column(c, start=0):
    """The least column >= start with digit 2 of 4 ^ c (None when there is none below 60)."""
    for p in range(start, 60):
        if digit(c, p) == 2:
            return p
    return None


# ------------------------------------------------------------------ 1. the dead class and the counts
print('r17b_check.py — exact-arithmetic cross-check of rA17b_rowlattice.lean')

DEAD = [118, 361, 604, 1819, 2062]
for c in DEAD:
    check('dead118_receipts', c % 243 == 118 and digit(c, 5) == 2, c)
    check('dead118_lifts_digits', [digit(c, p) for p in range(6)] == [1, 1, 0, 1, 1, 2], c)
cnt = 0
for c in range(3 ** RECEIPT_EXP):
    if c % 243 == 118:
        cnt += 1
        check('dead118', digit(c, 5) == 2, c)
        check('dead118_quiet_below', quietN(5, c), c)

E = {n: exact(n) for n in range(2, N_MAX + 1)}
for n in range(2, N_MAX + 1):
    check('length_rowSurv', len(E[n]) == 2 ** (n - 1), n)
print('|E n| for n = 2..%d: %s' % (N_MAX, [len(E[n]) for n in range(2, N_MAX + 1)]))
print('rowSurv 5 =', E[5])
print('dead classes checked: %d lifts of 118 below 3 ^ %d' % (cnt, RECEIPT_EXP))

# the hard survivors are the survivors of the quiet tree that are 1 or 4 modulo 9 (the others,
# the tower exponents, are multiples of 3)
for n in range(2, N_MAX):
    surv = [c for c in range(3 ** n) if quietN(n + 1, c)]
    check('exact_of_surv', len(surv) == 2 ** n and
          [c for c in surv if hard(c)] == E[n] and
          all(c % 3 == 0 for c in surv if not hard(c)), n)
    check('exact_count_half', len([c for c in surv if hard(c)]) * 2 == len(surv), n)

# the two-children law as the construction of E (n + 1) from E n
for n in range(2, N_MAX):
    lifted = sorted(lift(n, r, t) for r in E[n] for t in range(3)
                    if quietN(n + 2, lift(n, r, t)))
    check('rowSurv_lift_step', lifted == E[n + 1], n)
    check('rowSurv_step_hard', all(hard(lift(n, r, t)) for r in E[n] for t in range(3)), n)

# ------------------------------------------------------------------ 2. the exact lists and the membership law
for n in range(5, N_MAX + 1):
    check('rowSurv_sorted', E[n] == sorted(E[n]) and len(set(E[n])) == len(E[n]), n)
    # the lift step of the lane: the lifts r + t * 3 ^ n whose column n + 1 digit avoids 2
    step = sorted(x for r in E[n - 1]
                  for x in (lift(n - 1, r, t) for t in range(3)
                            if (digit(r, n) + t) % 3 != 2))
    check('rowSurv_lift_step_modular', step == E[n], n)

memb = 0
for n in range(5, N_MAX):
    for c in range(3 ** n):
        memb += 1
        check('mem_rowSurv', (c in E[n]) == (hard(c) and quietN(n + 1, c)), (n, c))
print('membership law tested on %d classes (n = 5..%d)' % (memb, N_MAX - 1))

# ------------------------------------------------------------------ 3. the corrected level-5 fire law
fired243 = [c for c in range(243) if hard(c) and c not in E[5]]
check('fire243_count', len(fired243) == 38, len(fired243))
for c in range(3 ** 8):
    if hard(c):
        p = kill_column(c)
        check('fire243', (c % 243 not in E[5]) <= (p is not None and p <= 5), c)
        check('fire243_biconditional', (c % 243 in E[5]) == (p is None or p > 5), c)
FIRE5 = [19, 22, 55, 58, 64, 67, 85, 91, 112, 118, 163, 175, 190, 202]
check('fire5_list_length', len(FIRE5) == 14)
# the classes that die at digit 3 (level 27), digit 4 (level 81) and digit 5 (level 243)
lvl27 = [k for k in range(27) if hard(k) and quietN(3, k) and not quietN(4, k)]
lvl81 = [k for k in range(81) if hard(k) and quietN(4, k) and not quietN(5, k)]
lvl243 = sorted(c for c in range(243) if hard(c) and quietN(5, c) and not quietN(6, c))
check('fire5_levels', lvl27 == [19, 22] and lvl81 == [55, 58, 64, 67] and
      lvl243 == [85, 91, 112, 118, 163, 175, 190, 202], (lvl27, lvl81, lvl243))
check('fire5_list_correct', sorted(FIRE5) == sorted(lvl27 + lvl81 + lvl243))
check('die_at_digit5_count', len(lvl243) == 8, lvl243)
for c in range(3 ** 8):
    if hard(c):
        check('fire5_class', (c % 27 in lvl27 or c % 81 in lvl81 or c % 243 in lvl243) ==
               (hard(c) and c % 243 not in E[5]), c)
        check('fire3_class', (c % 27 in lvl27) == (quietN(3, c) and not quietN(4, c)), c)
        check('fire4_class', (c % 81 in lvl81) == (quietN(4, c) and not quietN(5, c)), c)
        check('fire5_class_digit', (c % 243 in lvl243) == (quietN(5, c) and not quietN(6, c)), c)
print('classes dying exactly at digit 5 (mod 243):', lvl243)
print('the 14 fired classes of the three levels:', FIRE5)

# ------------------------------------------------------------------ 4. the comparison with the monolith
MONO_SURV_243 = [1, 4, 10, 13, 28, 31, 37, 40, 82, 94, 109, 118, 121, 166, 172, 193, 199]
MONO_SURV_729 = [1, 4, 10, 13, 28, 40, 82, 94, 109, 121, 166, 193, 199, 244, 247, 274, 280, 283, 325,
                 361, 364, 415, 436, 442, 496, 499, 514, 517, 523, 580, 595, 604, 652, 658]
MONO_SURV_2187 = [1, 4, 13, 40, 82, 94, 109, 121, 166, 193, 244, 247, 280, 283, 325, 361, 364, 436, 496,
                  514, 523, 580, 595, 604, 730, 733, 739, 757, 823, 838, 850, 922, 928, 973, 976, 1003,
                  1009, 1093, 1144, 1165, 1171, 1225, 1228, 1243, 1246, 1252, 1381, 1387, 1468, 1471,
                  1486, 1498, 1540, 1624, 1657, 1732, 1741, 1783, 1819, 1873, 1900, 1957, 1975, 2038,
                  2053, 2062, 2110, 2116]
MONO_FIRE_243 = [19, 22, 55, 58, 64, 67, 85, 91, 112, 163, 175, 190, 202]
MONO_FIRE_729 = [31, 37, 118, 172, 253, 256, 271, 337, 352, 409, 487, 490, 526, 568, 607, 679, 685]

check('monoSurv243_length', len(MONO_SURV_243) == 17)
check('monoSurv729_length', len(MONO_SURV_729) == 34)
check('monoSurv2187_length', len(MONO_SURV_2187) == 68)
check('monoSurv243_comparison', sorted(MONO_SURV_243) == sorted(E[5] + [118]))
check('monoSurv729_comparison', sorted(MONO_SURV_729) == sorted(E[6] + [361, 604]))
check('monoSurv2187_comparison', sorted(MONO_SURV_2187) == sorted(E[7] + [361, 604, 1819, 2062]))


def monoSurv243(c):
    return c % 243 in MONO_SURV_243


def monoSurv729(c):
    return c % 729 in MONO_SURV_729


def monoSurv2187(c):
    return c % 2187 in MONO_SURV_2187


def monoFire243(c):
    return (c % 27 in MONO_FIRE_243[:2] or c % 81 in MONO_FIRE_243[2:6]
            or c % 243 in MONO_FIRE_243[6:])


def monoFire729(c):
    return c % 729 in MONO_FIRE_729


for c in range(3 ** 8):
    check('monoSurv243_iff', monoSurv243(c) == (c % 243 in E[5] or c % 243 == 118), c)
    check('monoSurv729_iff', monoSurv729(c) == (c % 729 in E[6] or c % 729 in (361, 604)), c)
    check('monoSurv2187_iff', monoSurv2187(c) ==
          (c % 2187 in E[7] or c % 2187 in (361, 604, 1819, 2062)), c)
    check('monoSurv243_hard', monoSurv243(c) == (hard(c) and monoSurv243(c)), c)
    check('monoFire243_fire', monoFire243(c) <= (kill_column(c) is not None and kill_column(c) <= 5), c)
    check('monoFire243_subset', monoFire243(c) <= (hard(c) and c % 243 not in E[5]), c)
    check('monoFire243_corrected', (monoFire243(c) or c % 243 == 118) ==
           (hard(c) and c % 243 not in E[5]), c)
    check('monoFire729_fire', monoFire729(c) <= (digit(c, 6) == 2), c)
    check('monoFire729_subset', monoFire729(c) <= (hard(c) and c % 729 not in E[6]), c)
    if hard(c) and quietN(6, c):
        # a class quiet through digit 5: it fires at level 729 or survives (monolith and exact)
        check('monoFire729_partition', monoFire729(c) != monoSurv729(c), c)
        check('monoFire729_exact_fire', monoFire729(c) == (not quietN(7, c) or c % 243 == 118), c)
    check('monoSurv729_dead_extra', (c % 729 in (361, 604)) <= (monoSurv729(c) and not quietN(7, c)), c)
    check('monoSurv2187_dead_extra', (c % 2187 in (361, 604, 1819, 2062)) <=
          (monoSurv2187(c) and not quietN(7, c)), c)

# the three lifts of every mod-243 survivor class of the monolith at level 729
for k in MONO_SURV_243:
    lifts = [k, k + 243, k + 486]
    fires = [x for x in lifts if monoFire729(x)]
    check('monolith_lifts_fire_exactly_one', len(fires) == 1, k)
    check('monolith_lifts_two_survive', sum(1 for x in lifts if monoSurv729(x)) == 2, k)
    if k == 118:
        check('dead_118_all_lifts_die', all(digit(x, 5) == 2 for x in lifts), k)
    else:
        check('live_class_lifts', [digit(x, 5) == 2 for x in lifts] == [False, False, False], k)
print('monolith survivor lists: 17 = 16 + {118}, 34 = 32 + {361, 604}, '
      '68 = 64 + {361, 604, 1819, 2062}; every extra class has digit 5 equal to 2')

# ------------------------------------------------------------------ 5. the two-children law
two = 0
for n in range(2, N_MAX):
    for c in E[n]:
        two += 1
        fails = [t for t in range(3) if not quietN(n + 2, lift(n, c, t))]
        check('row_two_children', len(fails) == 1, (n, c))
        check('row_two_children_unique', fails == [(2 - digit(c, n + 1)) % 3], (n, c))
        check('row_two_children_hard', all(hard(lift(n, c, t)) for t in range(3)), (n, c))
print('two-children law tested on %d exact survivors (n = 2..%d)' % (two, N_MAX - 1))

# ------------------------------------------------------------------ 6. the RowExact receipts
deepest = {}
instances = 0
for n in (5, 6, 7):
    deepest[n] = (None, 0)
    for c in range(3 ** RECEIPT_EXP):
        if c >= 5 and hard(c) and c % 3 ** n in E[n]:
            p = kill_column(c)
            check('RowExact', p is not None and p >= n + 1, (n, c))
            if p is not None and p > deepest[n][1]:
                deepest[n] = (c, p)
    check('RowExact_paid', all(kill_column(k) is None for k in (1, 4)), n)
    # the survivors of level n lift to level n + 1: the chain RowExact n -> RowExact n + 1
    for c in range(3 ** RECEIPT_EXP):
        if c >= 5 and hard(c) and c % 3 ** (n + 1) in E[n + 1]:
            check('RowExact_chain', c % 3 ** n in E[n] and kill_column(c) >= n + 2, (n, c))
print('RowExact receipts on all hard c < 3 ^ %d with c >= 5 surviving to the level '
      '(deepest kill column, exponent):' % RECEIPT_EXP)
for n in (5, 6, 7):
    print('  level %d: deepest kill column %s at c = %s' % (n, deepest[n][1], deepest[n][0]))

# the row-word fire of the monolith is a digit 2 of the power at column 1 + j
for c in range(3 ** 8):
    if c > 500 and c % 3 != 0:
        row = any(digit(c, 1 + j) == 2 for j in range(40))
        instances += 1
        check('row_word_fire_iff_digit', row == (kill_column(c) is not None), c)
        if monoSurv243(c):
            p = kill_column(c)
            check('mono243_of_exact5', p is not None and (p >= 6 or c % 243 == 118), c)
        if monoSurv729(c):
            p = kill_column(c)
            check('mono729_of_exact6', p is not None and (p >= 7 or c % 243 == 118), c)
        if monoSurv2187(c):
            p = kill_column(c)
            check('mono2187_of_exact7', p is not None and (p >= 8 or c % 243 == 118), c)
print('row primitive instances above 500 below 3 ^ 8: %d' % instances)

# ------------------------------------------------------------------ 7. the refuted form (bound 1 <= c)
check('refuted_row_exact_one', all(kill_column(k) is None for k in (1, 4)) and hard(1) and hard(4)
      and 1 in E[7] and 4 in E[7])
check('refuted_row_exact_smallest', kill_column(1) is None and kill_column(2) is not None
      and kill_column(3) is not None)
print('refuted form (bound 1 <= c): counterexamples c = 1 and c = 4 (4 ^ 1 = 4 and 4 ^ 4 = 256 are quiet)')

# ------------------------------------------------------------------ 8. the literal lists of the Lean file
# Every literal list of rA17b_rowlattice.lean is parsed from the source and compared with the
# exact list computed above (this guards the kernel receipts against a typo in a literal).
LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'rA17b_rowlattice.lean')


def lean_list(name, next_name):
    """The list literal that follows `name` in the Lean source (up to `next_name`)."""
    text = open(LEAN, encoding='utf8').read()
    start = text.index(name)
    end = text.index(next_name, start)
    body = text[start:end]
    bracket = body.index('[')
    depth, stop = 0, None
    for i in range(bracket, len(body)):
        if body[i] == '[':
            depth += 1
        elif body[i] == ']':
            depth -= 1
            if depth == 0:
                stop = i
                break
    return [int(x) for x in re.findall(r'\d+', body[bracket + 1:stop])]


check('lean_rowSurv_five', lean_list('theorem rowSurv_five', '/-- The recursion') == E[5])
check('lean_rowSurv_six_sorted', lean_list('theorem rowSurv_six_sorted', '/-- KERNEL RECEIPT. The exact survivor list of level 7') == E[6])
check('lean_rowSurv_seven_sorted', lean_list('theorem rowSurv_seven_sorted', '/-- KERNEL RECEIPT. The exact survivor list of level 8') == E[7])
check('lean_rowSurv_eight_sorted', lean_list('theorem rowSurv_eight_sorted', '/-! ### Part 3') == E[8])
check('lean_firedList243', lean_list('def firedList243', '/-- KERNEL RECEIPT. The hard classes below 243') == fired243)
check('lean_monoList243', lean_list('def monoList243', '/-- The monolith\'s thirty-four') == MONO_SURV_243)
check('lean_monoList729', lean_list('def monoList729', '/-- The monolith\'s sixty-eight') == MONO_SURV_729)
check('lean_monoList2187', lean_list('def monoList2187', '/-- The monolith\'s seventeen mod-729 fired') == MONO_SURV_2187)
check('lean_monoFireList729', lean_list('def monoFireList729', '/-- The monolith\'s mod-243 survivor predicate') == MONO_FIRE_729)
check('lean_die3', lean_list('theorem die3_receipt', '/-- KERNEL RECEIPT. The hard classes modulo 81') == lvl27)
check('lean_die4', lean_list('theorem die4_receipt', '/-- KERNEL RECEIPT. The hard classes modulo 243 that die') == lvl81)
check('lean_die5', lean_list('theorem die5_receipt', '/-- THE FOURTEEN FIRED CLASSES') == lvl243)
check('mono_118_facts', (not monoFire243(118)) and monoFire729(118) and not monoFire729(361)
      and not monoFire729(604) and monoSurv729(361) and monoSurv729(604) and not monoSurv729(118)
      and digit(361, 5) == 2 and digit(604, 5) == 2)

# ------------------------------------------------------------------ the report

tm = sum(MATCH.values())
tb = sum(MISMATCH.values())
for name in sorted(MATCH):
    print('  %-44s MATCH %8d   MISMATCH %d' % (name, MATCH[name], MISMATCH.get(name, 0)))
print('TOTAL MATCH %d   MISMATCH %d' % (tm, tb))
for f in FAILS[:20]:
    print('FAIL', f)
sys.exit(1 if tb else 0)

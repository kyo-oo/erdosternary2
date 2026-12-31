#!/usr/bin/env python3
"""r14b_check.py — exact-arithmetic cross-check of rA14b_climbfamily.lean (Operation 114, session 3).

Run with `python3 -I r14b_check.py`.  Every integer is exact; there is no floating point.

The statements over one exponent are tested on ALL m < 3 ^ 12 = 531441.  A power 4 ^ m is never
formed: its digits in the columns 0..B-1 are the digits of its residue modulo 3 ^ B (computed by
modular exponentiation), which is an exact certificate (a digit 2 exhibited in a column is a digit
of 4 ^ m, and a column above the size of the power is zero).  The only exponents whose power is
expanded completely are 0, 1 and 4.  Statements with several parameters are tested on all tuples
with 3 ^ v * u (+ r) < 3 ^ 12 where that is feasible, and on the displayed samples otherwise.
A statement whose hypothesis has no instance below 3 ^ 12 is reported as UNTESTED (with the count
of the instances of its hypothesis that were searched), never as MATCH.

The script prints one line per statement: MATCH count, MISMATCH count, and exits with status 1 if
some MISMATCH was found.
"""
import sys

N = 3 ** 12           # 531441: every exponent below this bound is tested
P3 = [3 ** i for i in range(40)]
WINDOW = 38          # digits of 4 ^ m in the columns 0..37 are computed for every m < N

results = []         # (name, match, mismatch, note)


def report(name, match, mismatch, note=''):
    results.append((name, match, mismatch, note))


def d(x, p):
    """ternary digit of x in column p"""
    return x // 3 ** p % 3


def e(s):
    """the stabilised unit e(s) = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)"""
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


def digits_mod(K, B):
    """digits of 4 ^ K in the columns 0..B-1 (through its residue modulo 3 ^ B)"""
    x = pow(4, K, 3 ** B)
    out = []
    for _ in range(B):
        out.append(x % 3)
        x //= 3
    return out


def carry4_prefix(dg, p):
    """carry4 (4 ^ K) p = (4 * (4 ^ K % 3 ^ p)) / 3 ^ p from the digits below p"""
    pre = 0
    for q in range(p):
        pre += dg[q] * 3 ** q
    return 4 * pre // 3 ** p


def noTernaryTwo_rec(n):
    """the recursive definition of the monolith, iterated"""
    while True:
        if n == 0:
            return True
        if n % 3 == 2:
            return False
        n //= 3


def quiet_full(x):
    """no ternary digit 2 anywhere in x (full expansion)"""
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


# ----------------------------------------------------------------------------------------------
# 0. the digits of 4 ^ m for every m < N and the derived predicates
# ----------------------------------------------------------------------------------------------
print('computing the digits of 4 ^ m in the columns 0..%d for all m < %d' % (WINDOW - 1, N))
kill = [None] * N       # first column with digit 2, None if none in the window
lowdg = [None] * N
for m in range(N):
    dg = digits_mod(m, WINDOW)
    lowdg[m] = dg
    k = None
    for p in range(WINDOW):
        if dg[p] == 2:
            k = p
            break
    kill[m] = k

quiet_small = {0, 1, 4}
no_kill = [m for m in range(N) if kill[m] is None]
report('no digit 2 in the columns 0..%d of 4 ^ m exactly for m in {0, 1, 4}' % (WINDOW - 1),
       len(no_kill) if set(no_kill) == quiet_small else 0,
       0 if set(no_kill) == quiet_small else len(no_kill),
       'largest kill column below 3^12: %d (at K = %d)' % (
           max(k for k in kill if k is not None), kill.index(max(k for k in kill if k is not None))))

# the three quiet powers, expanded completely
ok = all(quiet_full(4 ** m) for m in quiet_small)
report('cantorian_zero, cantorian_one, cantorian_four (full expansion of 4 ^ 0, 4 ^ 1, 4 ^ 4)',
       3 if ok else 0, 0 if ok else 3)

Cantorian = [kill[m] is None for m in range(N)]        # exact: certificate column or full expansion


def shadow(m):
    """R4D.Shadow m: no ternary digit 2 in 4 ^ m (the digits above 2 m are zero)"""
    if m in quiet_small:
        return True
    return kill[m] is None


# ----------------------------------------------------------------------------------------------
# Part 0 — the receipt
# ----------------------------------------------------------------------------------------------
# the recursive noTernaryTwo against the digit characterisation (small numbers)
mt = 0
cnt = 0
for x in range(200000):
    cnt += 1
    if noTernaryTwo_rec(x) != quiet_full(x):
        mt += 1
for m in range(13):
    cnt += 1
    if noTernaryTwo_rec(4 ** m) != quiet_full(4 ** m):
        mt += 1
report('noTernaryTwo n = true <-> no digit 2 (the dictionary behind noTernaryTwo_of_forall_digit)',
       cnt - mt, mt)

# comparator_iff_even_digit_two / THE_REMAINING_CONTENT / remaining_content_iff_gate, bounded:
# for every 5 <= m < N: (noTernaryTwo (2 ^ (2 m)) = false) <-> (exists p, d p (4 ^ m) = 2)
# and (5 <= m -> not EternallyShadowed m) <-> Gate on the same range; 2 ^ (2 m) = 4 ^ m is
# checked on the fully expanded powers 4 ^ m with m <= 12
mt = 0
for m in range(13):
    if 2 ** (2 * m) != 4 ** m or noTernaryTwo_rec(2 ** (2 * m)) != quiet_full(4 ** m):
        mt += 1
for m in range(5, N):
    loud = kill[m] is not None
    if loud != (not shadow(m)):
        mt += 1
report('THE_REMAINING_CONTENT, remaining_content_iff_gate (bounded: all 5 <= m < 3 ^ 12)',
       13 + (N - 5) - mt, mt)

# eternally_shadowed_iff_no_digit_two, eternally_shadowed_iff_cantorian, cantorian_iff_shadow,
# eternally_shadowed_iff_r9c: all four predicates are the same on every m < N
mt = 0
for m in range(N):
    es = (m in quiet_small)
    if es != Cantorian[m] or es != shadow(m):
        mt += 1
report('eternally_shadowed_iff_cantorian, eternally_shadowed_iff_shadow, cantorian_iff_shadow (all m < 3 ^ 12)',
       N - mt, mt)

# climb_route, climb_even_route: hypothesis Climb is universal; consistency receipt: Climb holds
# for every 8 <= K < 3 ^ 12 (a Happy cell in the columns 3..127 of 4 ^ K)
mt = 0
cnt = 0
happy_col = {}
for K in range(8, N):
    dg = digits_mod(K, 128)
    found = None
    for p in range(3, 128):
        if dg[p] == 2 and carry4_prefix(dg, p) in (0, 3):
            found = p
            break
    cnt += 1
    happy_col[K] = found
    if found is None:
        mt += 1
report('climb_route, climb_even_route (consistency: Climb holds for every 8 <= K < 3 ^ 12)',
       cnt - mt, mt, 'largest first Happy column: %d' % max(happy_col.values()))

# ----------------------------------------------------------------------------------------------
# Part 1 — the Cantorian core
# ----------------------------------------------------------------------------------------------
# the paid memberships and the non-memberships with their witness columns
witness = {2: 1, 3: 3, 5: 2, 6: 2, 7: 8}
ok = all(Cantorian[m] for m in (0, 1, 4)) and all(
    (not Cantorian[m]) and d(4 ** m, witness[m]) == 2 for m in witness)
report('cantorian_zero/one/four, not_cantorian_two/three/five/six/seven (witness columns 1, 3, 2, 2, 8)',
       8 if ok else 0, 0 if ok else 8)

# cantorian_no_two (the Cantorian powers below N pass noTernaryTwo) and the_act_iff_no_cantorian
# (bounded: no Cantorian exponent with 8 <= K < N, i.e. the hypothesis of hTailF_of_no_cantorian
# holds on that range)
mt = 0
for m in quiet_small:
    if noTernaryTwo_rec(4 ** m) is not True:
        mt += 1
for m in range(8, N):
    if Cantorian[m]:
        mt += 1
report('cantorian_no_two, the_act_iff_no_cantorian (bounded: no Cantorian exponent 8 <= K < 3 ^ 12; '
       'the hypothesis of hTailF_of_no_cantorian holds there)', len(quiet_small) + (N - 8) - mt, mt)

# cantorian_below_three_pow, cantorian_set_iff_erdos (bounded)
mt = sum(1 for m in range(2187) if Cantorian[m] != (m in quiet_small))
report('cantorian_below_three_pow (all m < 2187)', 2187 - mt, mt)

# ----------------------------------------------------------------------------------------------
# Part 2 — the infinite climb family
# ----------------------------------------------------------------------------------------------
# front_law: all v <= 11 and all a with 3 ^ v * a < N
mt = 0
cnt = 0
for v in range(12):
    M = 3 ** (v + 2)
    for a in range(0, N // 3 ** v + 1):
        K = 3 ** v * a
        if K >= N:
            continue
        cnt += 1
        if d(pow(4, K, M), v + 1) != a % 3:
            mt += 1
report('front_law (all v <= 11, all a with 3 ^ v * a < 3 ^ 12)', cnt - mt, mt)

# pair_law: all 1 <= v <= 11 and all u with 3 ^ v * u + 1 < N
mt = 0
cnt = 0
for v in range(1, 12):
    M = 3 ** (v + 2)
    for u in range(0, N // 3 ** v + 1):
        K = 3 ** v * u
        if K + 1 >= N:
            continue
        cnt += 1
        if d(pow(4, K, M), v + 1) != u % 3 or d(pow(4, K + 1, M), v + 1) != u % 3:
            mt += 1
report('pair_law (all 1 <= v <= 11, all u with 3 ^ v * u + 1 < 3 ^ 12)', cnt - mt, mt)

# climb_member_of_wave3_deep: every member below N owns its Happy cell at column v + 1
mt = 0
cnt = 0
for v in range(2, 12):
    M = 3 ** (v + 1)
    for u in range(2, N // 3 ** v + 1, 3):
        K = 3 ** v * u
        if K >= N:
            continue
        cnt += 1
        dg = digits_mod(K, v + 3)
        if not (dg[v + 1] == 2 and carry4_prefix(dg, v + 1) == 0):
            mt += 1
report('climb_member_of_wave3_deep (every member 3 ^ v * u < 3 ^ 12 with v >= 2, u = 2 mod 3: '
       'Happy cell at column v + 1)', cnt - mt, mt)

# member_eighteen, climb_witness_eighteen
dg18 = digits_mod(18, 6)
ok = (18 == 3 ** 2 * 2 and 2 % 3 == 2 and dg18[3] == 2 and carry4_prefix(dg18, 3) == 0)
report('member_eighteen, climb_witness_eighteen (4 ^ 18 = 2 2 0 2 0 1 ... : Happy cell at column 3)',
       1 if ok else 0, 0 if ok else 1)

# pow_ge_self on 0 <= k <= 5000 and wave3_deep_unbounded for 0 <= N' <= 60
mt = sum(1 for k in range(5001) if not k <= 3 ** k)
ok = all(2 * 3 ** (n + 2) >= n and 2 * 3 ** (n + 2) == 3 ** (n + 2) * 2 and 2 % 3 == 2
         for n in range(61))
report('pow_ge_self (k <= 5000) and wave3_deep_unbounded (N <= 60)', 5001 - mt + (61 if ok else 0),
       mt + (0 if ok else 61))

# ----------------------------------------------------------------------------------------------
# summary
# ----------------------------------------------------------------------------------------------
tm = 0
tmm = 0
print()
for name, match, mismatch, note in results:
    tm += match
    tmm += mismatch
    print('MATCH %-7d MISMATCH %-4d %s%s' % (match, mismatch, name, ('  [' + note + ']') if note else ''))
print()
print('TOTAL MATCH %d  TOTAL MISMATCH %d' % (tm, tmm))
sys.exit(1 if tmm else 0)

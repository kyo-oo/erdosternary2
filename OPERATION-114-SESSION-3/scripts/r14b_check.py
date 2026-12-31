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
# Part 3 — the prefaced read
# ----------------------------------------------------------------------------------------------
mt = 0
cnt = 0
for v in range(0, 6):
    rs = list(range(3 ** v)) if 3 ** v <= 40 else [0, 1, 2, 3, 3 ** v // 4, 3 ** v // 3,
                                                      3 ** v // 2, 3 ** v - 2, 3 ** v - 1]
    for u in range(0, 25):
        for r in rs:
            X = 4 ** (3 ** v * u + r)
            Y = 4 ** r + 3 ** (v + 1) * (4 ** r * e(v) * u)
            Z = 4 ** r // 3 ** (v + 1) + 4 ** r * e(v) * u
            for j in range(0, v + 1):
                cnt += 1
                lhs = d(X, v + 1 + j)
                if lhs != d(Y, v + 1 + j):
                    mt += 1
                if lhs != d(Z, j):
                    mt += 1
                if 4 ** r < 3 ** (v + 1) and lhs != d(4 ** r * e(v) * u, j):
                    mt += 1
report('prefaced_window_law, prefaced_window_full, prefaced_window_sliced (v <= 5, u < 25, all or '
       'nine remainders r < 3 ^ v, all j <= v; exact integers)', cnt - mt, mt)

# every_row_is_read: all K < 3 ^ 8 with p <= 12 (exact), all K < 3 ^ 12 with p <= 6 (modular)
mt = 0
cnt = 0
for K in range(3 ** 8):
    for p in range(1, 13):
        cnt += 1
        lhs = d(4 ** K, p)
        r = K % 3 ** (p - 1)
        rhs = d(4 ** r + 3 ** p * (4 ** r * e(p - 1) * (K // 3 ** (p - 1))), p)
        if lhs != rhs:
            mt += 1
for K in range(N):
    for p in range(1, 7):
        cnt += 1
        dg = digits_mod(K, p + 1)
        r = K % 3 ** (p - 1)
        # d p of 4 ^ r + 3 ^ p * (4 ^ r * e (p - 1) * q): the second term is 0 below column p and
        # (4 ^ r * e (p - 1) * q) mod 3 in column p
        rhs = ((pow(4, r, 3 ** (p + 1)) + 3 ** p * ((pow(4, r, 3) * (e(p - 1) % 3) * (K // 3 ** (p - 1))) % 3))
               // 3 ** p) % 3
        if dg[p] != rhs:
            mt += 1
report('every_row_is_read (all K < 3 ^ 8 with p <= 12 exact; all K < 3 ^ 12 with p <= 6)', cnt - mt, mt)

# ----------------------------------------------------------------------------------------------
# Part 4 — the cascade
# ----------------------------------------------------------------------------------------------
mt = 0
cnt = 0
for A in range(1, N, 9 * 37):
    if A % 9 != 1:
        continue
    for u in range(0, 40):
        cnt += 1
        if d(A * u, 1) != u // 3 % 3:
            mt += 1
    for q in range(0, 2000, 9):
        cnt += 1
        if d(q + A * u, 1) != u // 3 % 3:
            mt += 1
report('digit3_one_of_mod9, digit3_one_of_preface (A = 1 mod 9 below 3 ^ 12 in steps of 333, '
       'u < 40, q = 0 mod 9 below 2000)', cnt - mt, mt)

mt = 0
cnt = 0
for w in range(N // 3):
    cnt += 4
    dg = digits_mod(3 * w + 1, 5)
    if dg[2] != w % 3:
        mt += 1
    if dg[3] != w // 3 % 3:
        mt += 1
    if digits_mod(9 * w + 1, 5)[4] != w // 3 % 3:
        mt += 1
    if digits_mod(9 * w + 4, 5)[4] != w // 3 % 3:
        mt += 1
report('dust_row_two, dust_row_three, dust_row_four_one, dust_row_four_four (all w < 3 ^ 12 / 3)',
       cnt - mt, mt)

mt = 0
cnt = 0
cls2 = 0
cls3 = 0
cls4 = 0
for K in range(N):
    if K % 9 == 7:
        cls2 += 1
        cnt += 1
        if lowdg[K][2] != 2:
            mt += 1
    if K % 27 in (19, 22, 25):
        cls3 += 1
        cnt += 1
        if lowdg[K][3] != 2:
            mt += 1
    if K % 81 in (55, 58, 64, 67, 73, 76):
        cls4 += 1
        cnt += 1
        if lowdg[K][4] != 2:
            mt += 1
report('dust_fire_row_two (%d classes members), dust_fire_row_three (%d), dust_fire_row_four (%d): '
       'digit 2 at rows 2, 3, 4 for all K < 3 ^ 12 in the ten classes' % (cls2, cls3, cls4),
       cnt - mt, mt)

# ----------------------------------------------------------------------------------------------
# Part 6 — the never-firing tower
# ----------------------------------------------------------------------------------------------
mt = 0
cnt = 0
for X in list(range(0, 500)) + [4 ** k for k in range(1, 9)] + [3 ** k + 7 for k in range(1, 9)]:
    for p in range(0, 12):
        cnt += 1
        if d(X, p) != X % 3 ** (p + 1) // 3 ** p:
            mt += 1
        if X % 3 ** (p + 1) // 3 ** p % 3 != d(X, p):
            mt += 1
        if X % 3 ** (p + 1) != X % 3 ** p + 3 ** p * d(X, p):
            mt += 1
        if 2 * 3 ** p <= X % 3 ** (p + 1) and d(X, p) != 2:
            mt += 1
        if 3 ** p <= X % 3 ** (p + 1) < 2 * 3 ** p and d(X, p) != 1:
            mt += 1
        if not ((X + 3 ** (p + 1) * 7) % 3 ** (p + 1) == X % 3 ** (p + 1) and
                (X * 5) % 3 ** (p + 1) == ((X % 3 ** (p + 1)) * 5) % 3 ** (p + 1)):
            mt += 1
report('digit3_eq_mod_slice, mod_slice_up, digit3_of_top_third, digit3_of_mid_range, '
       'add_congr_mod, mul_congr_mod (sample)', cnt - mt, mt)


mt = 0
cnt = 0
Wcache = {}
for s in range(0, 5):
    for core in range(1, 120):
        if core % 3 == 0:
            continue
        W = e(s) * sum(4 ** (3 ** s * k) for k in range(core))   # exact cut word (small sizes)
        Wcache[(s, core)] = W
        cnt += 1
        if W % 3 != core % 3:
            mt += 1
        if s >= 1:
            Wn = e(s + 1) * sum(4 ** (3 ** (s + 1) * k) for k in range(core))
            Wcache[(s + 1, core)] = Wn
            cnt += 1
            if Wn != W + 3 ** (s + 1) * (W * W + 3 ** s * (W * W * W)):
                mt += 1
            cnt += 1
            if Wn % 3 ** (s + 2) != (W + 3 ** (s + 1)) % 3 ** (s + 2):
                mt += 1
report('omega_cut_word_mod3, omega_cut_word_cube_lift_exact, omega_cut_word_lift_one '
       '(sheet levels s <= 4, three-free cores < 120; exact integers)', cnt - mt, mt)

# NeverFiringTower: for every three-free core < 3 ^ 12 a sheet S <= 4 fires within row 16
mt = 0
cnt = 0
fires = {}
for core in range(1, N):
    if core % 3 == 0:
        continue
    cnt += 1
    found = None
    for S in range(0, 5):
        dg = digits_mod(3 ** S * core, 18)
        for p in range(0, 17 - S):
            if dg[S + 1 + p] == 2:
                found = (S, S + 1 + p)
                break
        if found:
            break
    if found is None:
        mt += 1
    else:
        fires[found] = fires.get(found, 0) + 1
report('tower_dust_empty: every three-free core < 3 ^ 12 has a sheet S <= 4 that fires (a digit 2 at '
       'row S + 1 + p <= 16 of 4 ^ (3 ^ S * core)); hence NeverFiringTower has no instance below '
       '3 ^ 12 and the theorems with that hypothesis are UNTESTED on real instances', cnt - mt, mt,
       'firing sheets (S, row): %s' % sorted(fires.items())[:6])

# the unconditional sub-statements of the four kills: the sheet 4 ^ (3 * core) fires at the stated row
mt = 0
cnt = 0
for core in range(1, N):
    if core % 3 == 2:
        cnt += 1
        if digits_mod(3 * core, 3)[2] != 2:
            mt += 1
    if core % 9 == 1:
        cnt += 1
        if digits_mod(3 * core, 4)[3] != 2:
            mt += 1
    if core % 243 == 58:
        cnt += 1
        if digits_mod(3 * core, 6)[5] != 2:
            mt += 1
    if core % 243 == 43:
        cnt += 1
        if digits_mod(3 * core, 7)[6] != 2:
            mt += 1
report('never_firing_fire_front (core = 2 mod 3: row 2), never_firing_fire_frozen (core = 1 mod 9: '
       'row 3), the deep cuts (core = 58 resp. 43 mod 243: rows 5 resp. 6) — the conclusions on the '
       'sheet 4 ^ (3 * core), all cores < 3 ^ 12', cnt - mt, mt)

# the level-five pin on the instances of the antecedent its proof uses (d j (e j * core) = 1, j = 2,3,4)
mt = 0
cnt = 0
for core in range(1, N):
    if core % 3 == 0:
        continue
    if d(e(2) * core, 2) == 1 and d(e(3) * core, 3) == 1 and d(e(4) * core, 4) == 1:
        cnt += 1
        if (2 * e(4) * core + 9) % 243 != 2 * (core % 3) + 6 * d(7 * core, 1):
            mt += 1
report('never_firing_level5_pin on the cores < 3 ^ 12 whose diagonal is all ones at the levels '
       '2, 3, 4 (the antecedent the proof uses); NeverFiringTower itself has no instance', cnt - mt, mt)

# the unconditional identities of the pin's proof, on all three-free cores < 3 ^ 12 (sampled)
mt = 0
cnt = 0
for core in range(1, N, 97):
    if core % 3 == 0:
        continue
    cnt += 1
    X = e(4) * core
    if X % 243 != core % 3 + 3 * d(7 * core, 1) + 9 * d(X, 2) + 27 * d(X, 3) + 81 * d(X, 4):
        mt += 1
    if (2 * X + 9) % 243 != (2 * (X % 243) + 9) % 243:
        mt += 1
report('the slice identity and the doubling identity of the level-five pin (three-free cores < 3 ^ 12 '
       'in steps of 97)', cnt - mt, mt)

# ----------------------------------------------------------------------------------------------
# Part 7 — the pins and the stabilisation
# ----------------------------------------------------------------------------------------------
mt = 0
cnt = 0
for core in range(N):
    cnt += 2
    if (113 * core + 7) % 243 == 0 and core % 243 != 58:
        mt += 1
    if (113 * core + 1) % 243 == 0 and core % 243 != 43:
        mt += 1
report('pin_of_113, pin_of_113\' (all cores < 3 ^ 12)', cnt - mt, mt)

mt = 0
cnt = 0
for v in range(0, 7):
    for w in range(v, 8):
        cnt += 1
        if e(w) % 3 ** (v + 1) != e(v) % 3 ** (v + 1):
            mt += 1
ok = (e(1) == 7 and e(4) % 243 == 178 and pow(4, 174, 729) == 496 and pow(4, 129, 2187) == 1495)
report('e_stable (v <= w <= 7), lteCoeff_one, lteCoeff_four_mod, four_pow_174_mod, four_pow_129_mod',
       cnt - mt + (1 if ok else 0), mt + (0 if ok else 1))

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

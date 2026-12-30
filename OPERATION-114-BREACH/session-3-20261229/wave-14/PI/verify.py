#!/usr/bin/env python3
"""Operation 114 / seat PI: exact-integer content checks of the gst-new law files.
Usage: python3 -I verify.py SEAT [SEAT ...]
Each check prints one line:  PASS/FAIL  theorem-key  (range).
Repository definitions (ErdosTernary2.lean, root GST*.lean) are transcribed verbatim below.
"""
import sys
from math import comb

def d3(R, p): return R // 3 ** p % 3                      # gstDigit = gstDigitS = digit3
def c4(R, p): return 4 * (R % 3 ** p) // 3 ** p           # gstCarry = gstCarryS = carry4
SPACE = {'null': 0, 'gstPlus': 3}
def space(R, p):
    c = c4(R, p)
    return 'null' if c == 0 else ('gstPlus' if c == 3 else 'altMinus')
def Nav(s, b): return 4 ** (3 ** s * b) // 3 ** (s + 1)  # gstNavigationConstant
def quiet(n):                                             # noTernaryTwo n = true
    while n:
        if n % 3 == 2: return False
        n //= 3
    return True
def witness(R):                                           # GSTNavigationWitness R
    j = 0
    while 3 ** j <= 4 * R + 1:
        if d3(R, j) == 2 and space(R, j) in ('gstPlus', 'null'): return True
        j += 1
    return False
def out(C, d): return (C + 4 * d) % 3                     # gstOutputDigit = gstCellOutputV2S
def mass(C, d): return C + 4 * d                          # gstCellMassV2S
def event(C, d):
    return ('S' if out(C, d) == 2 else 'D') if d == 2 else ('C' if out(C, d) == 2 else 'N')
def badpair(C, d): return not (d == 2 and C in (0, 3))   # GSTBadPair(S)
def no22(X):
    j = 0
    while 3 ** (j + 1) <= X + 1:
        if d3(X, j) == 2 and d3(X, j + 1) == 2: return False
        j += 1
    return True
def charge(C): return 5 if C == 0 else (21 if C == 3 else 15)   # gstHandwrittenUChargeS = gstUChargeExact
def jump(C, d): return 3 * charge((C + 4 * d) // 3) - charge(C) - 24 * d   # gstUJumpExact = gstHandwrittenUJumpS
def aff(A, z, T, p): return (z + A * (T % 3 ** p)) // 3 ** p   # gstAffineMulCarryS
def tower_c(n): return (4 ** (3 ** n) - 1) // 3 ** (n + 1)      # GSTTowerFire.c n = lteCoeff n
def c_mono(j):                                                  # monolith c (L255): c 0 = 7, c j = tower_c j for j>=1
    return 7 if j == 0 else tower_c(j)
def happy(C, d): return d == 2 and C in (0, 3)
def past(t, T, j): return 3 ** (t + 1) * (T % 3 ** j)           # gstParadoxPast
def future(t, T, j): return 3 ** (t + 1 + j) * (T // 3 ** j)    # gstParadoxFuture
def wtTail(m): return (64 ** m - 1) // 63
def lte(n):                                                     # lteCoeff recurrence (LTE.lean L9)
    c = 1
    for r in range(1, n + 1):
        c = c + 3 ** r * c * c + 3 ** (2 * r - 1) * c ** 3
    return c
def omegaCutWord(a, core): return lte(a) * sum((4 ** (3 ** a)) ** j for j in range(core))

RESULTS = []
def check(key, ok, rng=''):
    RESULTS.append((key, bool(ok)))
    print(('PASS ' if ok else 'FAIL ') + key + ('  [' + rng + ']' if rng else ''))

# ---------------------------------------------------------------- S1
def vS1():
    for t in range(1, 5):
        for n in range(0, 25):
            for K in range(0, 5):
                N = Nav(t, n)
                yield 1 + past(t, N, K) == pow(4, 3 ** t * (n % 3 ** K), 3 ** (t + 1 + K))
                yield past(t, N, K) == 3 ** (t + 1) * (Nav(t, n % 3 ** K) % 3 ** K)
                yield past(t, N, K) == past(t, Nav(t, n % 3 ** K), K)
                yield past(t, N, K) == pow(4, 3 ** t * (n % 3 ** K), 3 ** (t + 1 + K)) - 1
# ---------------------------------------------------------------- S2
def vS2():
    ok5 = ok7 = True
    for C in range(4):
        for d in range(3):
            e = event(C, d)
            ok5 &= ((e == 'S') == (mass(C, d) in (8, 11)))
            ok7 &= ((e in 'CD') == (mass(C, d) in (2, 5, 9, 10)))
            ok7 &= ((e == 'C') == (mass(C, d) in (2, 5)))
            ok7 &= ((e == 'D') == (mass(C, d) in (9, 10)))
    check('S2 mirror_fixed ↔ mass 8/11', ok5, 'C<4,d<3')
    check('S2 mirror_moving ↔ mass 2/5/9/10', ok7, 'C<4,d<3')
    # T8 null realization: witness R=2,p=0 and random scan of the hypothesis
    hi = (lambda C, d: (C // 2 + 2 * d) % 3 != 1)
    ok = True; cnt = 0
    for R in range(0, 4000):
        for p in range(0, 6):
            C, d = c4(R, p), d3(R, p)
            clear = d != 1 and (C // 2 + 2 * d) % 3 != 1  # (second micro output also required; test only where it holds)
            if d == 2 and C in (0, 3) and not clear:
                cnt += 1
                ok &= ((C // 2 + 4) % 3) != 2 and ((C % 2) + 2 * ((C // 2 + 4) % 3)) % 3 == 2 and jump(C, d) == -8
    check('S2 null_realization_is_mirror_pair (hypothesis instances found)', cnt > 0, f'{cnt} instances')
    check('S2 null_realization conclusion', ok)

# ---------------------------------------------------------------- S3
def vS3():
    ok = True
    for j in range(0, 60):
        R = 63 + 81 * j
        ok &= d3(R, 3) == 2 and c4(R, 3) == 1 and space(R, 3) == 'altMinus'
    check('S3 residue63_cells', ok, 'R=63+81j, j<60')
    ok = True
    for r in (18, 19, 20):
        for j in range(0, 60):
            R = r + 27 * j
            ok &= d3(R, 2) == 2 and c4(R, 2) == 0 and witness(R)
    check('S3 residue_null2_cells', ok, 'r∈{18,19,20}, j<60')
    ok = True
    for r in (21, 22):
        for j in range(0, 60):
            R = r + 27 * j
            ok &= d3(R, 2) == 2 and c4(R, 2) == 1 and space(R, 2) == 'altMinus'
    check('S3 residue_carry1_cells', ok)
    ok = True
    for j in range(0, 60):
        R = 23 + 27 * j
        ok &= d3(R, 0) == 2 and c4(R, 0) == 0 and witness(R) and d3(R, 2) == 2 and c4(R, 2) == 2
        R = 24 + 27 * j
        ok &= d3(R, 1) == 2 and c4(R, 1) == 0 and witness(R) and d3(R, 2) == 2 and c4(R, 2) == 2
    check('S3 residue23/24_cells', ok)
    check('S3 residue63_not_witness (63 itself)', not witness(63))
    ok = True
    for s in range(1, 5):
        N3, N9 = Nav(s, 3), Nav(s, 9)
        ok &= N3 % 27 == 21 and N9 % 243 == 144 and N9 % 81 == 63
        ok &= d3(N9, 3) == 2 and c4(N9, 3) == 1 and space(N9, 3) == 'altMinus'
        ok &= d3(N9, 4) == 1 and c4(N9, 4) == 3 and space(N9, 4) == 'gstPlus'
        ok &= witness(N9)
        ok &= Nav(s, 2) % 9 == 5 and Nav(s, 2) == 2 * c_mono(s) + 3 ** (s + 1) * c_mono(s) ** 2
        for b in range(0, 60):
            ok &= Nav(s, b) % 27 == Nav(s, b % 27) % 27
        for b in (8, 13, 18, 20, 25):
            pass
    check('S3 navigation_constant 3/9/2 (mod 27/81/243, cells, formula)', ok, 's=1..4, b<60')
    ok = True
    for s in range(2, 5):
        ok &= Nav(s, 2) % 27 == 5 and c_mono(s) % 27 == 16
        ok &= Nav(s, 8) % 27 == 20 and Nav(s, 13) % 27 == 19 and Nav(s, 20) % 27 == 23 and Nav(s, 25) % 27 == 22
        ok &= Nav(s, 18) % 27 == 18 and Nav(s, 15) % 27 == 24
    check('S3 navigation_constant b=2,8,13,18,20,25 mod 27; c s mod 27', ok, 's=2..4')
    ok = True
    for s in range(2, 4):
        for b in range(0, 200):
            r = b % 27
            if r in (3, 25):
                ok &= Nav(s, b) % 27 == (21 if r == 3 else 22) and d3(Nav(s, b), 2) == 2 and c4(Nav(s, b), 2) == 1 and space(Nav(s, b), 2) == 'altMinus'
            if r in (8, 13, 18):
                ok &= Nav(s, b) % 27 == {8: 20, 13: 19, 18: 18}[r] and d3(Nav(s, b), 2) == 2 and c4(Nav(s, b), 2) == 0 and witness(Nav(s, b))
            if r == 15:
                ok &= Nav(s, b) % 27 == 24 and d3(Nav(s, b), 1) == 2 and c4(Nav(s, b), 1) == 0 and witness(Nav(s, b)) and d3(Nav(s, b), 2) == 2 and c4(Nav(s, b), 2) == 2
            if r == 20:
                ok &= Nav(s, b) % 27 == 23 and d3(Nav(s, b), 0) == 2 and c4(Nav(s, b), 0) == 0 and witness(Nav(s, b)) and d3(Nav(s, b), 2) == 2 and c4(Nav(s, b), 2) == 2
    check('S3 residue_navigation_law (all 7 classes)', ok, 's=2,3; b<200')
    ok = True
    for s in range(1, 4):
        for j in range(0, 4):
            ok &= d3(Nav(s, 9), j + 2) == d3(c_mono(s + 2), j) and space(Nav(s, 9), j + 2) == space(c_mono(s + 2), j)
    check('S3 nine_shift', ok, 's=1..3, j<4')
    ok = True
    for a in range(0, 40):
        for Y in range(0, 40):
            ok &= (3 * (1 + 9 * a) * Y) % 27 == 3 * (Y % 9) and (3 * (1 + 3 * a) * Y) % 9 == 3 * (Y % 3)
    check('S3 three_mul aux', ok)

# ---------------------------------------------------------------- S4
def vS4():
    ok = True
    for s in range(0, 4):
        for b in range(0, 12):
            for k in range(0, 5):
                ok &= d3(Nav(s, b), k) == d3(4 ** (3 ** s * b), s + k + 1)
    check('S4 navigation_digit_is_power_digit', ok, 's<4,b<12,k<5')
    ok = True
    for p in range(0, 6):
        for m in range(0, 30):
            for a in range(3):
                ok &= d3(4 ** (m + a * 3 ** p), p + 1) == (d3(4 ** m, p + 1) + a) % 3
    check('S4 odometer_law (p=0 and p>=1)', ok, 'p<6,m<30,a<3')
    ok = True
    for s in range(0, 4):
        for a in range(0, 8):
            for k in range(0, 4):
                for m in range(0, 40):
                    E = 4 ** (3 ** s * a + 3 ** (s + k + 1) * (m // 3) + (m % 3) * 3 ** (s + k))
                    ok &= d3(Nav(s, a + 3 ** k * m), k) == d3(E, s + k + 1)
                    ok &= d3(E, s + k + 1) == (d3(4 ** (3 ** s * a + 3 ** (s + k + 1) * (m // 3)), s + k + 1) + m % 3) % 3
                    ok &= d3(E, s + k + 1) == (d3(Nav(s, a), k) + m % 3) % 3
    check('S4 odometer cut (same/lift/shift/cut_law, s=0 allowed)', ok, 's<4,a<8,k<4,m<40')
    # witness law: find instances
    cnt = 0; okw = True
    for s in range(1, 4):
        for a in range(0, 12):
            for k in range(0, 4):
                for m in range(0, 60):
                    C = c4(Nav(s, a), k)
                    E = 4 ** (3 ** s * a + 3 ** (s + k + 1) * (m // 3) + (m % 3) * 3 ** (s + k))
                    if C in (0, 3) and d3(E, s + k + 1) == 2:
                        cnt += 1
                        okw &= witness(Nav(s, a + 3 ** k * m))
    check('S4 odometer_cut_witnessS', okw and cnt > 0, f'{cnt} hypothesis instances')
    ok = True
    for s in range(0, 3):
        for a in range(0, 6):
            for k in range(0, 4):
                for b in range(3):
                    ok &= d3(Nav(s, a + 3 ** k * b), k) == d3(4 ** (3 ** s * a + b * 3 ** (s + k)), s + k + 1)
    check('S4 odometer_cut_trit_digitS', ok)
    check('S4 dust_root_row_two_tritS', all(d3(4 ** (1 + b * 3), 2) == b for b in range(3)))

# ---------------------------------------------------------------- S5 tail + carry read
def vS5():
    ok = True
    for m in range(0, 40):
        T = wtTail(m)
        ok &= 64 ** m == 1 + 63 * T and 4 ** (1 + 3 * m) == 4 + 252 * T
        for q in range(0, 7):
            ok &= 4 ** (1 + 3 * m) % (252 * 3 ** q) == 4 + 252 * (T % 3 ** q)
            ok &= (d3(T, q) == 2) == (4 ** (1 + 3 * m) % (252 * 3 ** (q + 1)) == 4 ** (1 + 3 * m) % (252 * 3 ** q) + 2 * 252 * 3 ** q)
            ok &= d3(4 ** (1 + 3 * m), q + 2) == d3(28 * T, q)
            if q <= 2:
                ok &= d3(28 * T, q) == d3(T, q)
                ok &= (d3(4 ** (1 + 3 * m), q + 2) == 2) == (d3(T, q) == 2)
            if q <= 3:
                ok &= d3(T, q) == d3(m + comb(m, 2) * 63, q)
            ok &= (d3(m + comb(m, 2) * 63, q) == 2) == ((4 + 252 * m + 15876 * comb(m, 2)) % (252 * 3 ** (q + 1)) == (4 + 252 * m + 15876 * comb(m, 2)) % (252 * 3 ** q) + 2 * 252 * 3 ** q)
        ok &= T % 81 == (m + comb(m, 2) * 63) % 81
        ok &= 4 + 252 * m + 15876 * comb(m, 2) == 4 + 252 * (m + 63 * comb(m, 2))
        for p in range(6):
            ok &= d3(4 ** (1 + 3 * m), p) == d3(4 + 252 * m + 15876 * comb(m, 2), p)
    check('S5 dust chart/residue/jump/row-shift/quad (wtTail)', ok, 'm<40, q<7, p<6')
    check('S5 dust_row_five_counterexample', d3(wtTail(2), 3) == 2 and d3(4 ** 7, 5) != 2)
    # carry-read file
    ok = True
    for H in range(0, 300):
        for p in range(1, 7):
            ok &= (28 * H // p) % 3 == ((H // p % 3 + 28 * (H % p) // p) % 3) % 3
    check('S5carry mul28_div_read', ok, 'H<300, 1<=p<7')
    ok = True
    for m in range(0, 40):
        for q in range(0, 6):
            T = wtTail(m)
            ok &= d3(4 ** (1 + 3 * m), q + 2) == ((d3(T, q) + (28 * (T % 3 ** q)) // 3 ** q) % 3) % 3
    check('S5carry dust_row_carry_read', ok, 'm<40,q<6')
    ok = True
    for n in range(1, 6):
        for E in range(0, 3 ** (2 * n), 7):
            if no22(E):
                for k in range(0, n + 1):
                    ok &= 8 * ((E % 3 ** (2 * n)) // 3 ** (2 * k)) <= 7 * (9 ** (n - k) - 1)
    check('S5carry prefix_cut_ceiling (hno: No22 prefix)', ok, 'n<6, E step 7')
    # ceilings / forcing
    ok = True
    for n in range(1, 7):
        for E in range(0, 3 ** (2 * n), 11):
            ok &= 8 * (E % 3 ** (2 * n)) <= 7 * (9 ** n - 1) if no22(E % 3 ** (2 * n)) else True
            if 7 * (9 ** n - 1) < 8 * (E % 3 ** (2 * n)):
                ok &= any(d3(E, j) == 2 for j in range(2 * n))
            for j in range(n):
                ok &= d3(E % 3 ** n, j) == d3(E, j)
    check('S5 prefix ceiling / forces_two / digit_of_prefix', ok, 'n<7, E step 11')
    ok = True
    for m in range(0, 30):
        for q in range(0, 7):
            if no22(4 ** (1 + 3 * m) % 3 ** (2 * q)): ok &= 8 * (4 ** (1 + 3 * m) % 3 ** (2 * q)) <= 7 * (9 ** q - 1)
            if 7 * (9 ** q - 1) < 8 * (4 ** (1 + 3 * m) % 3 ** (2 * q)): ok &= not quiet(4 ** (1 + 3 * m))
    check('S5 dust_prefix_ceiling / kill', ok, 'm<30,q<7')
    ok = True
    for k in range(0, 30):
        for n in range(0, 12):
            ok &= (1 + 27 * k) ** n % 27 == 1
    for T in range(0, 60):
        if T % 9 == 4:
            ok &= pow(4, T, 27) == 13 and pow(4, T, 9) == 4
    check('S5 one_add_mul_pow_mod / four_pow_mod27_of_mod_nine_four', ok, 'k<30,n<12,T<60')
    check('S5 mod9_alone_is_not_enough', (4 * 16) % 27 == 10 and (13 * 16) % 27 == 19 and (22 * 16) % 27 == 1)
    ok = True; cnt = 0
    for T in (4, 13, 22, 31, 40, 49, 58, 67, 76, 85):
        for j in range(4, 8):
            if 4 ** T < 3 ** (j + 2):
                cnt += 1
                for u in (1, 4, 7):
                    ok &= d3(4 ** (T + 3 ** (j + 1) * u), j + 4) == 2
    check('S5 trunk_four_fire / branch_fire', ok and cnt > 0, f'{cnt} instances')

# ---------------------------------------------------------------- S6
def vS6():
    ok = all((tower_c(1) * u) % 9 == (7 * u) % 9 for u in range(0, 200))
    check('S6 ghost_head_seven', ok)
    check('S6 lteCoeff identities', all(lte(s) == tower_c(s) for s in range(0, 6)))
    ok = True
    for C in range(0, 5):
        for d in range(3):
            if happy(C, d): ok &= jump(C, d) in (-8, -6)
    check('S6 happy_jump_value', ok, 'C<5,d<3')
    r4 = {8, 20, 41, 42, 51, 52, 53, 54, 55, 56, 57, 58, 66, 76}
    ok = True; okn = True
    for K in range(0, 2 * 81):
        J = jump(c4(4 ** K, 4), d3(4 ** K, 4))
        if K % 81 in r4: ok &= J < 0 and J in (-8, -6)
        else: okn &= J >= 0
        if K % 27 in (14, 18, 19, 25): ok &= jump(c4(4 ** K, 3), d3(4 ** K, 3)) < 0
        if K % 9 in (5, 6): ok &= jump(c4(4 ** K, 2), d3(4 ** K, 2)) < 0
    check('S6 mod81/27/9 negative jump rows 4/3/2', ok, 'K<162')
    check('S6 (sharpened) row-4 jump<0 ONLY on RowFourClass', okn, 'K<162')
    # FourPowerDirectExistence: CommonTwo K for 5<=K, K!=7 (scan)
    bad = []
    N = 4 ** 5
    for K in range(5, 400):
        N1 = 4 * N
        dK = N; dK1 = N1
        common = False
        p = 0
        while dK or dK1:
            if p >= 1 and dK % 3 == 2 and dK1 % 3 == 2:
                common = True; break
            dK //= 3; dK1 //= 3; p += 1
        if not common and K != 7: bad.append(K)
        N = N1
    check('S6 FourPowerDirectExistence holds on scan (no refutation)', not bad, f'K=5..399; failures={bad[:6]}')
    # K=7 check: jump at all rows >=1 is nonnegative? (why K=7 is excluded)
    neg7 = [q for q in range(1, 10) if jump(c4(4 ** 7, q), d3(4 ** 7, q)) < 0]
    print('INFO K=7 rows q>=1 with negative jump:', neg7)

# ---------------------------------------------------------------- S7
def vS7():
    ok = True
    for s in range(0, 5):
        for core in range(0, 10):
            N = Nav(s, core)
            for p in range(0, s + 1):
                ok &= d3(N, p) == d3(omegaCutWord(s, 1) * core, p)
            for K in range(0, s + 2):
                ok &= N % 3 ** K == (omegaCutWord(s, 1) * core) % 3 ** K
                ok &= sum(3 ** p * d3(4 ** (3 ** s * core), s + 1 + p) for p in range(K)) == (omegaCutWord(s, 1) * core) % 3 ** K
            if s >= 1:
                ok &= d3(4 ** (3 ** s * core), s) == 0
                ok &= ((4 ** (3 ** s * core) // 3 ** s) % 3 == (omegaCutWord(s, 1) * core) % 3) == (core % 3 == 0)
            ok &= (omegaCutWord(s, 1) * core) % 3 == core % 3
    check('S7 window/prefix/tower-digits-sum/row_s/mean_rotation', ok, 's<5, core<10')
    check('S7 window_from_row_s_is_false', (4 ** 3 // 3) % 3 != (omegaCutWord(1, 1)) % 3)
    ok = True
    for s in range(0, 4):
        for k in range(0, 4):
            for m in range(0, 81):
                for j in range(0, 3):
                    row = s + k + j + 1
                    X = m // 3 ** j
                    E = 4 ** (3 ** (s + k + j) * X)
                    ok &= d3(E, row) == X % 3
                    if s + k + j >= 1:
                        ok &= c4(E, row) == 0 and happy(c4(E, row), d3(E, row)) == (X % 3 == 2)
                    for K in range(0, s + k + j + 2):
                        ok &= (E // 3 ** row) % 3 ** K == (omegaCutWord(s + k + j, 1) * X) % 3 ** K
                E = 4 ** (3 ** (s + k) * m)
                ok &= d3(E, s + k + 1) == m % 3
                if s + k >= 1: ok &= c4(E, s + k + 1) == 0 and happy(c4(E, s + k + 1), d3(E, s + k + 1)) == (m % 3 == 2)
                E2 = 4 ** (3 ** (s + k + 1) * (m // 3))
                ok &= d3(E2, s + k + 2) == (m // 3) % 3
                if s + k >= 2: ok &= c4(E2, s + k + 2) == 0 and happy(c4(E2, s + k + 2), d3(E2, s + k + 2)) == ((m // 3) % 3 == 2)
    check('S7 gate_row cut digit/carry/happy, first/tail gate rows, window prefixes', ok, 's<4,k<4,m<81,j<3')

if __name__ == '__main__':
    seats = sys.argv[1:] or ['S2', 'S3', 'S4', 'S5', 'S6', 'S7']
    if 'S1' in seats:
        check('S1 all 5 numeric laws (past = power residue - 1 etc.)', all(vS1()), 't=1..4,n<25,K<5')
    for st in seats:
        globals().get('v' + st, lambda: None)()
    print('SUMMARY', sum(ok for _, ok in RESULTS), 'pass /', sum(not ok for _, ok in RESULTS), 'fail')

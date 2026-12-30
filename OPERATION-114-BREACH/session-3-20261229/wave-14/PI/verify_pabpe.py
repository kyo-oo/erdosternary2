#!/usr/bin/env python3
"""Operation 114 / seat PI: exact-integer content checks for PA, PB, PE (uses verify.py definitions)."""
import sys
from math import comb
sys.argv = ['x']
exec(open('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-14/PI/verify.py').read().split("if __name__")[0])

def cantorian(K):
    return all(d3(4 ** K, p) != 2 for p in range(1, 4 ** K .bit_length() + 2))
def quietTo(K, R):
    return all(d3(4 ** K, r) != 2 for r in range(R + 1))
def W(u, s):   # worldtraceWitness u s
    return 2 * u * (4 ** (3 ** s) - 1) - (6 * ((7 * u) % 9) - 27) * 3 ** s
def dvd(a, b): return b % a == 0

# ------------------------------------------------------------------ PA
def vPA():
    ok = True
    for K in range(0, 9): ok &= cantorian(K) == quiet(4 ** K)
    check('PA cantorian_power_quiet / exists_digit_two_of_not_cantorian', ok, 'K<9')
    ok = True
    for s in range(1, 5):
        ok &= not cantorian(3 ** s) or s < 2
        for b in (2, 5, 8, 11, 14, 17, 20, 23): ok &= not cantorian(3 ** s * b)       # origin two
        ok &= not cantorian(3 ** s * 4)                                              # origin four
        for m in range(0, 12):
            if m % 9 == 4: ok &= not cantorian(3 ** s * (1 + 3 * m))                 # second trit 4
            if cantorian(3 ** s * (1 + 3 * m)): ok &= m % 3 != 1 or (m // 3) % 3 != 1
    for s in range(2, 5): ok &= not cantorian(3 ** s)
    check('PA cantorian forbids origin two/one/four/second-trit, second_trit_not_one', ok, 's<5, m<12')
    ok = True
    for s in range(1, 4):
        for b in range(0, 30):
            if cantorian(3 ** s * b): ok &= all(d3(Nav(s, b), i) != 2 for i in range(s + 6))
    check('PA navigation_quiet_of_cantorian / complete_bad', ok, 's<4, b<30')
    ok = True
    for p in range(0, 5):
        for m in range(0, 25):
            for a in range(3):
                if quiet(4 ** (m + a * 3 ** p)): ok &= (d3(4 ** m, p + 1) + a) % 3 != 2
    check('PA odometer_forces_lift', ok, 'p<5,m<25,a<3')
    ok = True
    for s in range(0, 4):
        for a in range(0, 10):
            for k in range(0, 4):
                for m in range(0, 30):
                    if all(d3(Nav(s, a + 3 ** k * m), i) != 2 for i in range(k + 4)): ok &= (d3(Nav(s, a), k) + m % 3) % 3 != 2
    check('PA cut_forces_origin_trit', ok, 's<4,a<10,k<4,m<30')
    ok = ok1 = ok2 = ok3 = True; cnt = 0
    for X in range(0, 600):
        if quiet(X):
            for K in range(0, 7):
                x = X % 3 ** K
                ok &= 2 * x + 1 <= 3 ** K
                for D in range(4):
                    cnt += 1
                    ck = aff(4, D, X, K)
                    ok1 &= 24 * x + charge(D) <= 3 ** K * charge(ck)
                    if D < 3: ok3 &= 24 * x + charge(D) <= 15 * 3 ** K and charge(ck) <= 15
                    if D + 4 * X < 3 ** K: ok2 &= 24 * X + charge(D) <= 5 * 3 ** K
                    ok &= ck < 3 or D >= 3
                if 1 + 4 * X < 3 ** K: ok2 &= 24 * X + 15 <= 5 * 3 ** K
            for m in range(0, 6):
                if X < 9 ** m: ok &= 8 * X <= 7 * (9 ** m - 1)
                for q in range(0, 5):
                    if X // 3 ** q < 9 ** m: ok &= 8 * (X // 3 ** q) <= 7 * (9 ** m - 1)
    check('PA quiet_ceiling 2X+1<=3^K; nine_power_bound(+suffix); carry<3', ok, 'X<600 quiet')
    check('PA quiet_u_potential_bound (D<4)', ok1, f'{cnt} instances')
    check('PA quiet_u_terminal_bound (+seed one)', ok2)
    check('PA quiet_u_potential_bound_sharp / charge<=15 (D<3)', ok3)
    ok = True
    for s in range(1, 4):
        for T in range(0, 300):
            ok &= past(s, T, 3) // 3 ** (s + 1) == T % 27 and future(s, T, 2) // 3 ** (s + 3) == T // 9
            if quiet(T):
                ok &= quiet(1 + past(s, T, 3)) and no22(past(s, T, 3) // 3 ** (s + 1)) and quiet(future(s, T, 2) // 3 ** (s + 3))
    for N in range(1, 5):
        for Y in range(0, 200):
            if quiet(Y): ok &= quiet(1 + 3 ** N * Y)
    check('PA past_packet_prefix / quiet past+future packets / quiet_add_shift', ok, 's<4,T<300,Y<200')
    ok = True
    for m in range(0, 40):
        P = 4 + 252 * m + 15876 * comb(m, 2) + 1000188 * comb(m, 3) + 63011844 * comb(m, 4)
        if cantorian(1 + 3 * m): ok &= d3(P, 5) != 2
    check('PA cantorian_forces_worldtrace_row_five', ok, 'm<40')
    ok = True
    for X in range(0, 200):
        for i in range(0, 8):
            for N in range(0, 8):
                if X < 3 ** N and N <= i: ok &= d3(X, i) == 0
    check('PA digit_zero_of_lt', ok)
    check('PA quiet_one / eighty_five / navigation_states / cantorian_one_and_four', quiet(1) and quiet(85) and Nav(0, 1) == 1 and Nav(0, 4) == 85 and cantorian(1) and cantorian(4))
    ok = True
    for P in range(0, 8): ok &= 24 * (4 ** 4 % 3 ** P) + 5 <= 15 * 3 ** P and 2 * (4 ** 4 % 3 ** P) + 1 <= 3 ** P
    for m in range(0, 6):
        if 4 ** 4 < 9 ** m: ok &= 8 * 256 <= 7 * (9 ** m - 1)
    check('PA ceilings on 4^4; forced_configuration (bad pairs, no witness)', ok and no22(85) and not witness(85) and all(badpair(aff(4, D, 85, j), d3(85, j)) for D in range(4) for j in range(0, 5)))
    check('PA bad_language_strictly_larger', badpair(1, 2) and badpair(2, 2))

# ------------------------------------------------------------------ PB
def vPB():
    ok = True
    for C in range(4):
        for d in range(3):
            w = (C, d)
            m = ((3 - C % 3) % 3, out(C, d))
            ok &= event(*m) == {'S': 'S', 'D': 'C', 'C': 'D', 'N': 'N'}[event(*w)]
            ok &= mass(*m) in (9, 10) if mass(*w) in (2, 5) else True
            if C < 3: ok &= ((3 - m[0] % 3) % 3, out(*m)) == (C % 3, d % 3)
    check('PB pbMirrorCell_event (mirror realized by a state map), mass create->destroy, involution on carry<3', ok, 'C<4,d<3')
    ok = True
    for R in range(0, 500):
        for p in range(0, 5):
            if p >= 1: ok &= out(c4(R, p), d3(R, p)) == d3(4 * R, p)
            for X in (R, R + 7): ok &= event(c4(X % 3 ** (p + 1), p), d3(X % 3 ** (p + 1), p)) == event(c4(X, p), d3(X, p))
    check('PB pb_output_eq_digit_four_mul (p>=1); pb_event_residue', ok, 'R<500,p<5')
    ok = True
    for s in range(0, 4):
        for a in range(0, 8):
            for k in range(0, 4):
                for t in range(3):
                    E = 4 ** (3 ** s * (a + 3 ** k * t)); E0 = 4 ** (3 ** s * a)
                    ok &= d3(E, s + k + 1) == (d3(E0, s + k + 1) + t) % 3 == (d3(Nav(s, a), k) + t) % 3
                    ok &= E % 3 ** (s + k + 1) == E0 % 3 ** (s + k + 1) and c4(E, s + k + 1) == c4(E0, s + k + 1)
                    for i in range(s + k + 1): ok &= d3(E, i) == d3(E0, i)
                    if s >= 1: ok &= past(s, Nav(s, a + 3 ** k * t), k) == past(s, Nav(s, a), k)
                    if s >= 1 and a < 3 ** k: ok &= 1 + past(s, Nav(s, a + 3 ** k * t), k + 1) == E % 3 ** (s + k + 2)
                    C, d = c4(E0, s + k + 1), (d3(Nav(s, a), k) + t) % 3
                    ev = event(C, d)
                    ok &= (ev == 'S') == (d == 2 and C % 3 == 0)
                    ok &= (ev == 'C') == (d != 2 and (C + d) % 3 == 2)
                    ok &= (ev == 'D') == (d == 2 and (C + d) % 3 != 2)
                    # orbit sheets
                    C0 = c4(E0, s + k + 1)
                    evs = [event(C0, (d3(Nav(s, a), k) + tt) % 3) for tt in range(3)]
                    if C0 % 3 == 0: ok &= 'S' in evs and 'C' not in evs and 'D' not in evs
                    else: ok &= 'C' in evs and 'D' in evs and 'S' not in evs
                    t2 = (t + C0) % 3
                    if ev == 'C': ok &= event(C0, (d3(Nav(s, a), k) + t2) % 3) == 'D'
                    t3 = (t + (3 - C0 % 3)) % 3
                    if ev == 'D': ok &= event(C0, (d3(Nav(s, a), k) + t3) % 3) == 'C'
                # cut dual / forcing trit / inverse chart
                for n in range(0, 3 ** k * 3): ok &= d3(Nav(s, n), k) == (d3(Nav(s, n % 3 ** k), k) + n // 3 ** k) % 3
                for t in range(3): ok &= d3(Nav(s, (a + 3 ** k * t) + 3 ** k * ((3 - t) % 3)), k) == d3(Nav(s, a), k)
                for v in range(3):
                    tt = (v + 3 - d3(Nav(s, a), k)) % 3
                    ok &= d3(Nav(s, a + 3 ** k * tt), k) == v and d3(4 ** (3 ** s * (a + 3 ** k * tt)), s + k + 1) == v
    check('PB lift/orbit digit, carry, residue, below, past, event iff, sheets, mirror t->t\', cut dual/inverse/forcing', ok, 's<4,a<8,k<4')

# ------------------------------------------------------------------ PE
def vPE():
    ok = True
    for u in range(0, 60):
        for s in range(1, 5):
            cs = tower_c(s)
            ok &= (u * cs) % 9 == (7 * u) % 9 and W(u, s) == 3 ** (s + 3) * (2 * (u * cs // 9) + 1)
            ok &= dvd(3 ** (s + 3), W(u, s))
            for n in range(0, 4):
                ok &= dvd(3 ** (s + 3 + n), W(u, s)) == dvd(3 ** n, 2 * (u * cs // 9) + 1)
                ok &= dvd(3 ** (s + 3 + n), W(u, s)) == all(d3(u * cs, i + 2) == 1 for i in range(n))
    check('PE head_is_product_residue / witness_row_form / automatic / precision (nat & digit)', ok, 'u<60, s<5, n<4')
    check('PE automatic_floor_sharp', dvd(3 ** 5, W(2, 2)) and not dvd(3 ** 6, W(2, 2)))
    ok = True
    for y in range(0, 3000):
        ok &= dvd(3, 2 * y + 1) == (y % 3 == 1)
        for i in range(4): ok &= d3(y // 3, i) == d3(y, i + 1)
        for n in range(0, 6): ok &= dvd(3 ** n, 2 * y + 1) == all(d3(y, i) == 1 for i in range(n))
        for n in range(0, 4): ok &= dvd(3 ** n, 2 * (y // 9) + 1) == all(d3(y, i + 2) == 1 for i in range(n))
    check('PE three_dvd_two_add_one / digit_div_three / row_factor_precision(_from_two)', ok, 'y<3000')
    ok = True; cnt = 0
    for s in range(1, 5):
        cs = tower_c(s)
        for T in range(0, 3 ** (s + 1)):
            if 4 ** T < 3 ** (s + 1):
                for u in range(0, 4):
                    K = T + 3 ** s * u
                    cnt += 1
                    for k in range(0, s + 1): ok &= d3(4 ** K, s + 1 + k) == d3(4 ** T * u * cs, k)
                    for n in range(0, max(s - 1, 0) + 1):
                        ok &= dvd(3 ** (s + 3 + n), W(4 ** T * u, s)) == all(d3(4 ** K, s + 3 + i) == 1 for i in range(n))
                    if s >= 2:
                        d = d3(4 ** K, s + 3)
                        ok &= d == 2 or (d == 1 and dvd(3 ** (s + 4), W(4 ** T * u, s))) or (d == 0 and not dvd(3 ** (s + 4), W(4 ** T * u, s)))
                        if s >= 3:
                            ok &= (d != 2) == ((4 ** T * u * 16) % 27 < 18)
                            if (4 ** T * u * 16) % 27 >= 18: ok &= d == 2 and not quiet(4 ** K)
                            if (4 ** T * u * 16) % 81 >= 72: ok &= d3(4 ** K, s + 4) == 2
                            ok &= (4 ** T * u * cs) % 27 == (4 ** T * u * 16) % 27
                    if s >= 5: ok &= d == d3(4 ** T * u * cs, 2)
                    # quiet precision exact
                    for n in range(0, max(s - 3, 0) + 1):
                        hq = quietTo(K, s + 3 + n + 1)
                        lhs = dvd(3 ** (s + 3 + n + 1), W(4 ** T * u, s)) and not dvd(3 ** (s + 3 + n + 2), W(4 ** T * u, s))
                        rhs = all(d3(4 ** K, s + 3 + i) == 1 for i in range(n + 1)) and d3(4 ** K, s + 3 + n + 1) == 0
                        ok &= (lhs == rhs) or not hq
    check('PE prefaced_tower_read / witness_law / dichotomy / row kill(s) / pair_read / double row / quiet_precision', ok, f'{cnt} instances, s<5')
    ok = True
    for x in range(0, 2000):
        for r in (0, 5, 17, 18, 26):
            if x % 27 == r % 27: ok &= (d3(x, 2) != 2) == (r < 18)
        for r in (72, 73, 80):
            if x % 81 == r: ok &= d3(x, 2) == 2 and d3(x, 3) == 2
    check('PE row_two_quiet_iff / rows_two_three_of_residue (any x)', ok, 'x<2000')
    ok = True; cnt = 0
    for K in range(0, 40):
        if quietTo(K, 2): ok &= pow(4, K, 27) < 18
    for m in range(0, 40):
        P = 4 + 252 * m + 15876 * comb(m, 2) + 1000188 * comb(m, 3) + 63011844 * comb(m, 4)
        ok &= all(d3(P, p) == d3(4 ** (1 + 3 * m), p) for p in range(9))
        if quietTo(1 + 3 * m, 8): ok &= d3(P, 8) != 2
    check('PE quiet_row_two / quiet_row_eight (quartic chart mod 3^9)', ok, 'K<40, m<40')
    ok = True; inst = 0
    for s in range(0, 5):
        for core in range(1, 60):
            if core % 3:
                K = 3 ** s * core
                if quietTo(K, max(s + 2, 2)):
                    inst += 1
                    ok &= core % 9 == 4 or (s == 0 and core % 9 == 1) or (1 <= s and core % 9 == 7)
    check('PE quiet_dust_family / quiet_exponent_family', ok, f'{inst} instances, s<5, core<60')
    check('PE c_one / dust_rows_exact', tower_c(1) == 7 and all(d3(4 ** (1 + 3 * m), 2 + k) == d3(4 * wtTail(m) * 7, k) for m in range(0, 30) for k in range(0, 6)))
    ok = True
    for m in range(0, 30):
        for n in range(0, 5): ok &= dvd(3 ** (4 + n), W(4 * wtTail(m), 1)) == all(d3(4 ** (1 + 3 * m), 4 + i) == 1 for i in range(n))
    check('PE dust_witness_law', ok, 'm<30,n<5')
    check('PE quiet_does_not_force_precision', quietTo(3 ** 2 * 7, 9) and d3(4 ** 63, 5) == 0 and dvd(3 ** 5, W(7, 2)) and not dvd(3 ** 6, W(7, 2)))

vPA(); vPB(); vPE()
print('SUMMARY', sum(ok for _, ok in RESULTS), 'pass /', sum(not ok for _, ok in RESULTS), 'fail')

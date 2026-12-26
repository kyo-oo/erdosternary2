#!/usr/bin/env python3
"""
KA-01 THEOREM A — SECOND METHOD + SELF-COUNTEREXAMPLE SEARCH.
Second method: the digit d_{t+1}(4 r_j^3) is re-derived by summing the FOUR binomial terms as
separate big integers and extracting the digit, cross-checked against (i) the direct child cube
and (ii) the two-term form parent + linear disturbance. Also: exact vanishing receipts for the
error terms (incl. the t=1 zero-slack edge case), t=0 sharpness counterexample, 3|r no-branching
receipt, j outside {0,1,2}, F0-vs-F1 labelled divergence, sigma-sweep {1,2,4,5,3}.
"""
import time

POW3 = [3 ** k for k in range(40)]

def digit(X, p):
    return (X // POW3[p]) % 3

def quiet_mod(X, t):
    m = X % POW3[t]
    while m:
        if m % 3 == 2:
            return False
        m //= 3
    return True

def v3(X):
    if X == 0:
        return 10 ** 9
    v = 0
    while X % 3 == 0:
        X //= 3
        v += 1
    return v

print("=" * 78)
print("PART 1 — SECOND METHOD: term-by-term big-int digit re-derivation (all nodes, t=1..12)")
counts = {}
for name, f, coef, T3, T4 in [
        ("F1", lambda r: 4 * r ** 3, lambda r: 4 * r * r,
         lambda r, j, t: 4 * r * j * j * POW3[2 * t + 1], lambda j, t: 4 * j ** 3 * POW3[3 * t]),
        ("F0", lambda r: r ** 3, lambda r: r * r,
         lambda r, j, t: r * j * j * POW3[2 * t + 1], lambda j, t: j ** 3 * POW3[3 * t])]:
    c = dict(nodes=0, kids=0, van=0, exact_id=0, twoterm=0, distfree=0)
    level = [1]
    for t in range(1, 12):
        nxt = []
        for r in level:
            fr = f(r)
            D = digit(fr, t + 1)
            for j in range(3):
                ch = r + j * POW3[t]
                fc = f(ch)
                t2 = coef(r) * j * POW3[t + 1]
                t3 = T3(r, j, t)
                t4 = T4(j, t)
                # (i) exact binomial identity as big ints: 4-term sum == direct child cube
                assert fr + t2 + t3 + t4 == fc, ("identity", name, t, r, j)
                # (ii) error terms vanish mod 3^{t+2}  (incl. t=1 zero-slack)
                assert (t3 + t4) % POW3[t + 2] == 0, ("vanish", name, t, r, j)
                c['van'] += 1
                # (iii) digit of 4-term sum == direct digit
                assert digit(fr + t2 + t3 + t4, t + 1) == digit(fc, t + 1)
                c['exact_id'] += 1
                # (iv) two-term digit (parent + linear disturbance) == formula
                assert digit(fr + t2, t + 1) == (D + coef(r) * j) % 3, ("twoterm", name, t, r, j)
                c['twoterm'] += 1
                # (v) error terms do not disturb the two-term digit
                assert digit(fr + t2 + t3 + t4, t + 1) == digit(fr + t2, t + 1)
                c['distfree'] += 1
                c['kids'] += 1
            c['nodes'] += 1
            if digit(fr, t) != 2:
                nxt.extend(r + j * POW3[t] for j in range(3))
        level = nxt
    counts[name] = c
    print(f"[{name}] {c}")
print("PART 1 OK — second method matches on every (node,child); zero failures")

print("=" * 78)
print("PART 2 — t=1 EDGE CASE (zero-slack vanishing receipts, r=1, j=1,2; F1)")
for j in (1, 2):
    t3 = 4 * 1 * j * j * POW3[3]     # 4 r j^2 3^{2t+1}, t=1 -> 3^3
    t4 = 4 * j ** 3 * POW3[3]        # 4 j^3 3^{3t},   t=1 -> 3^3
    print(f"  j={j}: 12r*delta^2 = {t3} = 3^{v3(t3)}*{t3//3**v3(t3)}, 4*delta^3 = {t4} = 3^{v3(t4)}*{t4//3**v3(t4)};"
          f" need mod 3^(t+2)=27: {t3 % 27 == 0 and t4 % 27 == 0}  (valuations exactly 3 = t+2: zero slack)")
assert (2 * 1 + 1 == 3) and (3 * 1 == 3) and (1 + 2 == 3)
print("  exponents: 2t+1 = 3 = t+2 and 3t = 3 = t+2 at t=1 — vanishing holds EXACTLY, no slack")

print("=" * 78)
print("PART 3 — t=0 SHARPNESS counterexample (formula must FAIL at t=0)")
r, t = 1, 0
lhs = digit(4 * (r + 1) ** 3, t + 1)
rhs = (digit(4 * r ** 3, t + 1) + 4 * r * r * 1) % 3
err = (4 * r * 1 * 1 * POW3[2 * t + 1] + 4 * 1 ** 3 * POW3[3 * t])
print(f"  r=1, j=1: direct d_1(4*2^3)=d_1(32)={lhs}; formula gives (D+4r^2 j)={rhs}; match={lhs == rhs}")
print(f"  delta^3 term = 4*1^3*3^0 = 4 (not divisible by 3): error-term valuation {v3(4*1*1*1*1+4*1*1*1)}; "
      f"need 3^(t+2)=9 | error = 8: {8 % 9 == 0}")
assert lhs != rhs, "t=0 should FAIL"
print("  CONFIRMED: t >= 1 is sharp (3t = 0 < t+2 = 2 at t=0; 4*delta^3 = 4*j^3 disturbs digits)")

print("=" * 78)
print("PART 4 — 3|r receipt: no branching (hypothesis 3-!r is necessary for (c))")
r, t = 3, 1
digs = [digit(4 * (r + j * POW3[t]) ** 3, t + 1) for j in range(3)]
print(f"  r=3, t=1: children's digits at column t+1: {digs} (4r^2 = {4*r*r} = {4*r*r%3} mod 3 -> "
      f"coefficient 0 -> digit j-INDEPENDENT, all children share the same digit)")
assert len(set(digs)) == 1
print("  CONFIRMED: 3|r kills the branching (and 4(3k)^3 = 0 mod 27 is the trivial all-zero branch —")
print("  exactly why S1_t/S0_t require 3-!r in their definitions)")

print("=" * 78)
print("PART 5 — j OUTSIDE {0,1,2}: the digit identity is universal in j (F1, sample nodes t=6)")
level = [1]
for t in range(1, 6):
    level = [r + j * POW3[t] for r in level if digit(4 * r ** 3, t) != 2 for j in range(3)]
n_ok = 0
for r in level:
    D = digit(4 * r ** 3, 7)
    for j in range(-3, 7):
        assert digit(4 * (r + j * POW3[6]) ** 3, 7) == (D + 4 * r * r * j) % 3
        n_ok += 1
print(f"  {len(level)} nodes x j in -3..6 ({n_ok} checks): identity holds for ALL integer j, not just {0,1,2}")

print("=" * 78)
print("PART 6 — F0 vs F1: same shape, DIFFERENT labelled trees")
lv = {"F1": [1], "F0": [1]}
prev_eq = True
for t in range(1, 9):
    for nm, g in (("F1", lambda x: 4 * x ** 3), ("F0", lambda x: x ** 3)):
        lv[nm] = [r + j * POW3[t] for r in lv[nm] if digit(g(r), t) != 2 for j in range(3)]
    same = set(lv["F1"]) == set(lv["F0"])
    print(f"  level {t+1}: |S1|={len(lv['F1'])} |S0|={len(lv['F0'])}  S1_t == S0_t as sets: {same}")
    if prev_eq and not same:
        d1 = sorted(set(lv["F1"]) - set(lv["F0"]))
        d0 = sorted(set(lv["F0"]) - set(lv["F1"]))
        w = d1[0]
        print(f"  FIRST DIVERGENCE at level {t+1}: S1\\S0 = {d1}, S0\\S1 = {d0}")
        print(f"  e.g. r={w}: r^3 mod 3^{t+1} = {w**3 % POW3[t+1]} (has digit 2 -> F0-doomed), "
              f"4r^3 mod 3^{t+1} = {4*w**3 % POW3[t+1]} (quiet -> F1-fertile)")
    prev_eq = same
print("  receipt: identical SHAPE (both 3*2^{t-2}, both binary fertile trees) but different LABELS from level 4 on")

print("=" * 78)
print("PART 7 — sigma-sweep: mechanism = UNIT coefficient sigma*r^2 mod 3 (f_sigma(r)=sigma*r^3)")
# 3-!sigma: unique root rho = sigma^{-1} mod 3; Theorem A verbatim (exactly-one-kill + count law)
# PROVIDED the root is fertile (d_1(sigma*rho^3) != 2); else the tree is STILLBORN (|S|=0 from level 2).
# sigma = 0 mod 3: disturbance term vanishes at column t+1 -> NO branching there (all-or-nothing only);
# for sigma=3 the tree is the F0 tree shifted one ternary digit (sigma*r^3 = 3*r^3 prepends digit 0).
for sigma in (1, 2, 4, 5, 7, 8, 3):
    f = lambda r, s=sigma: s * r ** 3
    level = [r for r in range(3) if r % 3 != 0 and quiet_mod(f(r), 1)]
    if sigma % 3 != 0:
        root = pow(sigma, -1, 3)
        assert level == [root], (sigma, level)
        rootfert = digit(f(root), 1) != 2
        kill_ok = True
        for t in range(1, 11):
            nxt = []
            for r in level:
                digs = [digit(f(r + j * POW3[t]), t + 1) for j in range(3)]
                if sum(1 for d in digs if d == 2) != 1:
                    kill_ok = False
                assert (f(r) + (sigma * r * r) * digs.index(2) * POW3[t + 1] - f(r + digs.index(2) * POW3[t])) % POW3[t + 2] == 0
                if digit(f(r), t) != 2:
                    nxt.extend(r + j * POW3[t] for j in range(3))
            level = nxt
            if not rootfert:
                assert level == [], (sigma, t, level)
        print(f"  sigma={sigma}: root rho={root} (sigma*rho^3={f(root)}={'fertile' if rootfert else 'DOOMED'}), "
              f"exactly-one-kill at every node t<=10: {kill_ok}, "
              + (f"|S_sigma,t|=0 for t>=2 (STILLBORN)" if not rootfert else
                 f"|S_sigma,11|={len(level)} (law 3*2^9={3*2**9}: {len(level)==3*2**9})"))
    else:
        # sigma = 3: quiet(3r^3, t) <=> quiet(r^3, t-1)  (digit shift) — no branching at column t+1
        for t in range(1, 11):
            for r in level:
                digs = [digit(f(r + j * POW3[t]), t + 1) for j in range(3)]
                assert len(set(digs)) == 1, ("sigma=3 branch", t, r, digs)   # NO j-dependence
            level = [c for r in level for c in (r + j * POW3[t] for j in range(3))
                     if quiet_mod(f(c), t + 1)]
            exp = 3 if t == 1 else 9 * 2 ** (t - 2)   # |S_3,t+1| = 3|S0_t| = 9*2^{t-2} (t>=2)
            assert len(level) == exp, (t + 1, len(level), exp)
        print(f"  sigma=3 (0 mod 3): NO j-dependence at column t+1 anywhere (all-or-nothing only); "
              f"tree = 3-fold digit-shifted F0 copy (3r^3 = 3*r^3); "
              f"|S_3,11| = {len(level)} = 9*2^8 = {9*2**8}: {len(level)==9*2**8}")
print("  CONCLUSION: unit coefficient (3-!sigma) + fertile root => Theorem A verbatim;")
print("  sigma=0 mod 3 => branching law degrades (kill test shifts one column).")
print("=" * 78)
print("ALL SECOND-METHOD + COUNTEREXAMPLE RECEIPTS COLLECTED")

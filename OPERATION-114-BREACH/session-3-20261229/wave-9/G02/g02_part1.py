"""G02 part 1: elementary content of the repository's definitions (Division G charter audit).
All exact integer arithmetic.  Run: python3 -I g02_part1.py
Every check prints PASS/FAIL counts; the summary line is what goes into the report.
"""
import sys

def d3(x, p):
    return (x // 3 ** p) % 3

def carry(R, p):
    """monolith gstCarry R p = (4 * (R % 3^p)) / 3^p"""
    return (4 * (R % 3 ** p)) // 3 ** p

# ---------------------------------------------------------------- 1. the five-rotation law (monolith gstLocalRotateS)
def rot(C, d):
    s = C + 4 * d
    return (s // 3, s % 3)

cells = [(C, d) for C in range(4) for d in range(3)]
ok5 = ok_fixed = ok_cycles = 0
cycle_lengths = {}
for cell in cells:
    x = cell
    for _ in range(5):
        x = rot(*x)
    ok5 += (x == cell)
    # minimal period
    x, per = cell, 0
    while True:
        x = rot(*x); per += 1
        if x == cell:
            break
    cycle_lengths[cell] = per
    ok_fixed += (per == 1 or per == 5)
print("five-rotation law: 5 iterations = id on %d/12 cells; fixed points %d; periods %s"
      % (ok5, sum(1 for v in cycle_lengths.values() if v == 1), sorted(set(cycle_lengths.values()))))

# ---------------------------------------------------------------- 2. the dual (cardinal) rotation: x3 in base 2
def rot3(C, d):
    s = C + 3 * d
    return (s // 2, s % 2)

cells2 = [(C, d) for C in range(3) for d in range(2)]
per2 = {}
for cell in cells2:
    x, per = cell, 0
    while True:
        x = rot3(*x); per += 1
        if x == cell:
            break
    per2[cell] = per
half = {cell: (lambda y: (rot3(*rot3(*y)) if False else rot3(*rot3(*cell))))(cell) for cell in cells2}
print("dual rotation (x3, base 2): periods %s; half-turn image %s"
      % (sorted(set(per2.values())), sorted((c, half[c]) for c in cells2)))

# ---------------------------------------------------------------- 3. the exact carry law of x4 in base 3 (GST Duality)
# C_0 = 0; out_p = (d_p + C_p) mod 3 ; C_{p+1} = (C_p + 4 d_p) // 3   [monolith gstCarry_forward_exact_all]
def digits4(R, n):
    out, C = [], 0
    for p in range(n):
        dp = d3(R, p)
        out.append((dp + C) % 3)
        C = (C + 4 * dp) // 3
    return out

ok = tot = ok_carry = ok_carrydef = 0
cells_outcome = {}
for R in list(range(0, 4000)) + [4 ** k for k in range(1, 40)] + [3 ** k for k in range(1, 12)]:
    n = 40
    out = digits4(R, n)
    real = [d3(4 * R, p) for p in range(n)]
    ok += (out == real); tot += 1
    # carry definition agrees with the forward recursion, and C_p = carry(R,p)
    C = 0
    for p in range(n):
        ok_carrydef += (C == carry(R, p))
        C = (C + 4 * d3(R, p)) // 3
print("carry law d_p(4R) = (d_p(R)+C_p) mod 3, C_{p+1} = floor((C_p+4 d_p)/3): %d/%d numbers (40 columns each)" % (ok, tot))
print("forward recursion reproduces gstCarry definition: %d/%d columns" % (ok_carrydef, tot * 40))

# complete classification of cells (C,d) -> output digit
create, survive, destroy = [], [], []
for C in range(4):
    for d in range(3):
        o = (d + C) % 3
        if o == 2:
            (survive if d == 2 else create).append((C, d))
        elif d == 2:
            destroy.append((C, d))
print("output digit 2 at a column: SURVIVE cells (carry,digit) %s ; CREATE cells %s" % (survive, create))
print("a digit 2 is DESTROYED exactly at cells %s" % destroy)
# monolith gst_duality hypotheses: carry 0 at a 2, or carry 1 at a 2 with next digit 2
# counterexample to necessity: R = 16 (h_creation fails, 4R has a 2)
R = 16
h_creation = any(d3(R, p) == 2 and (carry(R, p) == 0 or (carry(R, p) == 1 and d3(R, p + 1) == 2)) for p in range(1, 20))
print("R=16: h_creation holds? %s ; 4R=64 has a digit 2? %s ; 64 in base 3 = %s"
      % (h_creation, any(d3(64, p) == 2 for p in range(10)),
         ''.join(str(d3(64, p)) for p in range(9, -1, -1)).lstrip('0')))
# how often does h_creation fail for R = 4^k although 4R has a digit 2?
fail = 0; fails = []
for k in range(1, 400):
    R = 4 ** k
    hc = any(d3(R, p) == 2 and (carry(R, p) == 0 or (carry(R, p) == 1 and d3(R, p + 1) == 2)) for p in range(1, 400))
    if not hc:
        fail += 1; fails.append(k)
print("k in 1..399 with h_creation(4^k) FALSE: %d ; least such k: %s" % (fail, fails[:6]))
# the monolith's two regeneration lemmas
okn = okp = 0
for R in range(0, 3000):
    for p in range(0, 8):
        if carry(R, p) == 0 and d3(R, p) == 2:
            okn += (carry(R, p + 1) == 2)
        if carry(R, p) == 3 and d3(R, p) == 2:
            okp += (carry(R, p + 1) == 3)
print("gst_null_two_regenerates (carry0,digit2 -> next carry 2): %d cases, all hold? %s" % (okn, okn == sum(1 for R in range(3000) for p in range(8) if carry(R, p) == 0 and d3(R, p) == 2)))
print("gst_plus_two_propagates (carry3,digit2 -> next carry 3): %d cases, all hold? %s" % (okp, okp == sum(1 for R in range(3000) for p in range(8) if carry(R, p) == 3 and d3(R, p) == 2)))

# ---------------------------------------------------------------- 4. Infinite-Paradox energy identity and the c_stable pair
ok = 0
for t in range(0, 6):
    for T in range(0, 200):
        for j in range(0, 7):
            E = 1 + 3 ** (t + 1 + j) * (T // 3 ** j) + 3 ** (t + 1) * (T % 3 ** j)
            ok += (E == 1 + 3 ** (t + 1) * T)
print("gstInfiniteParadoxEnergy t T j = 1 + 3^(t+1) T: %d/%d cases" % (ok, 6 * 200 * 7))
# c_stable k := c (k+1) % 3^k  with c j = Q_{j-1}(1) = (4^(3^(j-1))-1)/3^j for j >= 1  (monolith l.255, l.1213)
def c_stable(k):
    return ((4 ** (3 ** k) - 1) // 3 ** (k + 1)) % 3 ** k
print("c_stable k %% 9 == 7 (= 21_3) for k=2..12: %s" % all(c_stable(k) % 9 == 7 for k in range(2, 13)))
# the cells through which the 2 is produced in 4R = 4^(k+1) when h_creation(4^k) fails
for k in (2, 7, 9):
    R = 4 ** k
    first = min(p for p in range(1, 400) if d3(4 * R, p) == 2)
    print("k=%d: h_creation false; first 2 of 4^(k+1) at column %d via cell (carry,digit)=%s of 4^k"
          % (k, first, (carry(R, first), d3(R, first))))

# ---------------------------------------------------------------- 5. three worlds and mul/div transport
ok = 0
for j in range(0, 30):
    ok += (6 ** j == 2 ** j * 3 ** j)
print("6^j = 2^j 3^j, j<30: %d/30" % ok)
ok = 0
for K in range(1, 25):
    ok += (5 * sum(6 ** j for j in range(K)) == 6 ** K - 1)
    ok += (5 * sum(6 ** j for j in range(K - 1)) + 4 * 6 ** (K - 1) == 5 * 6 ** (K - 1) - 1)
print("5*sum_{j<K}6^j = 6^K - 1 and path-code identity, K=1..24: %d/48" % ok)
ok = 0
for t in range(0, 5):
    for n in range(0, 60):
        for K in range(0, 6):
            ok += (4 ** (3 ** t * (n % 3 ** K)) * 4 ** (3 ** (t + K) * (n // 3 ** K)) == 4 ** (3 ** t * n))
print("gst_origin_prefix_remaining_U_conservationS: %d/%d cases" % (ok, 5 * 60 * 6))

#!/usr/bin/env python3
# KC-05 Phase A — build the F1 survivor tree S1_t (t = 2..22) from scratch,
# verify |S1_t| = 3*2^(t-2) (banked LAW) and the Theorem-A child-death mechanism,
# save the levels needed as prefilters.
#
# S1_t := { r in [0,3^t) : 3 !| r, 4r^3 quiet mod 3^t }.
# Recursion (Theorem A): children of r in S1_{t-1} are r + j*3^(t-1) (j=0,1,2);
# digit_{t-1}(4*child^3) = digit_{t-1}(4*r^3) (j-independent, all-or-nothing),
# and among a surviving triple the NEXT digit obeys digit_t(4(r+jP)^3) = (D + j) mod 3
# with D = digit_t(4 r^3), since 4r^2 = 1 mod 3 for 3-free r — exactly one child of
# each triple is infertile forever after.
import time, pickle
from array import array

WORK = "/home/z/breach-reports/K-work/KC-05/"
TMAX = 22
t0 = time.time()

def qmod(x, t):
    x %= 3 ** t
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

# ---- level 2 by brute force over residues mod 9 (independent of any assumption)
S2 = [r for r in range(9) if r % 3 != 0 and qmod(4 * r ** 3, 2)]
assert S2 == [1, 4, 7], S2
print("S1_2 =", S2, "(|S1_2| = 3 = 3*2^0 OK; brief: mod-9 survivors {1,4,7})")

S = {2: array('q', S2)}
TA_CHECK_MAX = 14          # verify Theorem-A formula on every triple up to this level
mech = []
for t in range(3, TMAX + 1):
    prev = S[t - 1]
    P = 3 ** (t - 1)
    new = array('q')
    childless = 0
    for r in prev:
        v = 4 * r * r * r
        if (v // P) % 3 <= 1:            # j-independent death digit of the brood
            new.append(r); new.append(r + P); new.append(r + 2 * P)
        else:
            childless += 1
    n = len(new)
    # banked count law |S1_t| = 3*2^(t-2)
    assert n == 3 * 2 ** (t - 2), (t, n)
    # Theorem A mechanism: exactly 1/3 of S1_{t-1} is childless (one child per triple)
    assert childless * 3 == len(prev), (t, childless, len(prev))
    # Theorem A formula, digit-for-digit on every triple (levels <= 14)
    if t <= TA_CHECK_MAX:
        Pt = 3 ** t
        for i in range(0, n, 3):
            p = new[i]                     # j = 0 child == parent residue
            D = (4 * p * p * p // Pt) % 3
            for j in range(3):
                c = p + j * P
                d = (4 * c * c * c // Pt) % 3
                assert d == (D + j) % 3, (t, p, j, d, D)
    S[t] = new
    mech.append((t, len(prev), childless, n))

# spot-check level 3 against the brief (mod-27 survivors {1,10,19} U {4,13,22})
assert sorted(S[3]) == [1, 4, 10, 13, 19, 22], sorted(S[3])
print("S1_3 =", sorted(S[3]), "(matches brief section 4)")

for t, prev, ch, n in mech:
    print(f"level {t:2d}: |S1_{t-1}|={prev:8d} childless={ch:7d} (=/3) |S1_t|={n:8d} == 3*2^{t-2}")
print("levels 2..%d built; |S1_22| = %d = 3*2^20 OK" % (TMAX, len(S[TMAX])))

with open(WORK + "S1_levels.pkl", "wb") as f:
    pickle.dump({t: S[t] for t in (2, 3, 8, 10, 14, 16, 20, 22)}, f)
print("saved prefilter levels 2,3,8,10,14,16,20,22 -> S1_levels.pkl")
print("elapsed %.1f s" % (time.time() - t0))

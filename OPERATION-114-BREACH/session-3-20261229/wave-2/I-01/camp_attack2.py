"""I-01: Theorem K density bracket, exact recomputation; ND density; exact tail bound with integer arithmetic only."""
import sys, time
from fractions import Fraction
import numpy as np
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-01")
from lib import *

S = 7
PER = P3[2 * S + 1]
U = ustar_log(S + 2)
t0 = time.time()
killed = np.zeros(PER, dtype=bool)
for s in range(1, S + 1):
    m = P3[2 * s + 1]
    ks = np.zeros(m, dtype=bool)
    mod = P3[s + 1]
    Um = U % mod
    for a in range(0, amax(s) + 1):
        fa = pow(4, a, mod)
        for r in range(mod):
            if r % 3 == 0:
                continue
            c = fa * r % mod * Um % mod
            bad = False
            x = c
            for _ in range(s + 1):
                if x % 3 == 2:
                    bad = True; break
                x //= 3
            if bad:
                ks[a + P3[s] * r] = True          # K = a + 3^s j_s, j_s = r mod 3^(s+1)
    killed |= np.tile(ks, PER // m)
    print("s=%d: killed-via-s residues mod 3^(2s+1): %d  (= %.6f)" % (s, ks.sum(), ks.sum() / m), flush=True)
d7 = Fraction(int(killed.sum()), PER)
print("delta_7 = %d/%d = %s" % (killed.sum(), PER, float(d7)))
print("report: 8187362/14348907 -> equal: %s" % (Fraction(8187362, 14348907) == d7))
print("delta_7 rounded to 6 dp: %.6f ; is delta_7 >= 0.570591 exactly? %s ; >= 0.5706 ? %s" % (float(d7), d7 >= Fraction(570591, 10 ** 6), d7 >= Fraction(5706, 10 ** 4)))
print("(%.1fs)" % (time.time() - t0))

# delta_6 as well
S6 = 6; PER6 = P3[13]
killed6 = np.zeros(PER6, dtype=bool)
for s in range(1, S6 + 1):
    m = P3[2 * s + 1]
    ks = np.zeros(m, dtype=bool); mod = P3[s + 1]; Um = U % mod
    for a in range(0, amax(s) + 1):
        fa = pow(4, a, mod)
        for r in range(mod):
            if r % 3 == 0: continue
            x = fa * r % mod * Um % mod; bad = False
            for _ in range(s + 1):
                if x % 3 == 2: bad = True; break
                x //= 3
            if bad: ks[a + P3[s] * r] = True
    killed6 |= np.tile(ks, PER6 // m)
print("delta_6 = %d/%d ; report 907348/1594323 equal: %s" % (killed6.sum(), PER6, Fraction(int(killed6.sum()), PER6) == Fraction(907348, 1594323)))

print("=== exact tail bound  delta - delta_7 <= sum_(s>7) 2(A(s)+1)/3^(s+1)   (A(s)+1 <= (s+1) log_4 3 + 1) ===")
# rigorous: 4^7924 < 3^10000 < 4^7925  <=>  0.7924 < log_4 3 < 0.7925
lo_ok = 4 ** 7924 < 3 ** 10000
hi_ok = 3 ** 10000 < 4 ** 7925
print("0.7924 < log_4 3 < 0.7925 verified by integer comparison:", lo_ok, hi_ok)
tail = Fraction(0)
for s in range(8, 400):
    bound_A1 = Fraction(7925 * (s + 1) + 10000, 10000)       # A(s)+1 < this
    tail += 2 * bound_A1 / P3[s + 1]
rest = Fraction(2, 1) * Fraction(7925, 10000) / P3[400] * 3     # crude bound for s>400: (s+1)/3^(s+1) decreasing for s>=1 ... (s+1)/3^(s+1) <= 2/3^2 ... use geometric ratio 1/3 with growing numerator: (s+2)/(s+1) <= 402/401
# make it simple and safe: for s>400, (s+1) <= (s+1), sum (s+1)/3^(s+1) <= 402 * sum 3^-(s+1) * (401/402)^... -> just bound (s+1) <= 2^((s-400)/2+1)*401 ? skip: bound numerically generous
tail += Fraction(2) * Fraction(7925, 10000) * Fraction(401, 1) / P3[401] * 2 + Fraction(2, P3[401])
print("tail bound (exact fraction, float): %.9f   report script tail 0.001867 (= sum (A+1)/3^s, 1.5x looser)" % float(tail))
print("rigorous bracket: [%.9f, %.9f]" % (float(d7), float(d7 + tail)))
print("report bracket [0.570591, 0.572458] contains ours:", d7 >= Fraction(570591, 10 ** 6) and d7 + tail <= Fraction(572458, 10 ** 6) + Fraction(1, 10 ** 9))

print("=== ND (no decomposition) density on residues mod 3^15, exact ===")
m15 = P3[15]
k = np.arange(m15, dtype=np.int64)
has = np.zeros(m15, dtype=bool)
for s in range(1, 16):
    a = k % P3[s]
    dig = (k // P3[s]) % 3
    has |= (dig != 0) & (a <= amax(s))
nd = ~has
print("ND residues (K>=3): %d / %d = %.7f ; all are 2 mod 3: %s ; ND among K in {0,1,2}: %s" % ((nd & (k >= 3)).sum(), m15 - 3, (nd & (k >= 3)).sum() / (m15 - 3), bool(((k % 3 == 2) | has | (k < 3))[k >= 3].all()), [int(x) for x in k[nd & (k < 3)]]))
print("series 2/9 - 3^-6 - 3^-10 - 3^-17 - ... = %.7f" % (2 / 9 - 3 ** -6 - 3 ** -10 - 3 ** -17))
# maximal classes: a = 2 mod 3, s(a) = least s with a <= A(s); a class is new iff a mod 3^s' > A(s') for the s' of earlier classes
new = []
for a in range(2, 400, 3):
    s = next(s for s in range(1, 700) if amax(s) >= a)
    if all(a % P3[s2] > amax(s2) for (a2, s2) in new):
        new.append((a, s))
print("maximal classes (a, s) with s <= 25:", [(a, s) for (a, s) in new if s <= 25])
dens = Fraction(1, 3) - sum(Fraction(1, P3[s]) for (a, s) in new if s <= 15)
print("ND density from classes with s<=15: %.9f (matches residue count mod 3^15: %s)" % (float(dens), abs(float(dens) - (nd & (k >= 3)).sum() / m15) < 1e-7))

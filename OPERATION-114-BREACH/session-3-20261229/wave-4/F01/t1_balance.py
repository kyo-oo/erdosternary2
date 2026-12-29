"""Task 1: machine check of the vertical balance  C_p + 4^h d_p(Y) = d_p(4^h Y) + 3 C_{p+1},
with C_p := floor(4^h (Y mod 3^p) / 3^p), against the DIRECT definition (no automaton involved)."""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f01lib import carry_C, digits_low, mul_history

random.seed(114)
checks = 0
fails = 0
maxh = 6
sample = [0, 1, 2, 3, 4, 5, 6, 7, 13, 16, 63, 64, 121, 255, 256, 257, 1000, 3**20, 3**20 - 1, 3**20 + 1]
sample += [4**K for K in range(0, 41)]
sample += [random.randrange(0, 3**40) for _ in range(300)]
sample += [sum(random.randrange(2) * 3**i for i in range(40)) for _ in range(200)]   # quiet random
hs = list(range(0, maxh + 1))
for h in hs:
    n = 4**h
    for Y in sample:
        # columns 0 .. (#digits of n*Y) + 3  (beyond the top both sides are 0; still a valid check)
        top = len(digits_low(n * Y)) + 3
        for p in range(0, top):
            Cp = carry_C(n, Y, p)
            Cn = carry_C(n, Y, p + 1)
            lhs = Cp + n * ((Y // 3**p) % 3)
            rhs = ((n * Y) // 3**p) % 3 + 3 * Cn
            checks += 1
            if lhs != rhs:
                fails += 1
                if fails < 10:
                    print("FAIL", h, Y, p, Cp, Cn, lhs, rhs)
# also check that the direct-definition carry is exactly the sequential automaton carry
seq_checks = 0
seq_fails = 0
for h in hs:
    n = 4**h
    for Y in sample[:300]:
        rows = mul_history(n, Y)
        for (p, C, d, e, Cn) in rows:
            seq_checks += 1
            if C != carry_C(n, Y, p) or Cn != carry_C(n, Y, p + 1) or e != ((n * Y) // 3**p) % 3 or d != (Y // 3**p) % 3:
                seq_fails += 1
print("vertical balance identity: checks", checks, "fails", fails, "h in", hs, "Y sample size", len(sample))
print("automaton carry == direct carry C_p: checks", seq_checks, "fails", seq_fails)
print("RESULT:", "PASS" if fails == 0 and seq_fails == 0 else "FAIL")

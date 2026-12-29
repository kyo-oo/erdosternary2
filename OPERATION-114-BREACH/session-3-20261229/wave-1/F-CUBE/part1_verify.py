"""Part 1 verification: carry recurrence and digit-sum identity.
Range: all Y in [0, 1500] (labelled), all eps in {0,1,2}; plus all Y = 4^m, m in [0, 40].
Identity checks:
 (R) z_n + 3*kappa_{n+1} = 4^eps*c_n + kappa_n for every n, kappa_0 = 0, z_n in {0,1,2}
 (Z) Z = sum z_n 3^n equals 4^eps * Y^3 exactly (independent big-int computation)
 (S) sigma(Z) = 4^eps*sigma(Y)^3 - 2*sum_n kappa_n
"""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE")
from engine import digits, from_digits, carry_recurrence, sigma, quiet, first2

R_OK = Z_OK = S_OK = 0
TOTAL = 0
FAIL = []
for Y in range(0, 1501):
    for eps in (0, 1, 2):
        TOTAL += 1
        c, z, kap = carry_recurrence(Y, eps)
        # (Z) reconstruct integer and compare to direct computation
        Zrec = from_digits(z)
        Zdir = (4 ** eps) * Y ** 3
        if Zrec == Zdir:
            Z_OK += 1
        else:
            FAIL.append(("Z", Y, eps))
        # (R) recurrence checked digit by digit using the returned arrays
        mult = 4 ** eps
        okR = kap[0] == 0
        for n in range(len(z)):
            if n < len(c):
                t = mult * c[n] + kap[n]
            else:
                t = kap[n]
            if z[n] + 3 * kap[n + 1] != t:
                okR = False
        if okR and all(0 <= d <= 2 for d in z):
            R_OK += 1
        else:
            FAIL.append(("R", Y, eps))
        # (S) digit-sum identity
        if sigma(Zdir) == mult * sigma(Y) ** 3 - 2 * sum(kap):
            S_OK += 1
        else:
            FAIL.append(("S", Y, eps))
print(f"Range Y in [0,1500], eps in {{0,1,2}}: total={TOTAL} R_ok={R_OK} Z_ok={Z_OK} S_ok={S_OK} fails={len(FAIL)}")

# powers of 4
R4 = Z4 = S4 = 0
T4 = 0
for m in range(0, 41):
    Y = 4 ** m
    for eps in (0, 1, 2):
        T4 += 1
        c, z, kap = carry_recurrence(Y, eps)
        Zdir = (4 ** eps) * Y ** 3
        if from_digits(z) == Zdir:
            Z4 += 1
        mult = 4 ** eps
        okR = kap[0] == 0
        for n in range(len(z)):
            t = mult * c[n] + kap[n] if n < len(c) else kap[n]
            if z[n] + 3 * kap[n + 1] != t:
                okR = False
        if okR:
            R4 += 1
        if sigma(Zdir) == mult * sigma(Y) ** 3 - 2 * sum(kap):
            S4 += 1
print(f"Y = 4^m, m in [0,40], eps in {{0,1,2}}: total={T4} R_ok={R4} Z_ok={Z4} S_ok={S4}")

# Table: Y = 4^m, first2(Y), first2(Y^3), first2(4*Y^3), sigma values, sum kappa
print("\nm  Y=4^m  first2(Y)  sigma(Y)  first2(Y^3)  first2(4Y^3)  sumkap(Y^3)  sumkap(4Y^3)")
for m in range(0, 16):
    Y = 4 ** m
    _, _, k0 = carry_recurrence(Y, 0)
    _, _, k1 = carry_recurrence(Y, 1)
    print(f"{m:2d}  {Y:<12d} {str(first2(Y)):>6s} {sigma(Y):>6d} {str(first2(Y**3)):>10s} {str(first2(4*Y**3)):>10s} {sum(k0):>10d} {sum(k1):>10d}")

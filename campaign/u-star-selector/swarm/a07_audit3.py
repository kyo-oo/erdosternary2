#!/usr/bin/env python3
# A07 part 3 — close the gap: FULL exhaustive dichotomy check s=8..10
# (every core c=1 mod 3 mod 3^(s+2), window rows s+1..2s+1 + sheet row 2s+2).
import random
def tpow(n): return 3**n
def lte_coeff(a, L):
    M = tpow(a+1+L); v = (pow(4, tpow(a), M)-1) % M
    return (v // tpow(a+1)) % tpow(L)
def Lam(L): return lte_coeff(L-1, L)
def trit(x, j): return (x % tpow(j+1)) // tpow(j)
def digit3(x, p): return (x % tpow(p+1)) // tpow(p)

for s in (8, 9, 10):
    L = s+2; M = tpow(L); lam = Lam(L)
    bad = n = surv = 0
    for c in range(1, M, 3):
        n += 1
        N = pow(4, tpow(s)*c, tpow(2*s+3))
        clean = True
        for k in range(s+1):
            if (digit3(N, s+1+k) == 2) != (trit(lam*c, k) == 2): bad += 1
            if digit3(N, s+1+k) == 2: clean = False
        if (digit3(N, 2*s+2) == 2) != (trit(lam*c, s+1) == 0): bad += 1
        if digit3(N, 2*s+2) == 2: clean = False
        if clean: surv += 1
    print(f"s={s}: cores={n}  mismatches={bad}  survivors={surv} (2^(s+1)={2**(s+1)})"
          f"  -> {'OK' if bad==0 and surv==2**(s+1) else '***FAIL***'}")

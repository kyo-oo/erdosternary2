#!/usr/bin/env python3
# KG-11 follow-up: pin the unit-lag correlation growth (+1 vs -1 vs +-2, +-3)
# and the v3(h)>=1 family; connect to the repunit carry machine R_{e+1}=4R_e+1.

import math

def quiet_mod(e, D):
    M = 3 ** D
    x = pow(4, e, M)
    for p in range(D):
        if (x // 3 ** p) % 3 == 2:
            return False
    return True

def digits3(X):
    d = []
    while X:
        d.append(X % 3)
        X //= 3
    return d

def quiet(X):
    return all(t <= 1 for t in digits3(X))

print("lag-family correlation table (full periods), rho = P(both)/P_ind:")
print(f"{'D':>3} {'m':>3} {'p':>9} {'nb(+1)':>7} {'rho(+1)':>8} {'rho(-1)':>8} "
      f"{'rho(+2)':>8} {'rho(-2)':>8} {'rho(+3)':>8} {'rho(-3)':>8} {'rho(+3)/1.5':>11}")
prev = None
for D in range(6, 11):
    per = 3 ** (D - 1)
    m = D - 1
    p = 2 ** m / per
    ind = p * p
    q = [quiet_mod(e, D) for e in range(per)]
    def nb(h):
        return sum(1 for e in range(per) if q[e] and q[(e + h) % per])
    rho = lambda h: (nb(h) / per) / ind
    if prev:
        print(f"    growth rho(+1): {rho(1)/prev:.4f}   (sqrt(3/2)={math.sqrt(1.5):.4f})")
    prev = rho(1)
    print(f"{D:>3} {m:>3} {p:>9.5f} {nb(1):>7} {rho(1):>8.4f} {rho(-1):>8.4f} "
          f"{rho(2):>8.4f} {rho(-2):>8.4f} {rho(3):>8.4f} {rho(-3):>8.4f} {rho(3)/1.5:>11.4f}")

print("\nv3(h)>=1 family at D=9 (m=8): rho(h)/(3/2)^v3(h):")
D = 9
per = 3 ** (D - 1)
p = 2 ** (D - 1) / per
ind = p * p
q = [quiet_mod(e, D) for e in range(per)]
def nbD(h):
    return sum(1 for e in range(per) if q[e] and q[(e + h) % per])
for h in [3, 6, 12, 9, 18, 36, 27, 54, 81, 162]:
    k = 0
    hh = h
    while hh % 3 == 0:
        k += 1
        hh //= 3
    r = (nbD(h) / per) / ind
    print(f"  h={h:>3} v3={k}: rho={r:.4f}  rho/(3/2)^{k}={r/1.5**k:.4f}")

# repunit carry machine receipt: R_{e+1} = 4 R_e + 1 exactly
R = 0
for e in range(500):
    assert (4 ** (e + 1) - 1) // 3 == 4 * R + 1
    R = 4 * R + 1
print("\nrepunit carry machine R_{e+1} = 4*R_e + 1 verified exactly for e < 500: PASS")
print("quiet(R_e) = quiet(4^e) conjugacy spot table (e in {0,1,2,3,4,5,13}):")
for e in [0, 1, 2, 3, 4, 5, 13]:
    Re = (4 ** e - 1) // 3
    print(f"  R_{e:>2} = {Re:>9}  quiet={quiet(Re)}   (quiet(4^{e}) = {quiet(4**e)})")

# the deepest honest structural point: the (+1)-lag carry machine at the SPAN
# level is the cascade law (KD-08) in disguise: for e and e+1 BOTH quiet we need
# R_e quiet AND 4R_e+1 quiet. Count exact pairs, e < 3000, incremental bigint:
cnt_both = 0
cnt_e = 0
pairs = []
X = 1            # 4^0
qprev = True     # quiet(4^0)
for e in range(0, 3000):
    qe = qprev
    X *= 4
    d, Y, qcur = [], X, True
    while Y:
        if Y % 3 == 2:
            qcur = False
            break
        Y //= 3
    if qe:
        cnt_e += 1
        if qcur:
            cnt_both += 1
            pairs.append(e)
    qprev = qcur
print(f"\nfull-quiet consecutive pairs (e, e+1) both 4-power-quiet for e < 3000: {cnt_both}"
      f" at e = {pairs} (quiet e's: {cnt_e})")
print("KG11_DEP2: DONE")

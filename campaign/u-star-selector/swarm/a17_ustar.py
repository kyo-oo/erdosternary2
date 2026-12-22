#!/usr/bin/env python3
# A17 — SOCKET CORE: u* = log(4)/3 verified to 200 digits, FOUR independent methods.
# (1) LTE cube-lift recursion = Lean lteCoeff (GSTCanonicalTailLTE.lean)
# (2) repeated cubing 4^(3^L) mod 3^(2D)
# (3) log series log(1+3)/3
# (4) Hensel/Newton on exp3(3x) = 4
# + v = u*^-1 digits (the IFS offset), w = -1/(2u*) (mirror-exclusivity witness).
import sys
sys.setrecursionlimit(10000)

D = 200
M3 = 3**D

def digits3(x, n):
    ds = []
    for _ in range(n):
        ds.append(x % 3); x //= 3
    return ds

def v3(n):
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v

# ---------- Method 1: LTE cube-lift recursion (exact Lean lteCoeff, mod 3^D) ----------
def ustar_lte(D):
    M = 3**D; c = 1
    for r in range(D-1):                       # lteCoeff(r+1) = c + 3^(r+1)c^2 + 3^(2r+1)c^3
        c = (c + 3**(r+1)*c*c + 3**(2*r+1)*c*c*c) % M
    return c                                   # = lteCoeff(D-1) mod 3^D = u* mod 3^D

# ---------- Method 2: repeated cubing ----------
def ustar_cube(D):
    L = D-1; Mod = 3**(2*D)
    x = 4
    for _ in range(L): x = pow(x, 3, Mod)
    assert (x-1) % 3**(L+1) == 0
    return ((x-1)//3**(L+1)) % 3**D

# ---------- Method 3: log series ----------
def ustar_log(D):
    M = 3**D; s = 0; i = 1
    while True:
        vi = 0; ii = i
        while ii % 3 == 0: ii //= 3; vi += 1
        if i-1-vi >= D: break
        term = pow(3, i-1-vi, M) * pow(ii, -1, M) % M
        if i % 2 == 0: term = (-term) % M
        s = (s+term) % M; i += 1
    return s

# ---------- Method 4: Hensel/Newton on exp3(3x) = 4 ----------
def exp3(y, N):
    # y in 3*Z_3 (given mod 3^N, y%3==0), return exp3(y) mod 3^N
    Mod = 3**N
    assert y % 3 == 0
    u = (y//3) % Mod
    total = 1 % Mod; a = 0; unit = 1 % Mod; pu = 1 % Mod
    for i in range(1, 3*N+2):
        j = i
        while j % 3 == 0: j //= 3; a += 1
        unit = unit * j % Mod
        pu = pu * u % Mod
        e = i - a                            # v3 of 3^i u^i / i! is >= e
        if e >= N: continue
        total = (total + pow(3, e, Mod)*pu % Mod * pow(unit, -1, Mod)) % Mod
    return total

def ustar_hensel(D):
    N = 2; x = 7                              # u* mod 9
    while N < D:
        N2 = min(2*N, D+30)
        E = exp3(3*x % 3**(N2+3), N2+3)
        F = (E - 4) % 3**(N2+3)
        assert F % 3 == 0
        # x' = x - F/(3E) = x - (F/3)*E^-1
        x = (x - (F//3)*pow(E % 3**(N2+2), -1, 3**(N2+2))) % 3**(N2+1)
        N = N2+1
    return x % 3**D

R = []
U1, U2, U3, U4 = ustar_lte(D), ustar_cube(D), ustar_log(D), ustar_hensel(D)
R.append(f"M1 LTE-recursion == M2 cubing:        {U1 == U2}")
R.append(f"M1 LTE-recursion == M3 log-series:    {U1 == U3}")
R.append(f"M1 LTE-recursion == M4 Hensel exp3:   {U1 == U4}")
U = U1
R.append(f"u* mod 243 = {U % 243}  (task says 178): {U % 243 == 178}")
R.append(f"u* mod 729 = {U % 729}  (D1[1] head): digits {digits3(U % 729, 6)} (I14: 1,2,1,0,2,2)")
I14_DIGITS = [1,2,1,0,2,2,0,1,0,2,1,2,1,0,1,1,2,1,0,0,0,1,2,0]
R.append(f"first 24 digits == I14's list: {digits3(U, 24) == I14_DIGITS}")
R.append(f"first 60 digits: {digits3(U, 60)}")
# exp3 round-trip: exp3(3u*) = 4 mod 3^D
R.append(f"exp3(3*u*) == 4 mod 3^200: {exp3(3*U % 3**(D+4), D+4) % 3**D == 4 % 3**D}")
# lteCoeff stabilization: lteCoeff(L) mod 3^{L+1} constant for L >= 150
prev = None; stab = True
for L in range(150, 200):
    Mod = 3**151; c = 1
    for r in range(L):
        c = (c + 3**(r+1)*c*c + 3**(2*r+1)*c*c*c) % Mod
    if prev is not None and c != prev: stab = False
    prev = c
R.append(f"lteCoeff(L) mod 3^151 constant for L=150..199 (Law 6): {stab}")
R.append(f"  and == u* mod 3^151: {prev == U % 3**151}")

# ---------- v = u*^-1 : the IFS offset ----------
V = pow(U, -1, 3**D)
R.append(f"v = u*^-1: mod 243 = {V % 243}, mod 729 = {V % 729}, digits: {digits3(V, 30)}")
# v clean? (v in Cantor dust?)
R.append(f"v's own clean depth (first 2 at): {next((i for i in range(D) if digits3(V,D)[i]==2), D)}")
# ---------- w = -1/(2u*): both +-clean requires j = 3^a * w integer ----------
W = (-pow(2*U % 3**D, -1, 3**D)) % 3**D
wd = digits3(W, D)
R.append(f"w = -1/(2u*): digits[0:20] = {wd[:20]}")
tail_nonzero = [i for i in range(D) if wd[i] != 0]
R.append(f"w nonzero digits: count={len(tail_nonzero)}, max position={max(tail_nonzero)} (eventually-zero? {'NO' if len(tail_nonzero) > 150 else 'check'})")

print("== A17 u* VERIFICATION (200 digits, four methods) ==")
for r in R: print(" ", r)
with open('/home/z/my-project/swarm/a17work/ustar.txt', 'w') as f:
    f.write("\n".join(R) + f"\nU_STAR_200 = {U}\nV_INV_200 = {V}\nW_MIRROR_200 = {W}\n")
print("saved to a17work/ustar.txt")

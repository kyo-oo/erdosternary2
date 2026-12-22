#!/usr/bin/env python3
# M03/D2a — Furstenberg rigidity map: finite-level interaction table (machine-checked).
import sys
PREC = 45; Mfull = 3**PREC

def d3(x, w): return (x // 3**w) % 3
def v3(x):
    v = 0
    while x and x % 3 == 0: v += 1; x //= 3
    return v

# ---- u* = log(4)/3 exact ladder (DOSSIER recipe) ----
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, Mfull) * pow(k2, -1, Mfull) % Mfull
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k%2==1 else -1)) % Mfull; k += 1
ustar_full = L4 // 3
def ustar(s): return ustar_full % 3**s
assert ustar(1)==1 and ustar(2)==7 and ustar(3)==16 and ustar(5)==178 and ustar(7)==664
print("u*: mod 9=7, mod 27=16, mod 81=178, mod 2187=664, mod 3^20 =", ustar(20))

# ---- carry-aware exp3 on 3Z_3 ----
def exp3(y, L):
    assert y % 3 == 0
    M = 3**L; e = y // 3
    acc = 1; fk = 1
    for kk in range(1, 2*L+2):
        t = kk; s3k = 0
        while t: s3k += t % 3; t //= 3
        vfact = (kk - s3k)//2
        if kk - vfact >= L: break
        j = kk
        while j % 3 == 0: j //= 3
        fk = fk * j % M
        acc = (acc + pow(3, kk-vfact, M) * pow(e, kk, M) % M * pow(fk, -1, M)) % M
    return acc
r = exp3(3*ustar_full, 40)
print("exp3(3u*) mod 3^40 == 4 :", r == 4, "| log4 receipt: exp3(3*ustar)=4")

import random; random.seed(1)
ok = True
for _ in range(300):
    a = random.randrange(3**15); b = random.randrange(3**15)
    ea, eb = exp3(3*a, 18), exp3(3*b, 18)
    if (a-b) and ((ea-eb) % 3**18):
        if v3(a-b) != v3((ea-eb) % 3**18): ok = False; break
print("exp3 isometry on 3Z_3 (300 pairs, mod 3^18):", ok)

# ---- sets ----
def cantor(L):
    cs = [0]
    for w in range(L):
        cs = [c for c in cs] + [c + 3**w for c in cs]
    return sorted(set(cs))
def mset(L):
    u = pow(ustar(L), -1, 3**L)
    return sorted({(u*c) % 3**L for c in cantor(L)})
def clean_nat(x, L):  # all digits 0..L-1 of natural x in {0,1}
    for p in range(L):
        if d3(x, p) == 2: return False
    return True

# SURV by lifting (banked: rows 0..L of 4^m depend on m mod 3^L)
SURV = {0: [0]}   # SURV[L] = residues mod 3^L clean through row L
def surv_lift(Lmax):
    SURV[1] = [r for r in range(3) if clean_nat(pow(4, r, 27), 2)]
    for L in range(1, Lmax):
        M = 3**(L+1); nxt = []
        for r0 in SURV[L]:
            for t in range(3):
                r = r0 + t * 3**L
                if clean_nat(pow(4, r, 3**(L+2)), L+2): nxt.append(r)
        SURV[L+1] = sorted(nxt)
    return SURV
surv_lift(16)
# brute cross-check small L
for L in range(1, 9):
    br = [r for r in range(3**L) if clean_nat(pow(4, r, 3**(L+1)), L+1)]
    assert br == SURV[L], (L, "brute mismatch")

# M champions (j-side, raw) and m champions (shadow-side)
def jchamp(w):
    M = 3**w; u = ustar(w); j = 1
    while True:
        if clean_nat((u*j) % M, w): return j
        j += 1
def mchamp(L):
    for r in SURV[L]:
        if r >= 5: return r
    return None

print("\nL | <4>_L=E?  |E_L| |E_L&<4>_L| |C_L| |C_L&<4>_L| |SURV_L| |M_L| |SURV&M| |jchamp(L)| mchamp(L)")
rows = []
for L in range(1, 17):
    EL = cantor(L); M3 = 3**L
    one3 = {x for x in range(M3) if x % 3 == 1}
    inter = len([e for e in EL if e % 3 == 1])   # E_L & <4>_L since <4>=1+3Z
    # C_L = exp3(3E) mod 3^L : e ranges over E_{L-1}
    CL = sorted({exp3(3*e, L) for e in cantor(L-1)})
    CLi = len([c for c in CL if c in one3])
    SL = SURV[L]; ML = mset(L)
    ov = len(set(SL) & set(ML))
    jc = jchamp(L) if L <= 20 else None
    mc = mchamp(L)
    rows.append((L, inter, len(EL), len(CL), CLi, len(SL), len(ML), ov, jc, mc))
    print(f"{L:2d} |  checked |{len(EL):6d} |{inter:10d} |{len(CL):6d} |{CLi:9d} |{len(SL):7d} |{len(ML):6d} |{ov:8d} | {str(jc):>7} | {mc}")
print("\n|SURV_L| == 2^L all L<=16:", all(len(SURV[L])==2**L for L in range(1,17)))
print("|M_L| == 2^L all L<=16:", all(len(mset(L))==2**L for L in range(1,17)))
print("overlap ratios ov/2^L:", [f"{r[7]}/{2**r[0]}" for r in rows])
print("j-champions L=1..20:", [jchamp(w) for w in range(1,21)])
print("m-champions (min m>=5 clean through row L) L=1..16:", [mchamp(L) for L in range(1,17)])
# banked sanity: j-champ w=20 == 2037 (DOSSIER champion table)
print("banked sanity jchamp(20) == 2037:", jchamp(20) == 2037)
print("banked sanity overlap L=7 == 25/128:", len(set(SURV[7]) & set(mset(7))) == 25)
# anchors eternal: m<3^7 surviving to level 14
et = [m for m in range(3**7) if m in set(SURV[14])]
print("m < 3^7 clean through row 14 (expect anchors {0,1,4}):", et)
print("anchor reps: 4^0=1, 4^1=4, 4^4=256 ternary:", [1, 4, 256], "| clean:", [clean_nat(x, 12) for x in (1,4,256)])

# ---- fixed isometry check: v3(exp3(3a)-exp3(3b)) == v3(3a-3b) ----
ok = True
random.seed(2)
for _ in range(500):
    a = random.randrange(3**15); b = random.randrange(3**15)
    if a == b: continue
    ea, eb = exp3(3*a, 18), exp3(3*b, 18)
    if v3((ea-eb) % 3**18) != v3(3*(a-b)): ok = False; break
print("exp3 isometry v3(exp(x)-exp(y))=v3(x-y) on 3Z_3 (500 pairs):", ok)

# ---- dual face: orbit of 1 under translation by u*^-1 : 1 + n*u*^-1 in E  <=> n/(3u*) hmm
uinv = {s: pow(ustar(s), -1, 3**s) for s in range(1, 25)}
print("u*^-1 receipts mod 3,9,27:", uinv[1], uinv[2], uinv[3], "(banked 1,4,22)")
def dchamp(w):   # min n>=1: n*u*^-1 clean to w digits (the translate-orbit face)
    M = 3**w; u = uinv[w]; n = 1
    while True:
        if clean_nat((u*n) % M, w): return n
        n += 1
print("dual champions (n*u*^-1 clean), L=1..16:", [dchamp(w) for w in range(1,17)])
# 1 + n*u*^-1 in E mod 3^w  <=>  n*u*^-1 in E-1
def dchamp2(w):
    M = 3**w; u = uinv[w]
    for n in range(1, 200000):
        if clean_nat((1 + u*n) % M, w): return n
    return None
print("orbit-of-1 face: min n with 1+n*u*^-1 clean, L=1..12:", [dchamp2(w) for w in range(1,13)])

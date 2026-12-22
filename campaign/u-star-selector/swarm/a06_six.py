#!/usr/bin/env python3
# A06 ADVERSARIAL AUDIT — THE SIX EXCLUSIONS AT SCALE (I05) — exact big-int python.
# Two INDEPENDENT engines per stream:
#  (A) u-power:  u = rho(m) solved from the lock 3^k | 2*u*c_{k-1} - m  (c-tower by cube law),
#                X = 4^(3^sigma*u) mod 3^R by modular exponentiation.
#  (B) exp:      X = exp(3^(sigma+1)*m/2) mod 3^R by the exact 3-adic exponential series
#                (uses ONLY m, sigma — no u, no c-tower). [X = exp(3^sigma * u * log 4), u*log4 = 3m/2]
import sys
from math import factorial

def c_tower(K):
    """cs[s] = c_s mod 3^K, c_s=(4^(3^s)-1)/3^(s+1), cube law c_{s+1}=c_s+3^(s+1)c_s^2+3^(2s+1)c_s^3."""
    M = 3**K; cs = [1]; c = 1
    for s in range(K-1):
        c = (c + pow(3, s+1, M)*(c*c % M) + pow(3, 2*s+1, M)*((c*c % M)*c % M)) % M
        cs.append(c)
    return cs

def c_direct(s): return (4**(3**s) - 1)//3**(s+1)

def v3fact(j):
    v, p = 0, 3
    while p <= j: v += j//p; p *= 3
    return v

def rho(K, m, cs=None):
    """rho_K(m) = m*(2*c_{K-1})^{-1} mod 3^K : unique solution of 3^k | 2u*c_{k-1}-m for all k<=K."""
    P = 3**K
    if cs is None: cs = c_tower(K)
    assert cs[K-1] % 3 != 0
    return (m % P) * pow(2*cs[K-1] % P, -1, P) % P

def d3(x, p): return (x//3**p) % 3

def X_exp(m, s, R):
    """exp(3^(s+1)*m/2) mod 3^R, exact series. NOTE: v3(term_j)=j(s+1)-v3(j!) is NOT
    monotone in j (v3(j!) jumps at 3|j) — must scan the full safe range j <= (2R)/(2s+1)+6,
    where j(s+1)-v3(j!) > j(s+1)-(j-1)/2 >= R+1 for all larger j."""
    M = 3**R; tot = 1 % M
    jmax = (2*R)//(2*s+1) + 6
    for j in range(1, jmax+1):
        fj = v3fact(j); v = j*(s+1) - fj
        if v >= R: continue
        Mj = 3**(R+fj)
        P = pow(3, j*(s+1), Mj) * pow(m % Mj, j, Mj) % Mj
        assert P % 3**fj == 0
        w = P // 3**fj
        den = (2**j) * (factorial(j)//3**fj)          # 3-free part of 2^j * j!
        tot = (tot + w * pow(den % M, -1, M)) % M
    return tot

def X_pow(m, s, R, cs=None):
    """4^(3^s * u) mod 3^R with u = rho_{R-s}(m)  (u mod 3^{R-s-1} suffices; we take one more)."""
    K = R - s; u = rho(K, m, cs)
    A = pow(4, 3**s, 3**R)
    return pow(A, u, 3**R)

LAW = { 1: lambda s: s+1, 7: lambda s: s+1, -5: lambda s: s+1,
        5: lambda s: 7 if s == 0 else s+2,
        -1: lambda s: 3*s+2+(s%2),
        -7: lambda s: {0:4, 1:5, 2:10}.get(s, 3*s+2+(s%2)) }
RAW = { 1: lambda s: s+1, 7: lambda s: s+1, -5: lambda s: s+1,
        5: lambda s: s+2, -1: lambda s: 3*s+2+(s%2), -7: lambda s: 3*s+2+(s%2) }
MS = [1, 7, -5, 5, -1, -7]

# ---------- §0 sanity: cube-law tower == direct LTE values ----------
cst = c_tower(40)
for s in range(9):
    assert cst[s] == c_direct(s) % 3**40, f"tower mismatch at s={s}"
print("[§0] cube-law tower == direct (4^(3^s)-1)/3^(s+1) for s=0..8: OK")

# hand anchors (triple-checked by hand: series LCD + u-power + lock truncations)
assert X_exp(-1, 0, 4) == 49 and X_pow(-1, 0, 4) == 49   # exp(-3/2)=35/128=49=4^16 mod 81; rho_3(-1)=16; digits 1,1,2,1
assert X_exp(1, 0, 3) == 16 and X_pow(1, 0, 3) == 16     # exp(3/2)=67/16=16=4^2 mod 27; rho_2(1)=2; digit_1=2
assert 5*pow(2, -1, 27) % 27 == 16 and d3(16, 1) == 2   # I05 receipt m/2=5/2=16 mod 27, digit1(16)=2
print("[§0] hand anchors: exp(-3/2)=49=4^16 mod 81 (row 2 first 2); exp(3/2)=16=4^2 mod 27: OK")

SMAX = 200
print(f"\n[§1] FIRING ROWS, sigma = 0..{SMAX}, both engines cross-checked")
summary = {}
for m in MS:
    dev_raw, dev_law, mism = [], [], 0
    tab = {}
    for s in range(SMAX+1):
        row = LAW[m](s); R = row + 4
        xa = X_pow(m, s, R); xb = X_exp(m, s, R)
        if xa != xb: mism += 1; print(f"  !! ENGINE MISMATCH m={m} s={s}")
        X = xb
        first = next((p for p in range(R) if d3(X, p) == 2), None)
        assert first is not None, (m, s)
        if first != row: dev_law.append((s, first, row))
        if first != RAW[m](s): dev_raw.append((s, first, RAW[m](s)))
        tab[s] = (first, X)
    summary[m] = (dev_law, dev_raw, mism, tab)
    print(f"  m={m:+d}: honest-law deviations: {len(dev_law)} {dev_law[:6]}; "
          f"raw-law deviations: {len(dev_raw)} {dev_raw[:6]}; engine mismatches: {mism}")
    print(f"        holds (digit(row*)=2): {SMAX+1-len(dev_law)}/{SMAX+1}")

print("\n[§1b] first-2 rows sigma=0..10:")
print("  sig :  " + " ".join(f"{s:>3d}" for s in range(11)))
for m in MS:
    print(f"  m={m:+d}: " + " ".join(f"{summary[m][3][s][0]:>3d}" for s in range(11)))

print("\n[§2] EXCEPTION SCAN (all six m, sigma 0..%d):" % SMAX)
for m in MS:
    d = summary[m][1]
    print(f"  m={m:+d}: exceptions to uniform law: {[(s, f) for s, f, _ in d] or 'NONE'}")

print("\n[§3] sigma=0 receipts")
u5 = rho(7, 5)
print(f"  m=+5: rho_7(5) = {u5} (I05 claims 28); 4^u mod 3^8 = {pow(4, u5, 3**8)} (I05 claims 5188)")
assert u5 == 28 and pow(4, u5, 3**8) == 5188
Xm5 = X_exp(5, 0, 9)
print(f"  m=+5 sigma=0: first 2 at row {next(p for p in range(9) if d3(Xm5,p)==2)} (law: {LAW[5](0)})")
Xm7 = X_exp(-7, 0, 9)
print(f"  m=-7 sigma=0: first 2 at row {next(p for p in range(9) if d3(Xm7,p)==2)} (law: {LAW[-7](0)})")

print("\n[§4] LTE one-line law digit_(sigma+1) = u*c_sigma mod 3, m=1 sigma<=30:")
cs30 = c_tower(40); ok = 0
for m in MS:
    for s in range(31):
        u = rho(s+3, m, cs30); X = X_exp(m, s, s+4)
        ok += (d3(X, s+1) == (u*cs30[s]) % 3)
print(f"  matches: {ok}/186 (all six m, sigma<=30)")

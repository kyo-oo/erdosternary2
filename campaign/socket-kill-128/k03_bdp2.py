#!/usr/bin/env python3
# K03 addendum: the EXPONENT-VARIABLE grid (literal Phi-maps relating m and 4^m).
# Points: m_w = u mod 3^w, u = -1/(2u*) (rider exponent: u*u* = -1/2 clean at ALL levels).
# Functions: Phi_i(x) = sum_{k<=2i-1} (3u*)^k x^k / k!   (Phi_i(m) ~ 4^m mod 3^min(i,L)).
# Measures the u*-precision poison L on the archimedean size face.
import math

def v3(n):
    if n == 0: return 10**9
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v

def det_int(mat):
    n = len(mat); mat = [row[:] for row in mat]; sign = 1; prev = 1
    for k in range(n-1):
        if mat[k][k] == 0:
            for r in range(k+1, n):
                if mat[r][k] != 0:
                    mat[k], mat[r] = mat[r], mat[k]; sign = -sign; break
            else: return 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                mat[i][j] = (mat[i][j]*mat[k][k] - mat[i][k]*mat[k][j])//prev
            mat[i][k] = 0
        prev = mat[k][k]
    return sign*mat[n-1][n-1]

def log3_abs_int(n):
    if n == 0: return float('-inf')
    return (n.bit_length()-1)*math.log(2)/math.log(3)

def ustar_mod(L):
    # u* = log(1+3)/3 mod 3^L (DOSSIER ladder)
    M = 3**L; L4 = 0
    for k in range(1, L+8):
        v, k2 = 0, k
        while k2 % 3 == 0: k2 //= 3; v += 1
        t = pow(3, k-v, M) * pow(k2, -1, M) % M
        L4 = (L4 + (t if k % 2 == 1 else -t)) % M
    return L4 // 3

# sanity: Phi_i(m) = 4^m mod 3^i ?   (clear denominators: multiply by (2i-1)!)
import math as _mth
Ls = 40
Us = ustar_mod(Ls)
for i in (3, 5, 8):
    for m in (5, 11, 26):
        T = 2*i-1; f = _mth.factorial(T)
        s = sum((f//_mth.factorial(k)) * (3*Us)**k * m**k for k in range(0, T+1))
        assert v3(s - f*pow(4, m, f*3**(i+v3(f)))) >= i + v3(f), (i, m)
print("Phi_i(x) = 4^x mod 3^i verified (i=3,5,8; m=5,11,26)")

print("== exponent grid: Delta_W = det[Phi_i(m_w)], m_w = u mod 3^w, u = -1/(2u*) ==")
print("  W | L(prec) | levels | v3(Delta) | Ractual | Rideal | log3|D| | balance | bal/W^5")
for W in range(4, 9):
    Rideal = (W**3 - W)//6
    L = Rideal + 6                 # precision must exceed the rebate to certify it
    M = 3**L
    U = ustar_mod(L)
    u = (-pow(2, -1, M) * pow(U, -1, M)) % M     # rider exponent u*u* = -1/2 (eternal clean)
    # eternal cluster of DISTINCT exponent residues (skip levels where u's digit is 0)
    levels = []; seen = set(); w = 0
    while len(levels) < W:
        w += 1; p = u % 3**w
        if p not in seen: levels.append(w); seen.add(p)
    P = [u % 3**w for w in levels]
    assert all(v3(P[b]-P[a]) >= min(levels[a], levels[b]) for a in range(W) for b in range(a+1, W))
    Ract = sum(min(levels[a], levels[b]) for a in range(W) for b in range(a+1, W))
    fact = [1]*(2*W+2)
    for k in range(1, len(fact)): fact[k] = fact[k-1]*k
    mat = []
    for i in range(1, W+1):
        Ti = 2*i-1; f = fact[Ti]; row = []
        for p in P:
            s = 0
            for k in range(0, Ti+1):
                s += (f//fact[k]) * pow(3*U, k) * (p**k)
            row.append(s)
        mat.append(row)
    D = det_int(mat)
    vD = v3(D); szD = log3_abs_int(abs(D))
    fac3 = sum(v3(fact[2*i-1]) for i in range(1, W+1))
    print(f"  {W} | {L:4d} | {levels[-1]:2d} | {vD-fac3:8d} | {Ract:7d} | {Rideal:6d} | {szD:9.1f} | {vD-szD:9.1f} | {(vD-szD)/W**5:.2f}")

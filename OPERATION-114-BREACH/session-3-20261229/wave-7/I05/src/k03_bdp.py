#!/usr/bin/env python3
# K03 — BDP 1996 port: eternal-cluster interpolation determinants on rider streams.
# Grid: Delta_W = det[ F_i(c_w) ],  F_i(x) = sum_{k<=2i-1} (3x)^k/k!   (level-i exp3 segments),
#       points c_w = (rider value) mod 3^w, w = 1..W   (eternal clean cluster: v3(c_w - c_w') = min(w,w')).
# All arithmetic EXACT (Bareiss integer determinant). Python: /home/z/.venv/bin/python3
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

LOG2, LOG3 = math.log(2), math.log(3)
def log3_abs_int(n):
    if n == 0: return float('-inf')
    return (n.bit_length()-1)*LOG2/LOG3  # floor(log3|n|), enough for growth laws

# ---------- (A) W^3/6 arithmetic verification ----------
print("== (A) sum_{i<j<=W} min(i,j) == (W^3-W)/6 ? ==")
bad = 0
for W in range(1, 61):
    s = sum(min(i, j) for i in range(1, W+1) for j in range(i+1, W+1))
    if s != (W**3 - W)//6: bad += 1
print("exact match W=1..60:", bad == 0, "| W=12: sum =", (1728-12)//6)

# ---------- (B) rider eternal cleanliness (structure + 60 levels) ----------
L = 60; M = 3**L; inv2 = pow(2, -1, M)
print("== (B) six riders m/2: eternal-clean digits? (level 60) ==")
for m in [-1, -7, 1, 5, 7, -5]:
    c = (m*inv2) % M; x = c; digs = []; clean = True
    for w in range(L):
        d = x % 3; digs.append(d)
        if d == 2: clean = False; break
        x //= 3
    print(f"  m={m:+d}: eternal_clean={clean} digits[0:8]={digs[:8]}")

# ---------- (C) eternal-cluster grids ----------
def grid(m_rider, Wmax, label):
    Mp = 3**(L+2); inv2p = pow(2, -1, Mp)
    cfull = (m_rider*inv2p) % Mp
    # eternal levels: chain of DISTINCT residues (skip levels where digit==0, no refinement)
    levels = []; seen = set()
    w = 0
    while len(levels) < Wmax:
        w += 1; p = cfull % 3**w
        if p not in seen: levels.append(w); seen.add(p)
    P = [cfull % 3**w for w in levels]
    # cluster certificate: pairwise valuations = min(levels)
    pair_ok = all(v3(P[b]-P[a]) == min(levels[a], levels[b])
                  for a in range(len(P)) for b in range(a+1, len(P)))
    print(f"== (C) rider {label}: levels[0:{Wmax}] = {levels}")
    print("   pairwise v3 == min(level) for all pairs:", pair_ok)
    fact = [1]*(2*Wmax+2)
    for k in range(1, len(fact)): fact[k] = fact[k-1]*k
    print("  W | v3(Vdm)=Ractual | ideal (W^3-W)/6 | v3(Delta) | rebate v3(D)-Sum v3((2i-1)!) | log3|D| | balance v3(D)-log3|D| | Phi-surplus")
    out = {}
    for W in range(4, Wmax+1):
        Q = P[:W]; lv = levels[:W]
        Ract = sum(min(lv[a], lv[b]) for a in range(W) for b in range(a+1, W))
        Rideal = (W**3 - W)//6
        V = det_int([[q**i for q in Q] for i in range(W)])
        vV = v3(V); szV = log3_abs_int(abs(V))
        mat = []
        for i in range(1, W+1):
            Ti = 2*i-1; f = fact[Ti]; row = []
            for q in Q:
                s = 0
                for k in range(0, Ti+1):
                    s += (f//fact[k]) * (3**k) * (q**k)
                row.append(s)
            mat.append(row)
        D = det_int(mat)
        vD = v3(D); szD = log3_abs_int(abs(D))
        fac3 = sum(v3(fact[2*i-1]) for i in range(1, W+1))
        rebate = vD - fac3                      # = v3 of the RATIONAL determinant
        phi_sur = (vD - vV) - (szD - szV)        # exp3-content gain over pure Vandermonde
        print(f"  {W:2d} | {vV:5d} | {Rideal:8d} | {vD:6d} | {rebate:6d} | {szD:9.1f} | {vD-szD:9.1f} | {phi_sur:7.1f}")
        out[W] = (Ract, Rideal, vD, rebate, szD, vD-szD)
    return out

r1 = grid(-1, 12, "-1/2 (digits 1111...)  [MAIN]")
r7 = grid(-7, 12, "-7/2 (digits 10111...)  [control]")

print("== growth fits (balance vs W^3) ==")
for lab, out in [("-1/2", r1), ("-7/2", r7)]:
    for W in (8, 10, 12):
        b = out[W][5]
        print(f"  {lab} W={W}: balance={b:.0f}  balance/W^3={b/W**3:.3f}  v3(Delta)={out[W][3]}  W^3/6={W**3/6:.0f}")

print("== reference: M12 flat 6-rider grid: v3=6 k-invariant, sep -30.3 -> -128.0 (k=4..10) ==")

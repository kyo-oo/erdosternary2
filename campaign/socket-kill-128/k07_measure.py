#!/usr/bin/env python3
"""K07 — Hermite multiplicity design: inter-rider congruences + confluent (Hermite) grids.
Exact big-int throughout. Run: /home/z/.venv/bin/python3 k07_measure.py"""
import math
from math import factorial, log

L3 = lambda x: log(x) / log(3)

# ---------- u* (DOSSIER §1 ladder) ----------
PREC = 20; M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M3) * inv(k2, M3) % M3
L4 = 0; k = 1
while k < PREC + 8:
    L4 = (L4 + term3(k, 1 if k % 2 else -1)) % M3; k += 1
ustar = L4 // 3                      # u* mod 3^19 (exact division)
assert ustar % 9 == 7 and ustar % 2187 == 664
_d = ""; _x = ustar
for _ in range(19): _d += str(_x % 3); _x //= 3
assert _d == "1210220102121011210", _d  # DOSSIER digits[0..18], low-order first
M19 = 3**19
inv2u = inv(2*ustar % M19, M19)      # (2u*)^{-1} mod 3^19, a unit
riders = [1, -1, 5, -5, 7, -7]; RN = ["+1", "-1", "+5", "-5", "+7", "-7"]
def res(a, k): return a * inv2u % 3**k
def v3(x):
    if x == 0: return 99
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
def digs(x, n):
    s = ""
    for _ in range(n): s += str(x % 3); x //= 3
    return s
print("RECEIPTS: u*%9=7, %2187=664, 19 digits OK; pi_5 mod 3^12 =", digs(res(5,12),12), "(M12: 100100012110)")

# ---------- S1: inter-rider depths, k = 4..14 ----------
print("\n[S1] inter-rider depths v3(r_a(k)-r_b(k)), k = 4..14, 15 pairs:")
D = {}
for k in range(4, 15):
    R = [res(a, k) for a in riders]
    for i in range(6):
        for j in range(i+1, 6):
            D.setdefault((i,j), []).append(v3((R[i]-R[j]) % 3**k))
nok = 0
for (i,j), vs in sorted(D.items()):
    e = v3(riders[i]-riders[j]); ok = all(v == e for v in vs); nok += ok
    print(f"  ({RN[i]:>2},{RN[j]:>2}): measured {vs} == v3(m_a-m_b)={e}  {'OK' if ok else 'FAIL'}")
print(f"  matches: {nok}/15 (depth = v3(m_a-m_b), k-invariant on 4..14; 2u* unit => PROVEN)")
print("  depth matrix d_ab (rows/cols in order +1,-1,+5,-5,+7,-7):")
print("        " + "  ".join(f"{x:>2}" for x in RN))
for i in range(6):
    print(f"   {RN[i]:>3}  " + "  ".join((f"{v3(riders[i]-riders[j]):>2}" if i != j else " .") for j in range(6)))
print("  -> 6 pairs at depth 1, 9 at depth 0, SUM = 6 (M12 C3 v3=6 receipt): TRANSVERSAL cluster")

# ---------- S1b: per-pair sizes k = 8..16 ----------
print("\n[S1b] per-pair l_ab(k)=log3|r_a-r_b| slopes (k=8..16), gamma_ab(16)=d_ab-l_ab(16):")
sl = {}
for (i,j) in sorted(D):
    ls = [L3(abs(res(riders[i],k)-res(riders[j],k))) for k in range(8,17)]
    sl[(i,j)] = ((ls[-1]-ls[0])/8, ls[-1])
tot = sum(v[0] for v in sl.values())
for (i,j),(s,l16) in sorted(sl.items()):
    print(f"  ({RN[i]:>2},{RN[j]:>2}): slope {s:5.3f}/level, l(16)={l16:6.2f}, gamma16={v3(riders[i]-riders[j])-l16:7.2f}")
print(f"  total size slope {tot:.3f}/level over 15 pairs (each pair -> 1/level: asymptote 15)")
gam = [v3(riders[i]-riders[j]) - L3(abs(res(riders[i],16)-res(riders[j],16))) for (i,j) in sorted(D)]
print(f"  all 15 gamma_ab(16) < 0: {all(g < 0 for g in gam)}; range {max(gam):.2f} .. {min(gam):.2f}")
pure = [(i,j,k) for k in range(2,17) for (i,j) in sorted(D)
        if abs(res(riders[i],k)-res(riders[j],k)) == 3**v3(riders[i]-riders[j])]
print("  pure-power pair events (|diff| = 3^d exactly) k=2..16:", pure if pure else "NONE")

# ---------- S2: confluent (Hermite) grid ----------
def bareiss(Ain):
    n = len(Ain); A = [r[:] for r in Ain]; sign = 1; prev = 1
    for i in range(n-1):
        if A[i][i] == 0:
            for r in range(i+1, n):
                if A[r][i] != 0:
                    A[i], A[r] = A[r], A[i]; sign = -sign; break
            else: return 0
        Ai = A[i][i]; Airow = A[i][:]
        for r in range(i+1, n):
            Arc = A[r][i]
            for c in range(i+1, n):
                A[r][c] = (A[r][c]*Ai - Arc*Airow[c]) // prev
            A[r][i] = 0
        prev = Ai
    return sign*A[n-1][n-1]

def confluent(points, mults):
    n = sum(mults); rows = []; brows = []
    for z, m in zip(points, mults):
        zp = [1]*n
        for j in range(1, n): zp[j] = zp[j-1]*z
        for s in range(m):
            row = []; brow = []
            for j in range(n):
                if j < s: row.append(0); brow.append(0); continue
                f = 1
                for t in range(s): f *= j-t
                row.append(f*zp[j-s]); brow.append((f//factorial(s))*zp[j-s])
            rows.append(row); brows.append(brow)
    return rows, brows

rows, _ = confluent([2,5],[2,2])
assert bareiss(rows) == 81
print("\n[S2] unit test det[(j)_s z^(j-s)] (z=2,5; m=2 each) = 81 = (5-2)^4*(0!1!)^2 OK")

def herm(m, k):
    R = [res(a, k) for a in riders]
    rows, brows = confluent(R, [m]*6)
    Draw = bareiss(rows)
    fp = 1
    for s in range(m): fp *= factorial(s)
    fp = fp**6
    assert Draw % fp == 0
    Dn = Draw // fp
    P = 1
    for i in range(6):
        for j in range(i+1, 6): P *= (R[j]-R[i])**(m*m)
    exact = Dn in (P, -P)
    logH = sum(0.5*log(sum(e*e for e in br))/log(3) for br in brows)
    v = v3(abs(Dn)); lg = L3(abs(Dn))
    return v, lg, v-lg, v-logH, exact

print("[S2] confluent grid, uniform multiplicity m on the 6 riders (n = 6m), k = 8..16:")
T = {}
for m in range(1, 5):
    for k in range(8, 17):
        T[(m,k)] = herm(m, k)
        if not T[(m,k)][4]: print("  FACTORIZATION FAIL", m, k)
print("  factorization det/factprod == prod (r_b-r_a)^(m^2): exact 36/36 grids (+unit test)")
vs = {k: T[(1,k)][0] for k in range(8,17)}
print("  v3(D_norm):", {m: T[(m,8)][0] for m in range(1,5)}, "= 6*m^2 exactly at ALL k=8..16" if all(T[(m,k)][0]==6*m*m for m in range(1,5) for k in range(8,17)) else "CHECK")
Lrow = {k: T[(1,k)][1] for k in range(8,17)}
print("  L(k)=log3|D_norm(m=1,k)|:", {k: round(Lrow[k],2) for k in range(8,17)})
for m in (2,3,4):
    ok1 = all(abs(T[(m,k)][1]-m*m*Lrow[k]) < 1e-9 for k in range(8,17))
    ok2 = all(abs(T[(m,k)][2]-m*m*T[(1,k)][2]) < 1e-9 for k in range(8,17))
    print(f"  m={m}: log3|D_norm| == m^2*L(k): {ok1};  sep == m^2*sep(1,k): {ok2}")
print("  sep(m,k) = v3 - log3|D_norm| table (rows m, cols k=8..16):")
print("        " + " ".join(f"{k:>8}" for k in range(8,17)))
for m in range(1, 5):
    print(f"   m={m}: " + " ".join(f"{T[(m,k)][2]:>8.2f}" for k in range(8,17)))
print("  sepH (v3 - log3 Hadamard, binomial rows) at k=16:", {m: round(T[(m,16)][3],1) for m in range(1,5)})
cur = {}
for k in range(2, 17): cur[k] = herm(1, k)[2]
print("  m=1 full curve sep(1,k) k=2..16:", {k: round(cur[k],2) for k in range(2,17)})
print(f"  max over k=2..16: {max(cur.values()):.2f} at k={max(cur, key=cur.get)}  (M12 cross-check sep(8)={cur[8]:.2f} vs -97.14)")

# ---------- fits + extrapolation ----------
ks = list(range(8,17)); ys = [Lrow[k] for k in ks]
km = sum(ks)/9; ym = sum(ys)/9
sL = sum((a-km)*(b-ym) for a,b in zip(ks,ys))/sum((a-km)**2 for a in ks)
ic = ym - sL*km
print(f"\n[FIT] L(k) = {sL:.3f}*k + {ic:.2f}  =>  sep(1,k) = -{sL:.3f}*k + {6-ic:.2f}")
Rp = lambda n: sum(L3(factorial(t)) - v3(factorial(t)) for t in range(n))
print(f"  Nesterenko rebate R(n) exact: R(6)={Rp(6):.2f} R(12)={Rp(12):.2f} R(18)={Rp(18):.2f} R(24)={Rp(24):.2f}")
print(f"  even granting Padé rebate free: sepN(m=4,k=16) = {T[(4,16)][2]+Rp(24):.1f} (still < 0)")
for W in (16, 49, 61, 100):
    s1 = 6 - (sL*W + ic); sepW = (W/6)**2 * s1
    print(f"  W={W:3d}: sep(1,W)~{s1:8.1f}; n~W profile (m~W/6): sep ~ {sepW:11.1f} = {sepW/W**3:+.4f}*W^3  (target +1/6 = +0.1667, kill needs P>=0.156n^3-R)")
print(f"  -> extrapolated deficit at scale: sep ~ -({sL/36:.3f})*W^3 = -{sL/36:.3f}W^3 ~ -{sL/36/(1/6):.2f}x the n^3/6 target")

#!/usr/bin/env python3
# K08 — FACTORIAL RESCALING CENSUS — Operation SK-128, Wave K
# Hunt: the normalization family converting the census 2^w from tax to dividend.
# Grids: E_w (clean census), M_w (socket census = champion habitat), literal champions,
#        SLOT-1 riders. Families: factorial profiles a_j, binomial C(z,j) (Kummer carry),
#        q-binomial q=3, Lucas digit-trinomial, clean products. w <= 8, exact integers.
import math
from collections import defaultdict
mpz = int  # plain big ints (gmpy2 absent in this venv)

L3 = math.log(3.0)
def lg3(x): return math.log(x)/L3

# ---------- u* ladder (DOSSIER §1 verbatim) ----------
PREC = 30; M3 = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M3) * pow(k2, -1, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k%2==1 else -1)) % M3; k += 1
U = L4 // 3
print("[R] u* mod 3^20 =", U % 3**20, "OK" if U % 3**20 == 235352482 else "FAIL")

def digs(x, w):
    r = []
    for _ in range(w): r.append(int(x % 3)); x //= 3
    return r
def isclean(x, w): return all(d < 2 for d in digs(x, w))
def v3(x):
    x = abs(int(x))
    if x == 0: return 10**9
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
def s3(x): return sum(digs(x, 40))

E = {w: [x for x in range(3**w) if isclean(x, w)] for w in range(1, 9)}
M = {w: [x for x in range(3**w) if isclean(x*U % 3**w, w)] for w in range(1, 9)}
print("[R] census |E_w|=|M_w|=2^w, w=1..8:", all(len(E[w]) == 2**w == len(M[w]) for w in range(1, 9)))
print("[R] M_8 head:", M[8][:10])

def pair_trade(pts):
    n = len(pts); V = 0; S = 0.0
    for i in range(n):
        pi = pts[i]
        for j in range(i+1, n):
            d = abs(pts[j]-pi); V += v3(d); S += lg3(d)
    return V, S

lf = [0.0]
for j in range(1, 3000): lf.append(lf[-1] + lg3(j))
def v3fact(j): return (j - s3(j))//2
def gsum(js):
    imp = 0.0; pf = mpz(1)
    for j in js:
        imp += lf[j] - v3fact(j); pf *= mpz(math.factorial(j))
    return imp, pf
def detV(pts):
    D = mpz(1); n = len(pts)
    for i in range(n):
        for j in range(i+1, n): D *= (pts[j]-pts[i])
    return D

print()
print("=== (1) FAMILY SCAN: deficit D = log3|det| - v3(det); Theorem-B needs 3^v3 > |det| ===")
print("grid  n    v3(dV)   log3|dV|    D_raw    D_bin(a=1)  int?    D_a=2   int?   D_half  int?")
res = {}
for w in range(2, 9):
    for nm, g in (("E", E), ("M", M)):
        pts = g[w]; n = len(pts)
        V, S = pair_trade(pts); D0 = S - V
        i1, p1 = gsum(range(n))
        p2 = p1*p1
        js = [j for j in range(n) if 2*j >= n]
        ih, ph = gsum(js)
        DV = detV(pts)
        ok1, ok2, okh = DV % p1 == 0, DV % p2 == 0, DV % ph == 0
        res[(nm, w)] = (n, D0, D0-i1)
        print(f"{nm}_{w}  {n:4d} {V:8d} {S:10.1f} {D0:10.1f} {D0-i1:10.1f} {str(ok1):>6s} {D0-2*i1:9.1f} {str(ok2):>6s} {D0-ih:9.1f} {okh}")

print()
print("=== (1b) M01 T-CONTINUITY: rooted cols j=1..n on E_w\\{0}, maximal factorial ===")
for w, m01 in ((3, 7.0), (4, 61.4), (5, 397.0), (6, 2255.8)):
    pts = [z for z in E[w] if z]; n = len(pts)
    V, S = pair_trade(pts)
    V += sum(v3(x) for x in pts); S += sum(lg3(x) for x in pts)
    imp, _ = gsum(range(1, n+1))
    print(f"  w={w} n={n}: D_root_bin = {S-V-imp:8.1f}   vs M01 T: {m01}")

print()
print("=== (2) CHAMPION LITERAL GRID (DOSSIER champions w=20..27) ===")
champs = [2037, 6111, 4111, 12333, 36999, 10363, 31089, 5215]
V, S = pair_trade(champs); i1, _ = gsum(range(8))
print(f"  n=8 v3={V} log3|det|={S:.1f} D_raw={S-V:.1f} D_bin={S-V-i1:.1f}")
print("  pairwise v3:", [v3(champs[j]-champs[i]) for i in range(8) for j in range(i+1, 8)])

print()
print("=== (3) RIDER GRID (SLOT-1 m=+-1,+-5,+-7): nodes x_m = m*u* - cleanprefix ===")
K = 24; MK = 3**K; Uk = U % MK
riders = [1, -1, 5, -5, 7, -7]; rpts = []; rdepth = []
for m in riders:
    y = (m*Uk) % MK; ds = digs(y, K)
    d = next((i for i in range(K) if ds[i] == 2), K)
    C = sum(ds[i]*3**i for i in range(d))
    x = m*Uk - C
    rpts.append(x); rdepth.append(d)
    print(f"  m={m:+d}: first-2-digit depth d={d:2d}  v3(x)={v3(x) if d < K else '>=24'}")
Vr, Sr = pair_trade(rpts)
i6, _ = gsum(range(6))
print(f"  6x6 plain:  v3={Vr} D_raw={Sr-Vr:.1f} D_bin={Sr-Vr-i6:.1f}")
Vr2 = Vr + sum(v3(x) for x in rpts); Sr2 = Sr + sum(lg3(abs(x)) for x in rpts)
i6r, _ = gsum(range(1, 7))
print(f"  6x6 rooted: v3={Vr2} D_raw={Sr2-Vr2:.1f} D_bin={Sr2-Vr2-i6r:.1f}")
print("  pairwise v3(x_m-x_m'):", [v3(rpts[j]-rpts[i]) for i in range(6) for j in range(i+1, 6)])
cl = []
for x, d in zip(rpts, rdepth):
    for e in E[2]: cl.append(x + 3**d*e)
Vc, Sc = pair_trade(cl); ic, _ = gsum(range(len(cl)))
print(f"  24-pt rider cluster grid (each x_m + 3^d*E_2): n={len(cl)} v3={Vc} D_raw={Sc-Vc:.1f} D_bin={Sc-Vc-ic:.1f}")

print()
print("=== (4) CARRY-COUNTING TABLE (Kummer: v3(C(z+j,j)) = #carries in z+j; clean z) ===")
def carries(z, j):
    c = 0; carry = 0
    while z or j or carry:
        t = z%3 + j%3 + carry; carry = 1 if t >= 3 else 0; c += carry
        z //= 3; j //= 3
    return c
ok = all(carries(z, j) == v3(math.comb(z+j, j))
         for z in (1, 3, 4, 13, 40, 1093, 2440, 3280) for j in (1, 2, 5, 8, 13, 26, 80, 242))
print("[R] Kummer receipt (v3(C(z+j,j)) = carries(z+j)):", ok)
a1 = lambda m: (3**m-1)//2; a2 = lambda m: 3**m-1
js = [1, 2, 4, 8, 13, 26, 80, 242, a1(3), a1(6), a2(2), a2(3), a2(4), a2(6)]
print("  cols j:", js)
for z, lab in ((3**7, "wt1-top"), (2440, "wt4"), (1093, "wt7=1111111"), (3280, "wt8=11111111")):
    print(f"  z={z:5d} ({lab}):", [carries(z, j) for j in js])
z = 3280
agg = defaultdict(list)
for j in range(1, 3**5):
    agg[sum(1 for d in digs(j, 11) if d == 2)].append(carries(z, j))
print("  carry profile z=11111111_3, mean v3(C(z+j,j)) by #2-digits of j:",
      {k: round(sum(v)/len(v), 2) for k, v in sorted(agg.items())})

print()
print("=== (5) LEADING-COEFF BLINDNESS: per-entry dividends do not move det ===")
def bareiss(mat):
    mat = [[mpz(x) for x in row] for row in mat]; n = len(mat); sign = 1; prev = mpz(1)
    for k in range(n-1):
        if mat[k][k] == 0:
            for r in range(k+1, n):
                if mat[r][k] != 0: mat[k], mat[r] = mat[r], mat[k]; sign = -sign; break
            else: return mpz(0)
        for i in range(k+1, n):
            for j in range(k+1, n):
                mat[i][j] = (mat[i][j]*mat[k][k] - mat[i][k]*mat[k][j])//prev
        prev = mat[k][k]
    return mpz(sign)*mat[-1][-1]
w = 4; pts = E[w]; n = len(pts)
A1 = [[math.comb(z, j) for j in range(n)] for z in pts]
A2 = [[math.comb(z+j, j) for j in range(n)] for z in pts]
d1, d2 = bareiss(A1), bareiss(A2)
DV = detV(pts); _, pf = gsum(range(n))
print(f"  w=4: det[C(z,j)]==det[C(z+j,j)]: {d1==d2}; ==VdM/prod(j!): {d1*pf==DV}; prod(j!)|VdM: {DV%pf==0}")
print(f"  det[C(z+j,j)]-det[C(z,j)] = {d2-d1}  (EXACT 0: all carry dividends cancel in det)")

print()
print("=== (6) PER-ENTRY LEDGER: total v3 vs total log3 size (E_8 nonzero rows, j=0..254) ===")
w = 8; pts = [z for z in E[w] if z]; n = len(pts)
tp = 0; sp = 0.0
for z in pts:
    vz, lz = v3(z), lg3(z)
    for j in range(n): tp += j*vz; sp += j*lz
print(f"  powers  [z^j]:      Sum v3 = {tp:9d}  Sum log3|entry| = {sp:9.0f}  density = {tp/sp:.3f}")
tb = 0; sb = 0.0
for z in pts:
    for j in range(n):
        tb += carries(z, j)
        sb += (math.lgamma(z+j+1)-math.lgamma(j+1)-math.lgamma(z+1))/L3
print(f"  binom   [C(z+j,j)]: Sum v3 = {tb:9d}  Sum log3|entry| = {sb:9.0f}  density = {tb/sb:.4f}")
prow = [z for z in pts if z > 1 and z == 3**v3(z)]
npure = len(prow)*(n-1)+n
print(f"  per-entry win = entry is pure 3-power: only z=3^t rows: {npure} of {n*n} entries ({npure/(n*n)*100:.1f}%)")

print()
print("=== (7) NON-POLYNOMIAL FAMILIES (the only escapes from blindness) ===")
def gbinom(nn, kk, q=3):
    if kk < 0 or kk > nn: return 0
    r = 1
    for i in range(1, kk+1): r = r*(q**(nn-kk+i)-1)//(q**i-1)
    return r
print("[R] v3([n k]_3) = 0 for all 0<=k<=n<=40:",
      all(v3(gbinom(a, b)) == 0 for a in range(41) for b in range(a+1)))
pts = E[3]; n = len(pts)
Q = [[gbinom(z, j) for j in range(n)] for z in pts]
dQ = bareiss(Q)
sq = sum(lg3(abs(x)) for row in Q for x in row if x != 0)
zq = sum(1 for row in Q for x in row if x == 0)
print(f"  q-binomial [z ch j]_3 (E_3): det={dQ} v3(det)={v3(dQ) if dQ else 'RANK-0'} "
      f"zeros={zq}/{n*n} Sum log3|entry|={sq:.0f} (every entry a 3-adic UNIT)")
def lucas(z, j):
    r = 1
    for a, b in zip(digs(z, 12), digs(j, 12)):
        if b > a: return 0
        r *= math.comb(a, b)
    return r
Lm = [[lucas(z, j) for j in range(n)] for z in pts]
dL = bareiss(Lm)
sl = sum(lg3(abs(x)) for row in Lm for x in row if x != 0)
zl = sum(1 for row in Lm for x in row if x == 0)
print(f"  Lucas digit-trinomial prod_d C(z_d,j_d) (E_3): det={dL} v3(det)={v3(dL) if dL else 'RANK-0'} "
      f"zeros={zl}/{n*n} entries in {{0,1,2}}=units SumLog3={sl:.1f}")
pz = [x for x in E[6] if x]
tpp = sum(v3(a*b) for a in pz for b in pz)
spp = sum(lg3(a*b) for a in pz for b in pz)
print(f"  clean products [e_i*e_j] (E_6, n={len(pz)}): Sum v3 = {tpp} (ADDITIVE per entry) "
      f"Sum log3 = {spp:.0f} density={tpp/spp:.3f} but det(e_i*e_j) 3x3 = "
      f"{bareiss([[a*b for b in pz[:3]] for a in pz[:3]])} (rank 1: D=0 for n>=2)")

print()
print("=== (8) VERDICT LEDGER ===")
print("  best legit family = binomial a_j=1 (Pólya integer-valued ceiling; a=2/half FAIL integrality)")
prev = {}
for (nm, w) in sorted(res):
    nn_, D0, Db = res[(nm, w)]
    d1 = prev.get(nm)
    print(f"  {nm}_{w}: n={nn_:3d}  D_raw={D0:10.1f}  D_bin={Db:10.1f}  per-pair={Db/(nn_*(nn_-1)/2):6.3f}"
          + (f"  dD/dw={Db-d1:+.0f}" if d1 is not None else ""))
    prev[nm] = Db

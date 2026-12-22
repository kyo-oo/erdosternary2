import time, math
from fractions import Fraction
t0 = time.time()

# ============ A. u* via DOSSIER ladder (exact mod 3^70) ============
PREC = 71; M = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M) * inv(k2, M) % M
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k%2==1 else -1)) % M; k += 1
ustar = L4 // 3
assert ustar % 3**20 == 235352482 and ustar % 2187 == 664
print(f"A ustar ok ({time.time()-t0:.1f}s)")

# ============ B. depth machinery ============
L = 70; MOD = 3**L; U = ustar % MOD
C = 10; B = 3**C
cnt = [C]*B                       # cnt[0]=C: all-zero digits clean
for c in range(1, B):
    cnt[c] = 0 if c % 3 == 2 else min(C, 1 + cnt[c//3])
assert cnt[0]==C and cnt[1]==C and cnt[2]==0 and cnt[5]==0 and cnt[6]==1 and cnt[3]==C

def depth(p):
    d = 0
    for _ in range(L//C):
        c = p % B; p //= B
        k2 = cnt[c]
        if k2 < C: return d + k2
        d += C
    return L
assert depth(U) == 1              # D(1)=1 (u* digit_1 = 2)
for j in list(range(1, 800)) + [2037, 4111, 5215, 3495775]:
    assert depth((3*j*U) % MOD) == depth((j*U) % MOD) + 1, j   # tower law D(3j)=D(j)+1
print(f"B tower law D(3j)=D(j)+1 verified ({time.time()-t0:.1f}s)")

# ============ C. class sets M_w = u*^-1 * E_w mod 3^w, w<=12 ============
mw_class = {}
for w in range(1, 13):
    m3 = 3**w
    al = inv(ustar % m3, m3)
    Es = set()
    for bits in range(2**w):
        x = 0; b = bits; i = 0
        while b:
            if b & 1: x += 3**i
            b >>= 1; i += 1
        Es.add(x)
    assert len(Es) == 2**w
    Mw = sorted(set((al*e) % m3 for e in Es))
    assert len(Mw) == 2**w                       # census 2^w, distinct reps
    mw_class[w] = Mw
print(f"C classes w<=12 built; M_4={mw_class[4]} ({time.time()-t0:.1f}s)")

# ============ D. main scan j = 1..10487325 ============
N = 10487325
chD = [0]*80; mlev = [0]*80; maxD = 0
MODc = MOD; Uc = U; Bc = B; Cc = C; cn = cnt; Lc = L
p = 0
for j in range(1, N+1):
    p += Uc
    if p >= MODc: p -= MODc
    k0 = cn[p % Bc]
    if k0 < Cc:
        d = k0
    else:
        d = Cc; q = p // Bc
        while True:
            k2 = cn[q % Bc]
            if k2 < Cc: d += k2; break
            d += Cc; q //= Bc
            if d >= Lc: d = Lc; break
    if chD[d] == 0: chD[d] = j
    if d > maxD:
        for w in range(maxD+1, d+1): mlev[w] = j
        maxD = d
print(f"D scan j<={N}: maxD={maxD} ({time.time()-t0:.1f}s)")

# ---- receipts vs banked ----
banked = {20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,27:5215,
          28:15645,29:46935,30:140805,45:3495775,46:10487325}
for w,jj in banked.items(): assert chD[w] == jj, (w, chD[w], jj)
for jj, dd in [(94385925,48),(1515312610,57),(68728276381,61)]:
    got = depth((jj*U) % MOD); assert got >= dd, (jj, got)
    print(f"   banked champion {jj}: D = {got} (>= {dd}) ok")
for w in range(1, 13):
    mn = min(r for r in mw_class[w] if r > 0)
    assert mn == mlev[w], (w, mn, mlev[w])          # m_w = min positive class rep
    assert mlev[w] < 3**w                            # m_w <= 3^w - 1
    al = inv(ustar % 3**w, 3**w)
    assert mlev[w] <= al                             # m_w <= u*^-1 mod 3^w
assert all(mlev[w] <= mlev[w+1] for w in range(1, maxD))   # monotone
assert [chD[w] for w in range(39,45)] == [0]*6      # exact-level gap 39..44
print(f"E all receipts ok ({time.time()-t0:.1f}s)")

# ============ F. envelope + ratios + fits ============
W = 45
ms = [mlev[w] for w in range(1, W+1)]
print("m_w  w=1..45:", ms)
print("chD w=1..46:", [chD[w] for w in range(1, maxD+1)])
Ew = [mlev[w]/(1.5**w) for w in range(1, W+1)]
best = 1e18; run = []
for w in range(1, W+1):
    if Ew[w-1] < best: best = Ew[w-1]; run.append((w, round(best,5)))
print("E_w running min (w, val):", run)
print(f"E_w min={min(Ew):.6f} at w={Ew.index(min(Ew))+1}; max={max(Ew):.4f}")
chE = [chD[w]/(1.5**w) for w in range(2, maxD+1)]
print(f"per-level chD/(3/2)^w range: [{min(chE):.4f}, {max(chE):.4f}]")
cstar = Fraction(mlev[W]) / Fraction(3,2)**W
print(f"c* = m_45/(3/2)^45 = {cstar} = {float(cstar):.6f}")
rw = [mlev[w]/w for w in range(1, W+1)]
print(f"m_w/w: min={min(rw):.4f} at w={rw.index(min(rw))+1}; min over w>=19: {min(rw[18:]):.2f}")
rw2 = [mlev[w]/w**2 for w in range(1, W+1)]
print(f"m_w/w^2: min={min(rw2):.4f} at w={rw2.index(min(rw2))+1}")

def fit(xs, ys):
    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
    sxx=sum((x-mx)**2 for x in xs); syy=sum((y-my)**2 for y in ys)
    sxy=sum((x-mx)*(y-my) for x,y in zip(xs,ys))
    return sxy/sxx, my-(sxy/sxx)*mx, sxy*sxy/(sxx*syy)
ws = list(range(19, W+1)); ys = [mlev[w] for w in ws]
a,b,r2 = fit(ws, ys); print(f"linear  m_w = {a:.1f}*w + {b:.1f}   R2={r2:.4f}")
a2,b2,r22 = fit(ws, [math.log(y) for y in ys])
print(f"log     ln m_w = {a2:.4f}*w + {b2:.3f}  rho=e^a2={math.exp(a2):.4f} (vs 1.5)  R2={r22:.4f}")
a3,b3,r23 = fit(list(range(1,W+1)), [mlev[w] for w in range(1,W+1)])
print(f"linear (1..45) m_w = {a3:.1f}*w + {b3:.1f}  R2={r23:.4f}")
print(f"m_46 = {mlev[46]}, E_46 = {mlev[46]/1.5**46:.5f}")

# ============ G. census inversion (exact equality + density) ============
for (w, X) in [(4, 10**5), (6, 10**5)]:
    Mw = mw_class[w]; m3 = 3**w
    assert 0 in Mw
    Nform = X//m3 + sum((X - r)//m3 + 1 for r in Mw if 1 <= r <= X)
    Nscan = sum(1 for j in range(1, X+1) if depth((j*U) % MOD) >= w)
    assert Nform == Nscan, (w, Nform, Nscan)
    print(f"G census w={w} X={X}: N={Nscan} = formula; N/(X(2/3)^w) = {Nscan/(X*(2/3)**w):.4f}")
# counting bound is vacuous for minima: N(X;w) <= 2^w*(X/3^w+1); error term 2^w
print(f"G error term 2^w at w=20: {2**20} vs X(2/3)^w at X=10^6: {10**6*(2/3)**20:.1f}")
print(f"TOTAL {time.time()-t0:.1f}s")

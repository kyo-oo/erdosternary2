import math, time
from collections import Counter
t0 = time.time()
try:
    import mpmath
    def chi2_sf(x, k): return float(mpmath.gammainc(k/2, x/2, mpmath.inf, regularized=True))
except Exception:
    def chi2_sf(x, k): return float('nan')
LN3 = math.log(3.0); L32 = math.log(3.0/2.0)  # ln(3/2)

# ---------- A. u* ladder (DOSSIER recipe), PREC 71 ----------
PREC = 71; M3 = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M3) * pow(k2, -1, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 else -1)) % M3; k += 1
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 2187 == 664
ds = ''.join(str((ustar // 3**i) % 3) for i in range(60))
assert ds == "121022010212101121000120012010002120112102000111102110102201", ds[:30]
U = ustar
print("A. u* ok; W(1) digits check:", (U % 3), (U//3) % 3)

# ---------- B. W(j) for all j <= 10^6 by survivor filtering ----------
N = 10**6
W = bytearray(N+1)
cur = list(range(1, N+1))
w = 0
while cur and w < 66:
    pw = 3**w; Uw = U % (3*pw)
    nxt = []; ap = nxt.append
    for j in cur:
        if ((j*Uw // pw) % 3) != 2: ap(j)
        else: W[j] = w
    cur = nxt; w += 1
assert not cur, f"survivors at level 66: {len(cur)}"
maxW = max(W[1:])
print(f"B. W(j) computed for all j<=10^6, maxW={maxW}, time={time.time()-t0:.1f}s")

# div3-chain law full check
ok3 = all(W[3*j] == W[j]+1 for j in range(1, N//3+1))
print("   div3-chain W(3j)=W(j)+1 for ALL j<=333333:", ok3)

# ---------- C. census S(w), defect curve ----------
cnt = Counter(W[1:])
S = [0]*(maxW+2)
for w in range(maxW+1): S[w] = sum(cnt[v] for v in cnt if v >= w)
print("C. level w: S(w), ratio S/(N*(2/3)^w):")
for w in list(range(0, 20)) + list(range(20, maxW+1, 2)):
    pred = N*(2/3)**w
    print(f"   w={w:2d} S={S[w]:8d} pred={pred:10.1f} ratio={S[w]/pred if pred else 0:6.3f}")
# exact census at N=3^12: S(w) = 2^w * 3^(12-w) for w<=12
N12 = 3**12
S12 = [0]*14
for j in range(1, N12+1):
    if W[j] < 14: pass
cS = 0
S12v = [0]*13
for w in range(13):
    S12v[w] = sum(1 for j in range(1, N12+1) if W[j] >= w)
exact = all(S12v[w] == 2**w * 3**(12-w) for w in range(13))
print("   census exact at N=3^12: S(w)=2^w*3^(12-w) for w<=12:", exact,
      [ (w, S12v[w], 2**w*3**(12-w)) for w in range(10,13) ])

# ---------- D. chi^2: W vs geometric (Yaglom/quasi-stationary) ----------
bins = list(range(0, 13)); tail = 13
obs = [cnt.get(b, 0) for b in bins] + [sum(cnt.get(v,0) for v in cnt if v >= tail)]
exp_ = [N*(2/3)**b*(1/3) for b in bins] + [N*(2/3)**tail]
chi2 = sum((o-e)**2/e for o, e in zip(obs, exp_))
dof = len(obs)-1
print(f"D. chi2 geometric (bins 0..12 + tail>=13): chi2={chi2:.1f} dof={dof} p={chi2_sf(chi2,dof):.4f}")
# memorylessness (Yaglom): P(W>=w0+s | W>=w0) vs (2/3)^s
for w0 in (2, 4, 6):
    S0 = S[w0]
    ob = [sum(1 for j in range(1, N+1) if W[j] == w0+s) for s in range(0, 6)]
    ob = ob + [sum(1 for j in range(1, N+1) if W[j] >= w0+6)]
    ex = [S0*(2/3)**s*(1/3) for s in range(6)] + [S0*(2/3)**6]
    c2 = sum((o-e)**2/e for o, e in zip(ob, ex))
    print(f"   memoryless w0={w0}: n={S0} chi2={c2:.1f} dof=6 p={chi2_sf(c2,6):.4f}")

# ---------- E. conditional means ----------
EW = sum(W[1:])/N
print(f"E. E[W] over all j<=10^6: {EW:.4f} (geom null: 2.0)")
print("   dyadic ranges [2^t,2^(t+1)): E[W]:")
for t in range(0, 20, 2):
    lo, hi = 2**t, 2**(t+1)
    m = sum(W[lo:hi])/(hi-lo)
    print(f"     t={t:2d} j~{lo:8d}-{hi:8d}: E[W]={m:.4f}")
# by v3 class
for a in range(0, 5):
    idx = [j for j in range(1, N+1) if j % 3**a == 0 and j % 3**(a+1) != 0]
    m = sum(W[j] for j in idx)/len(idx)
    print(f"   E[W | v3={a}] = {m:.4f}  (n={len(idx)})")
# 3-free marginal amplitude
free3 = [j for j in range(1, N+1) if j % 3]
Ef = sum(W[j] for j in free3)/len(free3)
print(f"   E[W | 3-free] = {Ef:.4f}; P(W>=w|3-free)/(2/3)^w:",
      [round(sum(1 for j in free3 if W[j] >= w)/(len(free3)*(2/3)**w), 3) for w in (1,2,4,6,8)])

# ---------- F. champions ----------
first = [0]*(maxW+2)
for j in range(1, N+1):
    v = W[j]
    if first[v] == 0: first[v] = j
rec = [0]*(maxW+2); best = 0
for j in range(1, N+1):
    if W[j] > best: best = W[j]; rec[best] = j if rec[best]==0 else rec[best]
DOSS = {20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,27:5215,28:15645,29:46935,30:140805}
match = all(first[w] == DOSS[w] for w in DOSS)
print("F. exact-depth champions match DOSSIER w=20..30:", match)
print("   w: c_w (first W=w), fresh-root, log3(c_w):")
pts = []
for w in range(14, maxW+1):
    c = first[w]; r = c
    while r % 3 == 0: r //= 3
    pts.append((math.log(c, 3), w))
    print(f"     w={w:2d} c_w={c:7d} root={r:7d} v3(c)={round(math.log(c/max(r,1),3)) if r else 0}")
# regression w ~ alpha*log3(c_w)
n = len(pts); sx = sum(p[0] for p in pts); sy = sum(p[1] for p in pts)
sxx = sum(p[0]**2 for p in pts); sxy = sum(p[0]*p[1] for p in pts)
alpha = (n*sxy - sx*sy)/(n*sxx - sx*sx); beta = (sy - alpha*sx)/n
res = sum((alpha*p[0]+beta-p[1])**2 for p in pts)
print(f"   regression w = {alpha:.4f}*log3(c_w) + {beta:.2f}, resid={res:.1f}; 1/log3(3/2)={1/math.log(1.5,3):.4f}")

# ---------- G. extreme value track ----------
def qmax(Ng, q):  # null quantile of max of Ng iid geom(1/3)
    m = math.log(Ng/(-math.log(q)), 3/2.0) - 1
    return m
print("G. running max M(N) vs b_N=log_3.5(N)=lnN/ln(3/2): (null median=b_N-0.09, 90% band [b+1.7,b+6.3])")
for Ng in [10**t for t in (2,3,4,5,6)] + [3**k for k in (5,7,9,11,12)]:
    M = max(W[1:Ng+1]); b = math.log(Ng)/L32
    print(f"   N={Ng:8d} M={M:3d} b_N={b:6.2f} M-b_N={M-b:6.2f}")

# ---------- H. fresh-entry (3-free) census + BC arithmetic ----------
cf = Counter(W[j] for j in free3)
print("H. 3-free exact-depth counts (fresh-entry census), w: count, count/((2/3)N/3*(2/3)^w):")
for w in range(0, 14):
    print(f"   w={w:2d} cnt={cf.get(w,0):7d} norm={cf.get(w,0)/((2/3)*N*(1/3)*(2/3)**w):6.3f}")
# BC sums
H = sum(1.0/j for j in range(2, N+1))
crit = sum((2/3)**(math.log(j,3)/math.log(1.5,3)) for j in range(2, N+1))  # = harmonic
surp = {}
for d in (0.05, 0.2, 0.369, 1.0):
    a = (1/math.log(1.5,3)) + d
    surp[d] = sum((2/3)**(a*math.log(j,3)) for j in range(2, N+1))
N5 = 10**5
crit5 = sum((2/3)**(math.log(j,3)/math.log(1.5,3)) for j in range(2, N5+1))
print(f"   naive-BC at champion slope: N=10^5: {crit5:.2f} -> N=10^6: {crit:.2f} (harmonic H={H:.2f}) DIVERGES")
for d in surp: print(f"   surplus delta={d}: sum(N=10^6)={surp[d]:.3f}")
# six-slot window-law BC sum
tot = 0.0; m = 5
while m < 4000:
    tot += (math.floor(math.log(m,3))+1)*(2/3)**((m*m-4)/8.0); m += 1
print(f"   window-law BC sum sum_m (log3m+1)(2/3)^((m^2-4)/8), m=5..4000 = {tot:.4f}")
# 3^k-level union bound
print("   union bound at N=3^k, level k survivors = 2^k EXACT (all M_k residues <= 3^k): diverges 2^k")
print(f"total time {time.time()-t0:.1f}s")

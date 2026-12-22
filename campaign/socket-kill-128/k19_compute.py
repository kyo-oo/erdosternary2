# K19 — the joint census law (Operation SK-128, Wave K)
# N(W;X) = #{1<=j<=X : depth(j) >= W}, depth(j) = # clean leading ternary digits of j*u*
import numpy as np, time
from math import log, sqrt

t0 = time.time()
# ---------- 1. u* ladder (DOSSIER recipe) ----------
PREC = 50; Mb = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, Mb) * pow(k2, -1, Mb) % Mb
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k%2==1 else -1)) % Mb; k += 1
U = L4 // 3                      # u* mod 3^49
assert U % 9 == 7 and U % 2187 == 664 and U % 3**20 == 235352482
print(f"[u*] ladder OK ({time.time()-t0:.1f}s)")

# ---------- 2. stage-1 depth sieve, j <= 1e7, digits mod 3^25 ----------
D1 = 25; MOD1 = 3**D1; u1 = U % MOD1
J = 10**7
depth = np.zeros(J, dtype=np.int8)
CH = 1 << 21
for lo in range(0, J, CH):
    hi = min(lo+CH, J)
    j = np.arange(lo+1, hi+1, dtype=np.int64)
    cur = (j * u1) % MOD1
    alive = (cur % 3) <= 1
    dep = np.zeros(hi-lo, dtype=np.int8); dep[alive] = 1
    cur //= 3
    for w in range(1, D1):
        alive &= (cur % 3) <= 1
        dep[alive] = w+1
        cur //= 3
    depth[lo:hi] = dep
n25 = int((depth == D1).sum())
print(f"[stage1] max<=25={int(depth.max())} at25={n25} ({time.time()-t0:.1f}s)")

# ---------- 3. stage-2 refine survivors with big ints mod 3^48 ----------
MOD2 = 3**48; u2 = U % MOD2
for i in np.nonzero(depth == D1)[0]:
    jj = int(i) + 1
    rr = (jj * u2) % MOD2 // MOD1
    dd = D1
    while dd < 47 and (rr % 3) <= 1:
        rr //= 3; dd += 1
    depth[i] = dd
maxd = int(depth.max())
print(f"[stage2] refined={n25} maxD@1e7={maxd} ({time.time()-t0:.1f}s)")

# ---------- 4. N(W;X) on grids ----------
depth32 = depth.astype(np.int32)
grid = sorted(set([10**e for e in range(2, 8)] + [3**w for w in range(1, 15)]
                  + [2*3**w for w in range(1, 14)] + [3**(w+1) for w in range(1, 14)]))
NX = {}
for X in grid:
    cnt = np.bincount(depth32[:X], minlength=64)
    NX[X] = np.cumsum(cnt[::-1])[::-1]      # NX[X][w] = #{j<=X : depth>=w}

# census identities
census_ok = all(int(NX[3**w][w]) == 2**w for w in range(1, 15))
triple_ok = all(int(NX[3**(w+1)][w]) == 3*2**w for w in range(1, 14))
double_ok = all(int(NX[2*3**w][w]) == 2**(w+1) for w in range(1, 14))
print(f"[census] N(W;3^W)=2^W (W<=14): {census_ok}; N(W;3^(W+1))=3*2^W (W<=13): {triple_ok}; "
      f"N(W;2*3^W)=2^(W+1) (W<=13): {double_ok}")
print("N(W;1e7) table:", {w: int(NX[10**7][w]) for w in list(range(1, 26)) + [30, 35, 40]})
# closed-form receipt W=1
assert int(NX[10**7][1]) == 10**7 - (10**7 + 1)//3

# locality receipt: depth(j) = depth(j+3^13) on 8.4e6 pairs
loc13 = bool(np.array_equal(depth[:J-3**13], depth[3**13:]))
loc12 = bool(np.array_equal(depth[:J-3**12], depth[3**12:]))
# div3 chain receipt D(3j) = D(j)+1
n3 = J//3
chain_ok = bool((depth[2::3][:n3].astype(np.int16) == depth[:n3].astype(np.int16) + 1).all())
print(f"[receipts] locality w=13: {loc13}, w=12: {loc12}; div3-chain D(3j)=D(j)+1 (j<=3.3e6): {chain_ok}")

# champions: m_w = min{j: depth>=w}, e_w = min{j: depth=w}
m_ch, e_ch = {}, {}
for w in range(1, maxd+1):
    i = int(np.argmax(depth >= w))
    if depth[i] >= w: m_ch[w] = i+1
    i = int(np.argmax(depth == w))
    if depth[i] == w: e_ch[w] = i+1
DOSS = {20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,27:5215,28:15645,29:46935,30:140805}
mtab = {w: (m_ch.get(w), e_ch.get(w), DOSS.get(w)) for w in range(20, 31)}
print("[champions] w: (m_w, e_w, dossier):", mtab)
print("[champions] m_w for w=1..19:", {w: m_ch.get(w) for w in range(1, 20)})

# ---------- 5. survivor tree M_w, w<=22 (each class exactly 2 clean lifts) ----------
def mulmod_vec(a, u, m):
    B = 1 << 20
    a1, a0 = np.divmod(a, B)
    return (a1 * ((B*u) % m) + a0 * u) % m
MW = {0: np.array([0], dtype=np.int64)}
cur = MW[0]
for w in range(1, 23):
    m = 3**w; p = 3**(w-1)
    A = mulmod_vec(cur, U % m, m)
    tbad = (2 - (A // p) % 3) % 3
    ch = np.empty((3, len(cur)), dtype=np.int64)
    keep = np.empty((3, len(cur)), dtype=bool)
    for t in (0, 1, 2):
        ch[t] = cur + t*p
        keep[t] = (t != tbad)
    cur = np.sort(ch[keep])
    MW[w] = cur
    assert len(cur) == 2**w, w
print(f"[tree] |M_w|=2^w verified w<=22 ({time.time()-t0:.1f}s); M_12 head: {MW[12][:8].tolist()}")
assert MW[12][:8].tolist() == [0, 7, 21, 63, 97, 189, 265, 291]
assert all(m_ch[w] == int(MW[w][1]) for w in range(1, 23)), "champion/tree mismatch"
print("[tree] m_w == min positive class of M_w for all w<=22: True")

# exact counting law identity: N(W;X) = 2^W*floor(X/3^W) + C_W(X mod 3^W)
id_ok = True
for W in range(1, 16):
    for X in grid:
        r = X % 3**W
        C = int(np.searchsorted(MW[W], r, side='right')) - 1   # classes in [1..r]
        if int(NX[X][W]) != (X // 3**W) * 2**W + C:
            id_ok = False; print("IDENTITY FAIL", W, X)
print(f"[law] N(W;X) = 2^W*(X div 3^W) + C_W(X mod 3^W) verified on full grid W<=15: {id_ok}")

# ---------- 6. discrepancy D_W and error distribution ----------
print("  w |   D+      D-      D_w    D/2^(w/2)  lnD/w   d*=D/2^w  std(v)  pos%")
rows = []
for w in range(8, 23):
    S = MW[w]; n = len(S); rho = n / 3**w
    C = np.arange(1, n+1, dtype=np.float64)
    vj = C - rho * S.astype(np.float64)                    # value at class points
    ve = C[:-1] - rho * (S[1:].astype(np.float64) - 1)     # value just before next jump
    Dp = float(vj.max()); Dm = float(-min(ve.min(), 0.0))
    D = max(Dp, Dm)
    rows.append((w, Dp, Dm, D))
    print(f" {w:3d} | {Dp:8.1f} {Dm:8.1f} {D:9.1f} {D/2**(w/2):9.2f}  {log(D)/w:.4f}  "
          f"{D/2**w:9.5f} {float(vj.std()):7.1f} {100*float((vj>0).mean()):5.1f}%")
Wf = [r[0] for r in rows]; Yf = [log(r[3]) for r in rows]
b = float(np.polyfit(Wf, Yf, 1)[0])
print(f"[fit] D_w ~ 2^(beta*w): beta = {b/log(2):.4f}   (random-net pred 0.5000; lnD/w table above)")
b2 = float(np.polyfit([r[0] for r in rows], [log(r[3]/sqrt(r[0])) for r in rows], 1)[0])
print(f"[fit] D_w/sqrt(w): slope {b2/log(2):.4f} in beta-units (checks sqrt(w) factor)")
vj22 = np.arange(1, len(MW[22])+1, dtype=np.float64) - (len(MW[22])/3**22)*MW[22].astype(np.float64)
print(f"[error dist w=22] mean={vj22.mean():+.3f} std={vj22.std():.2f} "
      f"min={vj22.min():.1f} max={vj22.max():.1f} frac+={float((vj22>0).mean()):.3f}")

# grid error (mandate W<=15, X=1e2..1e7) + sign structure
print("[grid] W: max|E| over X in {1e2..1e7},  (#pos,#neg) of E:")
for W in range(1, 16):
    Es = [int(NX[X][W]) - X*(2.0**W)/(3.0**W) for X in [10**e for e in range(2, 8)]]
    print(f"   W={W:2d}: A={max(abs(e) for e in Es):8.1f} pos/neg="
          f"{sum(1 for e in Es if e>0)}/{sum(1 for e in Es if e<0)}")

# champions vs (3/2)^w — the extinction heuristic
ws = sorted(m_ch)
rat = [m_ch[w]/(1.5**w) for w in ws if w >= 10]
lws = [log(m_ch[w]) for w in ws if 10 <= w <= maxd]
bm = float(np.polyfit([w for w in ws if 10 <= w <= maxd], lws, 1)[0])
print(f"[champ] m_w/(3/2)^w over w=10..{maxd}: min={min(rat):.2f} max={max(rat):.2f}; "
      f"regression slope ln m_w = {bm:.4f} (ln(3/2)={log(1.5):.4f})")
le = [(w, log(e_ch[w])) for w in range(10, maxd+1) if w in e_ch]
be = float(np.polyfit([x[0] for x in le], [x[1] for x in le], 1)[0])
print(f"[champ] per-level e_w slope: {be:.4f} (M04's 0.524*log2={0.524*log(2):.4f})")
print(f"[done] {time.time()-t0:.1f}s  maxD@1e7={maxd}  N({maxd};1e7)={int(NX[10**7][maxd])} "
      f"N({maxd-1};1e7)={int(NX[10**7][maxd-1])}")

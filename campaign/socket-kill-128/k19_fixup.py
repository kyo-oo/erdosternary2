# K19 fixup: MC baselines, exact drift integral B_w, tail fits, censored locality, tables
import numpy as np, time
from math import log, sqrt

t0 = time.time()
PREC = 50; Mb = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, Mb) * pow(k2, -1, Mb) % Mb
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k%2==1 else -1)) % Mb; k += 1
U = L4 // 3

# sieve (as before)
D1 = 25; MOD1 = 3**D1; u1 = U % MOD1; J = 10**7
depth = np.zeros(J, dtype=np.int8)
for lo in range(0, J, 1<<21):
    hi = min(lo+(1<<21), J)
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
MOD2 = 3**48; u2 = U % MOD2
for i in np.nonzero(depth == D1)[0]:
    jj = int(i)+1; rr = (jj*u2) % MOD2 // MOD1; dd = D1
    while dd < 47 and (rr % 3) <= 1: rr //= 3; dd += 1
    depth[i] = dd
maxd = int(depth.max())

# censored locality: [depth>=W](j) == [depth>=W](j+3^W)
for W in (12, 13):
    dW = int(3**W)
    ok = bool(np.array_equal(depth[:J-dW] >= W, depth[dW:] >= W))
    print(f"[locality] j and j+3^{W} agree on depth>={W} (all {J-dW} pairs): {ok}")

# tree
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
    ch = np.empty((3, len(cur)), dtype=np.int64); keep = np.empty((3, len(cur)), dtype=bool)
    for t in (0,1,2):
        ch[t] = cur + t*p; keep[t] = (t != tbad)
    cur = np.sort(ch[keep]); MW[w] = cur

def stats(S, w):
    n = len(S); rho = n / 3**w
    C = np.arange(1, n+1, dtype=np.float64)
    vj = C - rho*S.astype(np.float64)
    ve = C[:-1] - rho*(S[1:].astype(np.float64) - 1)
    Dp = float(vj.max()); Dm = float(-min(ve.min(), 0.0))
    return Dp, Dm, max(Dp, Dm), float(vj.mean()), float(vj.std()), float((vj > 0).mean())

print("== M_w (socket) vs Monte-Carlo random 2^w-subset of [0,3^w) ==")
print("  w |  Dp     Dm     mean(vj)  std(vj)   || MC: Dp     Dm     mean   std")
rng = np.random.default_rng(7)
mrows = []
for w in range(8, 23):
    Dp, Dm, D, mu, sd, fp = stats(MW[w], w)
    n = len(MW[w]); L = 3**w
    Sm = np.sort(rng.integers(0, L, size=n))
    Dp2, Dm2, D2, mu2, sd2, fp2 = stats(Sm, w)
    mrows.append((w, D, D2, mu, mu2))
    print(f" {w:3d} | {Dp:7.1f} {Dm:7.1f} {mu:+8.2f} {sd:7.2f}   || {Dp2:7.1f} {Dm2:7.1f} "
          f"{mu2:+6.2f} {sd2:7.2f}")

# exact drift integral B_w = mean over r of (C+_W(r) - rho*r)
print("== exact mean-error B_w = (2^(w-1)-1) - (sum of positive classes)/3^w ==")
for w in range(8, 23):
    S = MW[w]; L = 3**w
    B = (2**(w-1) - 1) - float(S[1:].sum()) / L
    Br = ((2**(w-1)) - (len(S)-1)*(L/2)) / L  # random-set expectation ~ 0.5
    print(f"  w={w:2d}: B_w={B:9.2f}  B_w/2^(w/2)={B/2**(w/2):7.3f}  B_w/2^w={B/2**w:8.5f}")
bw = [r[0] for r in mrows]
Bs = {w: (2**(w-1)-1) - float(MW[w][1:].sum())/3**w for w in bw}
wm = max(Bs, key=lambda w: abs(Bs[w]))
print(f"[fit] B_w sign-oscillates: max|B_w| = {abs(Bs[wm]):.1f} (w={wm}); "
      f"pos {sum(1 for b in Bs.values() if b>0)}/{len(Bs)}; max|B_w|/2^(w/2) = "
      f"{max(abs(Bs[w])/2**(w/2) for w in bw):.3f}")

# tail fits for D_w, D+, D-
for lo, hi in ((8, 22), (13, 22), (16, 22)):
    ws = list(range(lo, hi+1))
    Ds = [stats(MW[w], w)[2] for w in ws]
    Dps = [stats(MW[w], w)[0] for w in ws]
    Dms = [stats(MW[w], w)[1] for w in ws]
    fD = np.polyfit(ws, np.log(Ds), 1)[0]/log(2)
    fP = np.polyfit(ws, np.log(Dps), 1)[0]/log(2)
    fM = np.polyfit(ws, np.log(Dms), 1)[0]/log(2)
    print(f"[fit] w={lo}..{hi}: beta(D)={fD:.4f} beta(D+)={fP:.4f} beta(D-)={fM:.4f}")
Ds = {w: stats(MW[w], w)[2] for w in range(8, 23)}
print(f"[bound] max_w D_w/2^(w/2) = {max(Ds[w]/2**(w/2) for w in Ds):.3f}; tail w>=16: "
      f"{max(Ds[w]/2**(w/2) for w in range(16,23)):.3f}")

# error distribution over uniform random r (the mandate's 'error distribution')
for w in (19, 22):
    S = MW[w]; n = len(S); L = 3**w; rho = n/L
    rs = rng.integers(0, L, size=200000)
    Cp = np.searchsorted(S, rs, side='right').astype(np.float64) - 1.0  # classes in [1..r]
    E = Cp - rho*rs
    S2 = np.sort(rng.integers(0, L, size=n))
    rs2 = rng.integers(0, L, size=200000)
    Cp2 = np.maximum(np.searchsorted(S2, rs2, side='right').astype(np.float64) - 1.0, 0.0)
    E2 = Cp2 - rho*rs2
    print(f"[errdist w={w}] M_w: mean={E.mean():+.2f} std={E.std():.2f} frac+={float((E>0).mean()):.3f} "
          f"min={E.min():.1f} max={E.max():.1f} | MC: mean={E2.mean():+.2f} std={E2.std():.2f} "
          f"frac+={float((E2>0).mean()):.3f} max={E2.max():.1f}")

# N(W;10^k) matrix with signed errors
depth32 = depth.astype(np.int32)
print("== N(W;X), X=1e2..1e7 (error vs X*(2/3)^W in parens) ==")
for W in (1, 5, 10, 15, 20, 25):
    row = []
    for X in [10**e for e in range(2, 8)]:
        cnt = np.bincount(depth32[:X], minlength=64)
        cum = np.cumsum(cnt[::-1])[::-1]
        N = int(cum[W]); E = N - X*(2.0**W)/(3.0**W)
        row.append(f"{N}({E:+.1f})")
    print(f"  W={W:2d}: " + "  ".join(row))

# records m_w 31..45 and ratio to (3/2)^w
m_ch = {}
for w in range(1, maxd+1):
    i = int(np.argmax(depth >= w))
    if depth[i] >= w: m_ch[w] = i+1
print("[records] m_w, w=31..45:", {w: m_ch[w] for w in range(31, maxd+1)})
print("[records] m_w/(3/2)^w, w=30..45:", {w: round(m_ch[w]/1.5**w, 3) for w in range(30, maxd+1) if w in m_ch})
lw = [w for w in m_ch if w >= 25]
bm = float(np.polyfit(lw, [log(m_ch[w]) for w in lw], 1)[0])
print(f"[records] slope ln m_w (w=25..{maxd}) = {bm:.4f} vs ln(3/2)={log(1.5):.4f}")
# chain check: which m_w are 7*3^k or 97*3^k etc.
print("[records] m_w w=15..22:", {w: m_ch[w] for w in range(15, 23)}, " (7*3^k chain: 21,63,189,567)")
print(f"[done] {time.time()-t0:.1f}s")

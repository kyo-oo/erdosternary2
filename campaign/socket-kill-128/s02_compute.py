#!/usr/bin/env python3
# S02 — window-surplus closer: within-stream correlation, carry mixing, u* genericity
import math, time
from collections import Counter
t0 = time.time()

# ---------- [A0] u* ladder, PREC=4000 (DOSSIER §1 recipe)
PREC = 4000; M = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M) * pow(k2, -1, M) % M
L4 = 0
for k in range(1, PREC+5):
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M
ustar = L4 // 3
def digs_of(x, n):
    d = []
    for _ in range(n):
        d.append(x % 3); x //= 3
    return d
udig = digs_of(ustar, PREC-10)
assert ''.join(map(str, udig[:60])) == '121022010212101121000120012010002120112102000111102110102201'
N = len(udig)
print(f"[A0] u*: {N} digits, verified vs DOSSIER ({time.time()-t0:.1f}s)")

# ---------- [A1] block statistics vs fair i.i.d. (overlapping), ell=1..6
print("[A1] block chi2 vs fair model (overlapping):")
for ell in range(1, 7):
    cnt = Counter(tuple(udig[i:i+ell]) for i in range(N-ell+1))
    n = N-ell+1; cells = 3**ell; exp = n/cells
    chi2 = (cells-len(cnt))*exp + sum((v-exp)**2/exp for v in cnt.values())
    dev = max(abs(v/n - 3.0**-ell) for v in cnt.values())
    print(f"  ell={ell}: chi2={chi2:9.2f} dof={cells-1:5d} ratio={chi2/(cells-1):6.3f} maxdev={dev:.5f} hit={len(cnt)}/{cells}")
# ---------- [A2] subword complexity ell=1..12
print("[A2] subword complexity p(ell)/max:")
for ell in range(1, 13):
    cs = set(tuple(udig[i:i+ell]) for i in range(N-ell+1))
    mx = min(3**ell, N-ell+1)
    print(f"  p({ell:2d})={len(cs):6d}/{mx:6d} ({len(cs)/mx:.4f})", end="")
    if ell % 3 == 0: print()
print()
# ---------- [A3] u* digit autocorrelation
mu = sum(udig)/N; var = sum((d-mu)**2 for d in udig)/N
rho_u = []
for d in range(1, 16):
    cov = sum((udig[i]-mu)*(udig[i+d]-mu) for i in range(N-d))/(N-d)
    rho_u.append(cov/var)
print("[A3] rho_u(d), d=1..15: " + " ".join(f"{r:+.3f}" for r in rho_u))
print(f"     max|rho_u| = {max(abs(r) for r in rho_u):.4f}; 95% band = {2/math.sqrt(N):.4f}")

# ---------- [B] sieve j<=1e6: S(w), conditional survival R(s|w), deep run-base q1
NN = 10**6; LMAX = 44
MOD = 3**LMAX
uL = ustar % MOD
xs = [0]*((NN+1))
for j in range(1, NN+1):
    xs[j] = (j*uL) % MOD
print(f"[B0] 1e6 products built ({time.time()-t0:.1f}s)")
surv = list(range(1, NN+1))
S = [NN]; w = 0; pw = 1
survivors_at = {}
while surv and w < LMAX-2:
    if w in (12, 16, 20): survivors_at[w] = surv[:]
    nw = []; ap = nw.append
    for j in surv:
        if (xs[j]//pw) % 3 < 2: ap(j)
    surv = nw; w += 1; pw *= 3
    S.append(len(surv))
print("[B1] S(w) w=0..: " + " ".join(str(s) for s in S))
print("[B2] w: S(w), r_w=S/(N(2/3)^w), R(1|w)=[S(w+1)/S(w)]/(2/3):")
for w in range(12, len(S)-1):
    if S[w] == 0: break
    r = S[w]/(NN*(2/3)**w)
    R1 = (S[w+1]/S[w])/(2/3)
    print(f"  w={w:2d} S={S[w]:7d} r_w={r:7.3f} R1={R1:6.3f}")
ws = [w for w in range(16, len(S)) if S[w] > 0]
ys = [math.log(S[w]) for w in ws]
nb = len(ws)
slope = (nb*sum(a*b for a, b in zip(ws, ys)) - sum(ws)*sum(ys))/(nb*sum(a*a for a in ws) - sum(ws)**2)
q1 = math.exp(slope)
print(f"[B3] deep run-base q1_hat (slope lnS(w), w={ws[0]}..{ws[-1]}) = {q1:.4f} (null 0.6667)")
# champion cross-check
for jc in (6111, 4111, 12333, 10363, 31089, 5215, 422415):
    x = xs[jc]; D = 0
    while D < LMAX-2 and (x // 3**D) % 3 < 2: D += 1
    print(f"  D({jc}) = {D}")

# ---------- [C] streams j<=1e5, L=48: clean-indicator + window(W=8) lag stats, run law
NJ = 10**5; L = 48; W8 = 8
u48 = ustar % 3**L
ncc = [0]*L; nlo = [0]*L   # digit-pair sums by lag
wcc = [0]*(L); wt1 = 0; wnpairs = [0]*L
tot1 = 0; npos = 0
runcnt = Counter()
cnum = [0]*10; cden = [0]*10
champ_bits = {}
for j in range(1, NJ+1):
    x = (j*u48) % 3**L
    cl = [0]*L; b = 0
    for p in range(L):
        if x % 3 < 2: cl[p] = 1; b |= (1 << p)
        x //= 3
    tot1 += b.bit_count(); npos += L
    for d in range(1, L):
        ncc[d] += (b & (b >> d)).bit_count()
        nlo[d] += (b & ((1 << (L-d)) - 1)).bit_count()
    # segments + run lengths
    run = [0]*L
    p = 0; segs = []
    while p < L:
        if cl[p]:
            r = 1
            while p+r < L and cl[p+r]: r += 1
            segs.append((p, r))
            for i in range(r): run[p+i] = r-i
            p += r
        else: p += 1
    for (p0, r) in segs:
        for Lam in range(1, r+1): runcnt[Lam] += r-Lam+1
        for k in range(10):
            if k+1 <= r: cden[k] += r-k
            if k+2 <= r: cnum[k] += r-k-1
    x8 = 0
    for p in range(L-7):
        if run[p] >= 8: x8 |= (1 << p)
    wt1 += x8.bit_count()
    for d in range(1, L-W8):
        wcc[d] += (x8 & (x8 >> d)).bit_count()
        wnpairs[d] += L-W8-d+1 if d <= L-W8 else 0
print(f"[C0] pooled clean-digit marginal = {tot1/npos:.5f} (null 0.6667) ({time.time()-t0:.1f}s)")
print("[C1] clean-indicator lag corr rho(d) & window(W=8) corr rhoW(d):")
for d in list(range(1, 13)) + [14, 16, 18, 20]:
    if d >= L: break
    n = NJ*(L-d)
    m = nlo[d]/n
    cc = ncc[d]/n
    rho = (cc - m*m)/(m*(1-m)) if m*(1-m) > 0 else 0
    s = ""
    if d < L-W8 and wnpairs[d] > 0:
        mW = wt1/(NJ*(L-W8))
        ccW = wcc[d]/wnpairs[d]
        rhoW = (ccW - mW*mW)/(mW*(1-mW)) if mW*(1-mW) > 0 else 0
        s = f"  rhoW({d})={rhoW:+.4f} (nW={wnpairs[d]})"
    print(f"  d={d:2d} rho={rho:+.4f}{s}")
print(f"  window marginal P(W8) = {wt1/(NJ*(L-W8)):.6f} vs (2/3)^8 = {(2/3)**8:.6f}")
print("[C2] run law: Lambda, P(run>=Lam), ratio vs (2/3)^Lam, step-base:")
for Lam in range(1, 26):
    if runcnt[Lam] == 0: break
    p = runcnt[Lam]/npos
    rat = p/(2/3)**Lam
    qb = runcnt[Lam]/runcnt[Lam-1] if runcnt[Lam-1] else float('nan')
    print(f"  Lam={Lam:2d} P={p:.3e} ratio={rat:7.3f} q_step={qb:.4f}")
print("[C3] conditional R_k = P(next clean | k consecutive clean) pooled:")
for k in range(0, 10):
    if cden[k] == 0: break
    print(f"  k={k}: R_k = {cnum[k]/cden[k]:.4f} (n={cden[k]})")

# ---------- [D] champion streams L=64 + survivor-set post-break profile
CHAMPS = [7, 21, 63, 189, 567, 679, 2037, 4111, 5215, 6111, 10363, 12333, 15645, 31089,
          36999, 46935, 140805, 422415, 1267245, 2729236, 3495775, 10487325]
L64 = 64; u64 = ustar % 3**L64
print("[D1] champions: j, D(j), max run anywhere in 64, max post-prefix run:")
pool_bits = []
for j in CHAMPS:
    x = (j*u64) % 3**L64
    cl = [1 if (x // 3**p) % 3 < 2 else 0 for p in range(L64)]
    D = 0
    while D < L64 and cl[D]: D += 1
    run = [0]*L64; p = 0
    while p < L64:
        if cl[p]:
            r = 1
            while p+r < L64 and cl[p+r]: r += 1
            for i in range(r): run[p+i] = r-i
            p += r
        else: p += 1
    maxrun = max(run) if run else 0
    post = max(run[D:], default=0)
    print(f"  j={j:9d} D={D:2d} maxrun={maxrun:2d} post-prefix-max={post}")
    b = 0
    for p in range(L64):
        if cl[p]: b |= 1 << p
    pool_bits.append(b)
# pooled champion autocorr
print("[D2] pooled champion clean-indicator rho(d):")
tot = sum(b.bit_count() for b in pool_bits); ntot = len(pool_bits)*L64
for d in range(1, 17):
    cc = sum((b & (b >> d)).bit_count() for b in pool_bits)/(len(pool_bits)*(L64-d))
    lo = sum((b & ((1 << (L64-d)) - 1)).bit_count() for b in pool_bits)/(len(pool_bits)*(L64-d))
    rho = (cc - lo*lo)/(lo*(1-lo)) if lo*(1-lo) > 0 else 0
    print(f"  d={d:2d} rho_champ={rho:+.4f}", end="")
    if d % 4 == 0: print()
print()
# survivor set at w=16 (j<=1e6): post-break recovery profile
sv = survivors_at.get(16, [])
print(f"[D3] survivors of w=16 (j<=1e6): n={len(sv)}; post-break clean rate by offset from break:")
off_num = Counter(); off_den = Counter()
postmax = Counter()
for j in sv:
    x = (j*u48) % 3**L
    cl = [1 if (x // 3**p) % 3 < 2 else 0 for p in range(L)]
    D = 0
    while D < L and cl[D]: D += 1
    for t in range(0, L-D):
        off_den[t] += 1
        if cl[D+t]: off_num[t] += 1
    r = 0; p = D; best = 0
    while p < L:
        if cl[p]:
            r += 1; best = max(best, r); p += 1
        else: r = 0; p += 1
    postmax[min(best, 8)] += 1
print("  offset t: P(digit_{D+t} clean | survived D): " +
      " ".join(f"{off_num[t]/off_den[t]:.3f}" for t in range(0, 14) if off_den[t]))
print("  post-break max-run histogram (capped 8): " + str(dict(sorted(postmax.items()))))

# ---------- [E] carry chain: coalescence, Dobrushin, lambda2, actual carry streams
def coalesce_steps(j, digs, L):
    if j <= 1: return 0
    c1, c2 = 0, j-1
    for p in range(L):
        c1 = (j*digs[p]+c1)//3; c2 = (j*digs[p]+c2)//3
        if c1 == c2: return p+1
    return 999
worst = 0; worstj = 0
for j in range(2, 3001):
    T = coalesce_steps(j, udig, 30)
    ex = T - math.ceil(math.log(j, 3))
    if ex > worst: worst = ex; worstj = j
print(f"[E1] carry coalescence T_co(j) - ceil(log3 j), j=2..3000 on u* digits: max = {worst} at j={worstj}")
sel = [2, 4, 5, 7, 8, 10, 13, 16, 21, 63, 100, 243, 679, 729, 2037]
print("[E2] T_co(j) vs s*=ceil(log3 j): " + " ".join(f"j{j}:{coalesce_steps(j, udig, 30)}/{math.ceil(math.log(j,3))}" for j in sel))
# Dobrushin coefficient (exact, small j)
def dobrushin(j):
    if j < 2: return 0.0
    laws = []
    for c in range(j):
        d = Counter((j*a+c)//3 for a in range(3))
        laws.append({k: v/3 for k, v in d.items()})
    best = 0
    for c1 in range(j):
        for c2 in range(c1+1, j):
            keys = set(laws[c1]) | set(laws[c2])
            tv = 0.5*sum(abs(laws[c1].get(k, 0)-laws[c2].get(k, 0)) for k in keys)
            best = max(best, tv)
    return best
print("[E3] Dobrushin delta_j (max TV over carry pairs), small j: " +
      " ".join(f"j{j}:{dobrushin(j):.3f}" for j in [2, 3, 4, 5, 7, 8, 9, 10, 13, 16, 20]))
# spectral gap via numpy for j<=36 and champions <=2037
try:
    import numpy as np
    def lam2(j):
        K = np.zeros((j, j))
        for c in range(j):
            for a in range(3):
                K[c, (j*a+c)//3] += 1/3
        ev = np.linalg.eigvals(K)
        ev = sorted(ev, key=lambda z: -abs(z))
        return abs(ev[1]) if len(ev) > 1 else 0.0
    print("[E4] |lambda_2(j)| of carry chain: " +
          " ".join(f"j{j}:{lam2(j):.3f}" for j in [2, 3, 4, 5, 7, 8, 9, 10, 13, 16, 21, 27, 63, 100, 243]))
    print("     champions: " + " ".join(f"j{j}:{lam2(j):.3f}" for j in [679, 2037]))
except Exception as e:
    print("[E4] numpy fail:", e)
# actual carry process on u* digits for champions: autocorrelation of carries
print("[E5] actual carry stream c_p for champions: mean, first-lag autocorr, digit corr with b_p:")
for j in [7, 679, 2037, 4111, 3495775]:
    Lc = 60
    cs = [0]*(Lc+1)
    for p in range(Lc):
        cs[p+1] = (j*udig[p]+cs[p])//3
    cm = sum(cs)/len(cs)
    cv = sum((c-cm)**2 for c in cs)/len(cs)
    ac1 = sum((cs[i]-cm)*(cs[i+1]-cm) for i in range(Lc-1))/(Lc-1)
    print(f"  j={j:8d} carry_mean={cm:8.2f} rho_c(1)={ac1/cv if cv else 0:+.3f} carry_range=[{min(cs)},{max(cs)}] (j={j})")

# ---------- [F] BC arithmetic with measured constants
print("[F] BC: theta_c(q)=ln3/|ln q| (critical window coefficient), sums at 1e6:")
for q in [2/3, 0.65, 0.63, 0.62, 0.60, 0.55]:
    th = math.log(3)/abs(math.log(q))
    ssum = sum(q**(2.7095*math.log(j, 3)) for j in range(1, 10**6+1))
    print(f"  q={q:.4f} theta_c={th:.4f} (margin {2.7095-th:+.4f})  Sum_{{j<=1e6}} q^(2.7095 log3 j) = {ssum:.2f}")
kap = 1 + 2*sum(max(0.0, (ncc[d]/(NJ*(L-d))) - (tot1/npos)**2)/((tot1/npos)*(1-tot1/npos)) for d in range(1, L) if d < L)
print(f"[F2] integrated autocorr kappa (pooled, j<=1e5) = {kap:.4f}")
print(f"done {time.time()-t0:.1f}s")

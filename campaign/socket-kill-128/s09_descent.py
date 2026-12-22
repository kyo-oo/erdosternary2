# S09 — near-integer descent chain: ancestor NI profiles + address-integer lexicon census
import random, math, time, statistics
t0 = time.time(); random.seed(909)

PREC = 161; M = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M) * inv(k2, M) % M
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 else -1)) % M; k += 1
ustar = L4 // 3
assert ustar % 3**20 == 235352482, "u* recipe mismatch"
U = pow(ustar, -1, M)
W = 80; MW = 3**W
pow3 = [3**i for i in range(PREC + 10)]
print(f"[{time.time()-t0:5.1f}s] u* ladder ok (mod 3^161); U = u*^-1")

def clean_depth(j, win=W):
    s = j*ustar % MW; d = 0
    for i in range(win):
        if (s//pow3[i]) % 3 == 2: break
        d += 1
    return d

# top-10 champions = envelope ladder w=17..31 (K22 door-B list; M-INTEL/DOSSIER table)
champs = [189, 567, 679, 2037, 4111, 5215, 15645, 46935, 140805, 422415]
D = {c: clean_depth(c) for c in champs}
print("champion depths D:", D)
assert [D[c] for c in champs] == [17,18,19,20,22,27,28,29,30,31], "depth table mismatch"
assert 189 == 27*7 and 422415 == 81*5215 and 140805 == 27*5215
print("D(7) =", clean_depth(7), "(189 = 27*7 ray); 422415 = 81*5215 ok")
for t in range(9): assert clean_depth(3**t*679) == 19 + t
print("descendant ray D(3^t*679) = 19+t verified for t<=8  [banked K22 s2]")

CAP = 10**6
def ni_bounded(x, win):                     # NI(x;CAP) = max{v<=win : x mod 3^v < CAP}
    val = x % pow3[12]; v = 12              # 3^12 < CAP always ok
    while v < win:
        nv = val + ((x//pow3[v]) % 3)*pow3[v]
        if nv < CAP: val = nv; v += 1
        else: return v
    return win

def v3int(n):
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v

def ancestor_chain(j, kmax=45):             # a_k = (j - U*E_k)/3^k, E_k = j*u* mod 3^k
    S = j*ustar % MW; out = []
    for kk in range(kmax+1):
        Ek = S % pow3[kk]; mod = pow3[W+kk]
        t = (j - (U % mod)*Ek) % mod
        assert t % pow3[kk] == 0             # exact 3-adic division
        out.append(t // pow3[kk])
    return out

panel = []
for c in champs:
    ch = ancestor_chain(c); tc = v3int(c)
    for k, ak in enumerate(ch):
        panel.append((c, k, ni_bounded(ak, W), k <= D[c], k <= tc, ak))
print(f"[{time.time()-t0:5.1f}s] panel: {len(panel)} (champion,level) points, k<=45, W=80")
print("v3(champions):", {c: v3int(c) for c in champs})

print("\n== CLIFF STRUCTURE (NI_0..NI_6 per champion) ==")
for c in champs:
    nis = [p[2] for p in panel if p[0] == c]
    print(f"  m={c:6d} D={D[c]:2d} v3={v3int(c)}  NI[0..6]={nis[:7]}")

post = [(c,k,ni) for (c,k,ni,inM,integ,ak) in panel if not integ]
vals = [x[2] for x in post]; n = len(vals)
mk_ = sum(x[1] for x in post)/n; mv = sum(vals)/n
beta = sum((x[1]-mk_)*(v-mv) for x,v in zip(post,vals)) / sum((x[1]-mk_)**2 for x in post)
alpha = mv - beta*mk_
resid = [v-(alpha+beta*x[1]) for x,v in zip(post,vals)]
se = math.sqrt(sum(r*r for r in resid)/(n-2)/sum((x[1]-mk_)**2 for x in post))
print("\n== POST-CLIFF PROFILE (k > v3(m)) ==")
print(f"n={n} mean={statistics.mean(vals):.2f} sd={statistics.stdev(vals):.2f} min={min(vals)} max={max(vals)}")
print(f"OLS: NI = {alpha:.3f} {beta:+.5f}*k  (slope SE {se:.5f}) -> NO decay (chance floor log3(CAP)=12.56)")
hist = {}
for v in vals: hist[v] = hist.get(v, 0) + 1
print("NI histogram:", dict(sorted(hist.items())))
thr = 1.881/3  # P(NI>=13|random)=CAP/3^13=0.627 etc
import math as _m
for cut in (14, 16, 18):
    obs = sum(1 for v in vals if v >= cut)/n
    ch_ = min(1.0, CAP/3**cut)
    print(f"P(NI>={cut}) observed {obs:.4f} vs chance {ch_:.4f}")
inM  = [p[2] for p in panel if p[3] and not p[4]]
outM = [p[2] for p in panel if not p[3] and not p[4]]
print(f"in-M(post-cliff, k<=D) mean {statistics.mean(inM):.2f} (n={len(inM)}) | out-of-M (k>D) mean {statistics.mean(outM):.2f} (n={len(outM)})")
drops = {}
for c in champs:
    nis = [p[2] for p in panel if p[0] == c]
    for k in range(v3int(c)+1, len(nis)-1):
        d = nis[k]-nis[k+1]; drops[d] = drops.get(d, 0) + 1
print("per-level drop dist:", dict(sorted(drops.items())))
hit = tot = 0
for c in champs:
    nis = [p[2] for p in panel if p[0] == c]
    for k in range(v3int(c)+1, len(nis)-1):
        if nis[k] >= 15:
            tot += 1
            if nis[k+1] >= nis[k]-1: hit += 1
print(f"cascade: P(NI_(k+1) >= NI_k - 1 | NI_k >= 15) = {hit}/{tot} = {hit/tot if tot else 0:.3f}; uncond P(NI>=14)={sum(1 for v in vals if v>=14)/n:.4f}")

# funnel receipt on panel: a_k in M-shadow => matched m has D(m) >= min(v, D(c)-k)
bad = chk = zero = 0; best_hits = []
for (c,k,ni,inM,integ,ak) in panel:
    if integ or ni < 13: continue
    m = ak % pow3[ni]
    if m == 0: zero += 1; continue
    chk += 1
    if clean_depth(m) < min(ni, D[c]-k): bad += 1
    if ni >= 16: best_hits.append((c,k,ni,m,clean_depth(m)))
print(f"funnel check on panel: {chk} matches m<CAP, {bad} violations (expect 0); zero-spine matches: {zero}")
print("high-NI hits (m,k,NI,matched m,D(m)):", best_hits[:12])

rb = [ni_bounded(random.randrange(MW), W) for _ in range(4000)]
print(f"\nrandom Z_3 baseline NI: mean {statistics.mean(rb):.2f} max {max(rb)} (theory mean 12.94, chance-max over 4000 ~ {12.56+_m.log(4000*1.881,3):.1f})")

# ---- ADDRESS-INTEGER LEXICON CENSUS ----
WM = 45; MWc = 3**WM; Uc = U % MWc
def census_run(L):
    if 2**L <= 100000: masks = range(2**L); N = 2**L; samp = False
    else: N = 100000; masks = [random.getrandbits(L) for _ in range(N)]; samp = True
    cnt = {}; tot = 0; best = (-1, None); bestm = None; nz = 0
    for mk in masks:
        if mk == 0: nz += 1; continue   # trivial point 0 (socket's allowed integer)
        E = 0; mm = mk; i = 0
        while mm:
            if mm & 1: E += pow3[i]
            mm >>= 1; i += 1
        x = Uc*E % MWc
        v = ni_bounded(x, WM)
        tot += v; cnt[v] = cnt.get(v, 0) + 1
        if v > best[0]: best = (v, mk); bestm = x % pow3[v]
    return N-nz, samp, tot/(N-nz), cnt, best, bestm

print("\n== ADDRESS CENSUS (x = U*addr, addr in {0,1}^L, tail 0; NI vs CAP=10^6; zero addr excluded) ==")
census_out = {}
for L in [12, 14, 16, 18, 20]:
    N, samp, mn, cnt, best, bestm = census_run(L)
    tail = {v: cnt[v] for v in range(20, 32) if cnt.get(v)}
    cmax = _m.log(N*CAP, 3)
    census_out[L] = (N, mn, best[0], cnt)
    print(f"L={L:2d} N={N}{'samp' if samp else 'full'} mean={mn:.2f} max={best[0]} chance-max=log3(N*CAP)={cmax:.1f} tail>=20:{tail}")
    if bestm and best[0] >= 20:
        print(f"   best addr (LSB-first) {best[1]:020b} matched m={bestm} D(m)={clean_depth(bestm)} (funnel: need >= {best[0]})")

print("\n== CHAMPION DICTIONARY: NI(U*addr_L(m)), addr_L = m*u* mod 3^L ==")
deltas = []
for c in champs:
    for L in range(12, D[c]+1):
        addr = (c*ustar) % pow3[L]
        assert all((addr//pow3[i]) % 3 in (0,1) for i in range(L)), "address not clean"
        x = Uc*addr % MWc
        v = ni_bounded(x, WM)
        assert v >= L, f"dictionary lower bound failed m={c} L={L}"
        deltas.append(v-L)
        if L >= D[c]-1:
            m = x % pow3[v]
            print(f"  m={c:6d} D={D[c]:2d} L={L:2d}: NI={v} (NI-L={v-L}, matched m<CAP: {m<CAP})")
print(f"dictionary delta NI-L over all (m,L): mean {statistics.mean(deltas):.2f} max {max(deltas)} min {min(deltas)} n={len(deltas)}")

# exact lexicon law: #addr(L) with NI>=v = 2^(L-v) * #{r in M_v: 0<r<CAP} (v>=13, zero-spine +2^(L-v))
print("\n== LEXICON LAW CHECK (full census L=16 vs M_v counts) ==")
Ms = {0}; Mcnt = {}
for v in range(1, 21):
    Ms = {(3*r) % pow3[v] for r in Ms} | {(U % pow3[v] + 3*r) % pow3[v] for r in Ms}
    assert len(Ms) == 2**v
    Mcnt[v] = sum(1 for r in Ms if 0 < r < CAP)
print("#{r in M_v, 1<=r<10^6}:", {v: Mcnt[v] for v in range(13, 21)}, "(= #{m<10^6 clean to v})")
N, samp, mn, cnt16, best, bestm = census_run(16)
for v in [13, 14, 15, 16]:
    law = 2**(16-v)*(Mcnt[v] + 1) - 1             # + zero-spine prefix 0^v, minus all-zero addr
    obs = sum(c for vv, c in cnt16.items() if vv >= v)
    print(f"v={v}: law={law} observed={obs} ratio={obs/law:.4f}")

# envelope slope (kill-shape arithmetic)
ws = [D[c] for c in champs]; es = champs[:]
lns = [_m.log(e) for e in es]
mw = sum(ws)/10; ml = sum(lns)/10
b = sum((w-mw)*(l-ml) for w, l in zip(ws, lns))/sum((w-mw)**2 for w in ws)
pred = [ml + b*(w-mw) for w in ws]
ss_res = sum((l-p)**2 for l, p in zip(lns, pred)); ss_tot = sum((l-ml)**2 for l in lns)
print(f"\nenvelope: ln env(w) slope = {b:.4f} (R^2={1-ss_res/ss_tot:.3f}); log3-slope {b/_m.log(3):.4f} vs log3(3/2)={_m.log(1.5,3):.4f}; log3(sqrt3)={0.5*_m.log(3,3):.4f}")
print(f"subexp kill threshold: exp env (log3-slope>0 i.o.) => socket; measured slope {b/_m.log(3):.3f} > 0 (trend only)")
print(f"\n[{time.time()-t0:5.1f}s] DONE")

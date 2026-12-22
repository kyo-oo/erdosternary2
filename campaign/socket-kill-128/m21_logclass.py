#!/usr/bin/env python3
# S21 — THE LOG-CLASS EXPERIMENT (Operation SK-128, Wave S)
# Family: alpha_q = log(q)/3 in Z_3 (q = 3t+1; q=4 -> u*).  Question: is the
# approximation exponent a ~ log_{3/2}3 = 2.7095 a LOG-CLASS LAW or u*-specific?
import math, time, random
t0 = time.time()
P = 131; M = 3**P
LN3 = math.log(3); GEN_A = LN3/math.log(1.5); GEN_S = 1/math.log(1.5)

def inv(a): return pow(a, -1, M)

def logq(q):  # 3-adic log of q = 1+3s, valuation-aware ladder mod 3^131
    x = q-1; e = 0; x2 = x
    while x2 % 3 == 0: x2 //= 3; e += 1
    L = 0; k = 1
    while True:
        kk = k; vk = 0
        while kk % 3 == 0: kk //= 3; vk += 1
        vt = e*k - vk
        if vt >= P+8: break
        tm = pow(x2, k, M)*inv(kk) % M
        tm = tm*pow(3, vt, M) % M
        if k % 2 == 0: tm = M - tm
        L = (L + tm) % M
        k += 1
    return L, e  # log(q), v3(q-1)

def exp3v(x):  # 3-adic exp, v3(x)>=1, mod 3^131 (3-power tracked analytically)
    v = 0; xx = x
    while xx % 3 == 0: xx //= 3; v += 1
    E = 1; u = 1; vt = 0; k = 1
    while True:
        add = v; kk = k
        while kk % 3 == 0: kk //= 3; add -= 1
        vt += add
        if vt >= P+8: break
        u = u*xx % M * inv(kk) % M
        E = (E + pow(3, vt, M)*u) % M
        k += 1
    return E

def sieve(alpha, N, prec, cps=()):
    MOD = 3**prec; a = alpha % MOD
    x = 0; best = 0; recs = []; cnt = [0]*(prec+1)
    W = {}; cpl = sorted(set(cps)); ci = 0; nc = len(cpl)
    for j in range(1, N+1):
        x += a
        if x >= MOD: x -= MOD
        if x % 3 == 2:
            if ci < nc and j == cpl[ci]: W[j] = best; ci += 1
            continue
        y = x // 3; d = 1
        while d < prec and y > 0:
            if y % 3 == 2: break
            y //= 3; d += 1
        if y == 0: d = prec  # all remaining digits are 0 (clean) -> cap
        cnt[d] += 1
        if d > best: best = d; recs.append((j, d))
        if ci < nc and j == cpl[ci]: W[j] = best; ci += 1
    return recs, W, cnt

def sfx(cnt):  # S[L] = #{1<=j<=N: depth>=L}
    S = [0]*(len(cnt)+2)
    for L in range(len(cnt)-1, 0, -1): S[L] = S[L+1] + cnt[L]
    return S

def fit_range(cnt, N, Llo, Lhi, cmin=50, cmax=5000):
    S = sfx(cnt)
    pts = [(L, math.log(S[L])) for L in range(Llo, Lhi+1) if cmin <= S[L] <= cmax]
    if len(pts) < 5: return None
    n = len(pts); mx = sum(p[0] for p in pts)/n; my = sum(p[1] for p in pts)/n
    sxx = sum((p[0]-mx)**2 for p in pts)
    sxy = sum((p[0]-mx)*(p[1]-my) for p in pts)
    sl = sxy/sxx
    res2 = sum((p[1]-(my+sl*(p[0]-mx)))**2 for p in pts)/(n-2)
    sd = math.sqrt(res2/sxx)
    lam = -sl; a = LN3/lam; sda = LN3/lam**2*sd
    return lam, a, sda, len(pts)

def fit_census(cnt, N):  # complete-period zone: L <= log_3(N/20)
    Lhi = int(math.log(N/20, 3))
    return fit_range(cnt, N, 2, Lhi, cmin=30, cmax=N)

def fit_ext(cnt, N):  # extinction zone: L > log_3 N (pure BC face)
    Llo = int(math.ceil(math.log(N, 3)))+1
    return fit_range(cnt, N, Llo, 45, cmin=50, cmax=5000)

def fit_champ(recs, jmin=100):
    pts = [(math.log(j), d) for j, d in recs if j >= jmin]
    if len(pts) < 4: return float('nan'), float('nan')
    n = len(pts); mx = sum(p[0] for p in pts)/n; my = sum(p[1] for p in pts)/n
    sxx = sum((p[0]-mx)**2 for p in pts); syy = sum((p[1]-my)**2 for p in pts)
    sxy = sum((p[0]-mx)*(p[1]-my) for p in pts)
    return sxy/sxx*LN3, LN3*syy/sxy

def fit_dec(Wd):  # decades ONLY (exclude 3^k checkpoints)
    ks = sorted(k for k in Wd if k >= 100 and k % 10 == 0)
    pts = [(math.log(k), Wd[k]) for k in ks]
    if len(pts) < 3: return float('nan')
    n = len(pts); mx = sum(p[0] for p in pts)/n; my = sum(p[1] for p in pts)/n
    sxx = sum((p[0]-mx)**2 for p in pts); sxy = sum((p[0]-mx)*(p[1]-my) for p in pts)
    return sxy/sxx*LN3

def census_check(alpha, v, Lmax=12):  # v = v3(alpha)
    N = 3**Lmax - 1
    recs, Wd, cnt = sieve(alpha, N, Lmax)
    for L in range(1, Lmax+1):
        tot = sum(cnt[L:]) + 1  # +1 for n=0 (clean at every level)
        if tot*3**L % 3**Lmax: return False, (L, 'nonint')
        c_true = tot*3**L // 3**Lmax
        exp_ = 2**L if v == 0 else (3**L if L <= v else 3**v*2**(L-v))
        if c_true != exp_: return False, (L, c_true, exp_)
    return True, None

def corr_partial(alpha, N=10**4, D=7):
    MOD = 3**D; a = alpha % MOD; x = 0
    arrs = [[] for _ in range(D)]
    for n in range(N):
        x += a
        if x >= MOD: x -= MOD
        y = x
        for i in range(D):
            arrs[i].append(y % 3 != 2); y //= 3
    mx = 0.0; arg = None
    for w in range(D):
        Aw = arrs[w]; sw = sum(Aw)
        if sw in (0, N): continue  # degenerate (non-unit alpha: forced-clean digits)
        for vv in range(w+1, D):
            Av = arrs[vv]; sv = sum(Av)
            if sv in (0, N): continue
            sab = sum(1 for i in range(N) if Aw[i] and Av[i])
            pw = sw/N; pv = sv/N
            c = (sab/N - pw*pv)/math.sqrt((pw-pw*pw)*(pv-pv*pv))
            if abs(c) > mx: mx = abs(c); arg = (w, vv, round(c, 4))
    return mx, arg

def pair_census(alpha, V=8):  # full-period joint clean census, units only
    MOD = 3**(V+1); a = alpha % MOD; x = 0
    both = [[0]*(V+1) for _ in range(V+1)]
    for n in range(MOD):
        x += a
        if x >= MOD: x -= MOD
        y = x; cl = []
        for i in range(V+1):
            cl.append(y % 3 != 2); y //= 3
        for w in range(V):
            if cl[w]:
                for vv in range(w+1, V+1):
                    if cl[vv]: both[w][vv] += 1
    bad = [(w, vv, both[w][vv], 4*3**(vv-1)) for w in range(V) for vv in range(w+1, V+1)
           if both[w][vv] != 4*3**(vv-1)]
    return len(bad) == 0, bad[:3]

def t3dig(x, n):  # first n ternary digits
    ds = []
    for _ in range(n):
        ds.append(x % 3); x //= 3
    return ds

MEMBERS = [4, 7, 10, 13, 16, 22, 25, 28, 31, 34, 40, 49]
CPS = [10**k for k in range(2, 7)]

print("="*100)
print("S21 LOG-CLASS EXPERIMENT — family a_q = log(q)/3, q=3t+1 (q=4 -> u*)")
print("generic targets: slope s = 1/ln(3/2) = %.4f ; exponent a = ln3/ln(3/2) = %.4f" % (GEN_S, GEN_A))
print("="*100)

# ---------- build family + dual-engine checks ----------
fam = {}
for q in MEMBERS:
    L, e = logq(q)
    assert L % 3 == 0, q
    alpha = L // 3
    ok = (exp3v(L) - q) % 3**(P-10) == 0
    fam[q] = dict(e=e, v=e-1, alpha=alpha, exp_ok=ok)
    print("q=%-3d v3(q-1)=%d  alpha%%9=%d  exp(3*alpha)=q mod 3^121: %s"
          % (q, e, alpha % 9, ok))

# u* receipts
u = fam[4]['alpha']
print("u* receipt: alpha_4 mod 3^20 =", u % 3**20, "(DOSSIER: 235352482)",
      "MATCH" if u % 3**20 == 235352482 else "MISMATCH")
dig = t3dig(u, 60); s = ''.join(map(str, dig))
print("u* digits[0..59]:", s)
print("  DOSSIER match:", s == "121022010212101121000120012010002120112102000111102110102201")

# ---------- main family runs ----------
print("\n" + "-"*100)
print("FAMILY RUNS (N=1e6; q=4 also 1e7). depth(j)=#leading ternary digits of j*alpha in {0,1}")
res = {}
for q in MEMBERS:
    alpha = fam[q]['alpha']; v = fam[q]['v']
    N = 10**7 if q == 4 else 10**6
    cps = list(CPS) + ([10**7] if q == 4 else [])
    if q == 4:
        cps += [3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441]
    t1 = time.time()
    recs, Wd, cnt = sieve(alpha, N, 50, cps)
    fbc = fit_census(cnt, N); fbe = fit_ext(cnt, N)
    ac1, ac2 = fit_champ(recs)
    ad = fit_dec({k: Wd[k] for k in Wd})
    cc, cbd = census_check(alpha, v)
    cmx, carg = corr_partial(alpha)
    res[q] = dict(recs=recs, W=Wd, fbc=fbc, fbe=fbe, ac1=ac1, ac2=ac2, ad=ad,
                  cc=cc, cmx=cmx, N=N, cnt=cnt)
    lamc, ac, sdc, _ = fbc; lame, ae, sde, _ = fbe
    print("q=%-3d v=%d census:%s lamCens=%.4f aExt=%.3f±%.3f aRec=%.2f aCh=%.2f "
          "aDec=%.2f W(1e5)=%d W(1e6)=%d maxCorr=%.3f [%.0fs]"
          % (q, v, "EXACT" if cc else str(cbd), lamc, ae, sde, ac1, ac2, ad,
             Wd.get(10**5, -1), Wd.get(10**6, -1), cmx, time.time()-t1))

# u* deep receipts
r4 = res[4]
S4 = sfx(r4['cnt'])
print("\nu* survivor table L:|S_L| vs 1e7*(2/3)^L (independence face, L=13..30):")
for L in range(13, 31):
    pred = 10**7*(2/3)**L
    print("   L=%2d  S=%7d  pred=%9.1f  ratio=%.3f" % (L, S4[L], pred, S4[L]/pred))
print("\nu* receipts: W(3^k), k=1..12 =", [r4['W'].get(3**k, None) for k in range(1, 13)],
      "(banked: 2,14,15,16,17,19,20,27,28,29,30,31)")
print("u* decades W(1e2..1e7) =", [r4['W'].get(10**k) for k in range(2, 8)],
      "(banked M11: 16,19,27,29,31,45)")
print("u* records vs banked champions:",
      [(j, d) for j, d in r4['recs'] if 10**3 <= j <= 10**7 and d >= 20][:14])
print("  (banked w=20..30: 2037,6111,4111,12333,36999,10363,31089,5215,15645,46935,140805)")

# ---------- shift theorem: non-unit members q=10 (v=1), q=28 (v=2) ----------
print("\n" + "-"*100)
print("NORMALIZATION SHIFT (alpha = 3^v * beta, beta unit): depth_alpha = v + depth_beta")
for q in (10, 28):
    e = fam[q]['e']; L, _ = logq(q); beta = L // 3**e
    recs, Wb, cnt = sieve(beta, 10**6, 50, CPS)
    shifts = [res[q]['W'][k] - Wb[k] for k in CPS]
    print("q=%d (v=%d): W_alpha - W_beta at 1e2..1e6 = %s  (expect all %d)  %s"
          % (q, e-1, shifts, e-1, "THEOREM OK" if shifts == [e-1]*5 else "FAIL"))

# ---------- random-unit null band ----------
print("\n" + "-"*100)
print("RANDOM-UNIT NULL BAND (10 units, N=1e6, same estimators)")
random.seed(2121)
nulls = []
for i in range(10):
    ds = [random.choice((1, 2))] + [random.randrange(3) for _ in range(49)]
    val = sum(d*3**k for k, d in enumerate(ds))
    recs, Wn, cnt = sieve(val, 10**6, 50, CPS)
    fbe = fit_ext(cnt, 10**6); fbc = fit_census(cnt, 10**6); ac1, ac2 = fit_champ(recs)
    nulls.append((fbe[1], fbe[2], fbc[1], ac2, Wn.get(10**5), Wn.get(10**6)))
for i, (ab, sab, acb, ac2, w5, w6) in enumerate(nulls):
    print("  null%d: a_ext=%.3f±%.3f a_cens=%.3f a_ch=%.2f W(1e5)=%d W(1e6)=%d"
          % (i, ab, sab, acb, ac2, w5, w6))
import statistics
nab = [x[0] for x in nulls]; nac = [x[3] for x in nulls]
print("  NULL BAND: a_ext mean=%.3f sd=%.3f ; a_ch mean=%.3f sd=%.3f ; W(1e6) mean=%.1f sd=%.1f"
      % (statistics.mean(nab), statistics.stdev(nab), statistics.mean(nac),
         statistics.stdev(nac), statistics.mean([x[5] for x in nulls]),
         statistics.stdev([x[5] for x in nulls])))

# ---------- exception hunt: full scan t=1..33 at N=1e5 ----------
print("\n" + "-"*100)
print("EXCEPTION HUNT: all q=3t+1, t=1..33 (N=1e5) — a_bulk + W (v = shift inflates W only)")
outl = []
for t in range(1, 34):
    q = 3*t+1; L, e = logq(q); alpha = L // 3
    recs, Wx, cnt = sieve(alpha, 10**5, 45, [10**5])
    fbe = fit_ext(cnt, 10**5); fbc = fit_census(cnt, 10**5)
    ac1, ac2 = fit_champ(recs)
    outl.append((q, e-1, fbe[1] if fbe else float('nan'),
                 fbe[2] if fbe else float('nan'),
                 fbc[1] if fbc else float('nan'), Wx[10**5]))
for q, v, ab, sab, acb, w5 in outl:
    flag = " <== OUTLIER" if abs(ab - GEN_A) > 0.35 else ""
    print("  q=%-3d v=%d  a_ext=%.3f±%.3f  a_cens=%.3f  W(1e5)=%d%s"
          % (q, v, ab, sab, acb, w5, flag))

# ---------- independence: exact pair census on units ----------
print("\n" + "-"*100)
print("FULL-PERIOD PAIR CENSUS #{n<3^(v+1): digit_w,digit_v both != 2} == 4*3^(v-1)?")
for q in (4, 7, 25):
    ok, bad = pair_census(fam[q]['alpha'])
    print("  q=%d: %s %s" % (q, "ALL 36 PAIRS EXACT" if ok else "FAIL", bad if bad else ""))

# ---------- aggregate ----------
print("\n" + "-"*100)
print("CLASS VERDICT NUMBERS")
famb = [(q, res[q]['fbe'][1], res[q]['fbe'][2]) for q in MEMBERS]
wts = [1/s**2 for _, _, s in famb]
mw = sum(a*w for (_, a, _), w in zip(famb, wts))/sum(wts)
sw = math.sqrt(1/sum(wts))
print("family a_ext (N=1e6, 12 members): weighted mean = %.4f ± %.4f  [generic 2.7095]"
      % (mw, sw))
print("family spread: min=%.3f (q=%d)  max=%.3f (q=%d)"
      % (min(famb, key=lambda x: x[1])[1], min(famb, key=lambda x: x[1])[0],
         max(famb, key=lambda x: x[1])[1], max(famb, key=lambda x: x[1])[0]))
nm, ns = statistics.mean(nab), statistics.stdev(nab)
zs = [(q, (a-nm)/ns) for q, a, _ in famb]
print("z-scores vs null band (a_ext):", " ".join("q%d:%+.1f" % (q, z) for q, z in zs))
print("max |z| = %.2f  (family inside null band if < ~2.5)" % max(abs(z) for _, z in zs))
print("lamCens family mean = %.5f  [ln(3/2) = %.5f]" %
      (statistics.mean([res[q]['fbc'][0] for q in MEMBERS]), math.log(1.5)))
print("champion-face (Gumbel-noisy) family: a_dec mean=%.2f sd=%.2f ; a_ch mean=%.2f sd=%.2f"
      % (statistics.mean([res[q]['ad'] for q in MEMBERS]),
         statistics.stdev([res[q]['ad'] for q in MEMBERS]),
         statistics.mean([res[q]['ac2'] for q in MEMBERS]),
         statistics.stdev([res[q]['ac2'] for q in MEMBERS])))
print("u* a_ext (N=1e7 run) = %.4f ± %.4f" % (res[4]['fbe'][1], res[4]['fbe'][2]))
# div3-chain receipt (any alpha): depth(3^k j) = k + depth(j)
la, _ = logq(4)
for jj in (1, 2, 5, 7):
    ds = []
    for k in range(0, 5):
        recs, _, _ = sieve(la//3, (jj*3**k)+1, 20, ())
        ds.append(max(d for j, d in recs if j == jj*3**k))
    print("div3-chain u*: j=%d depths(k=0..4)=%s deltas=%s" % (jj, ds, [ds[i+1]-ds[i] for i in range(4)]))
print("TOTAL RUNTIME %.0fs" % (time.time()-t0))

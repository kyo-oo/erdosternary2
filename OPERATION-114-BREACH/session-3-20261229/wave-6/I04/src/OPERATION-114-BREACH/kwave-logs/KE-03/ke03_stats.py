#!/usr/bin/env python3
# KE-03 — STATISTICS + EXTREME VALUE THEORY under dependence + honest heuristic.
# (a) D-distribution vs geometric(1/3): chi-square GOF + KS (reference), per face + pooled.
# (b) Record process max_{m<=M} D vs 2 + log_{1.5}(M); Monte-Carlo under the exact
#     tree dependence (lazy random forbidden-trit tree below level 11, forced-zero
#     geometric tail above), 2000 replicates per face.
# (c) Depletion profile A_t(M) = #{m<=M: D>=t+2} vs M(2/3)^t + MC quantiles (deep t).
# (d) Tail-death census vs exact model sum.
# (e) Zero-corridor lemma verification (m = 3^t k, m = 1+3^t k).
# (f) Honest heuristic: E[# counterexamples] = sum (2/3)^(span-1), mpmath.
# (g) limsup analysis: (D-2)/log3(m) at records vs theoretical 1/log3(3/2)=2.7095.
import sys, time, pickle, math
import numpy as np
from mpmath import mp, mpf, power as mpow, log as mlog, floor as mfloor

mp.dps = 60
T0 = time.time()
LOG = open('/home/z/breach-reports/K-work/KE-03/ke03_stats.log', 'w')
def log(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n'); LOG.flush()

with open('/home/z/breach-reports/K-work/KE-03/ke03_census.pkl', 'rb') as f:
    C = pickle.load(f)
LO, HI, D0, D1, PARENT = C['LO'], C['HI'], C['D0'], C['D1'], C['PARENT']
N = HI - LO + 1
d0 = np.array(D0, dtype=np.int64)
d1 = np.array(D1, dtype=np.int64)
ms = np.arange(LO, HI + 1, dtype=np.int64)

log('=' * 100)
log('KE-03 STATISTICS — m in [5,100000], both faces')

# ---------------- (a) distribution vs geometric(1/3) ----------------
log('-' * 100)
log('(a) MARGINAL LAW: P(D=d) =? (1/3)(2/3)^(d-2)  [exact at class level by N_t = 2^t tree law]')
from scipy.stats import chi2 as chi2dist
for name, dd in (('sigma=0', d0), ('sigma=1', d1), ('pooled', np.concatenate([d0, d1]))):
    n = len(dd)
    log('  %s (n=%d): mean=%.4f var=%.4f min=%d max=%d'
        % (name, n, dd.mean(), dd.var(), dd.min(), dd.max()))
    # chi-square on d = 2..16, tail >= 17
    bins = list(range(2, 17))
    obs = [int((dd == b).sum()) for b in bins] + [int((dd >= 17).sum())]
    exp = [n * (1.0 / 3.0) * (2.0 / 3.0) ** (b - 2) for b in bins]
    exp.append(n * (2.0 / 3.0) ** 15)
    X2 = sum((o - e) ** 2 / e for o, e in zip(obs, exp))
    dof = len(obs) - 1
    pval = chi2dist.sf(X2, dof)
    log('    chi-square bins d=2..16 + (>=17): X2=%.2f df=%d p=%.4f' % (X2, dof, pval))
    log('    d :  obs    exp')
    for b, o, e in zip(bins + ['>=17'], obs, exp):
        log('    %-4s %6d %8.1f' % (str(b), o, e))
    # KS (reference; discrete data -> asymptotic p approximate)
    from scipy.stats import kstest
    def cdf_geo(x):
        x = np.asarray(x, dtype=float)
        # F(d) = 1 - (2/3)^(d-2) for d>=2
        return 1.0 - (2.0 / 3.0) ** (np.maximum(np.floor(x), 2) - 2)
    ks = kstest(dd.astype(float), cdf_geo)
    log('    KS statistic=%.5f  asymptotic p=%.4f  [discrete data: reference only]' % (ks.statistic, ks.pvalue))

# joint independence of the two faces
both_deep = int(((d0 >= 6) & (d1 >= 6)).sum())
p_ind = float(((d0 >= 6).mean()) * ((d1 >= 6).mean()))
log('  cross-face: P(D0>=6)=%.4f P(D1>=6)=%.4f product=%.5f observed joint=%.5f (n=%d)'
    % ((d0 >= 6).mean(), (d1 >= 6).mean(), p_ind, both_deep / N, N))

# ---------------- (b) record process + MC under exact dependence ----------------
log('-' * 100)
log('(b) RECORD PROCESS: max_{m<=M} D_sigma(m) vs model 2 + log_{1.5}(M); MC under dependence')
LOG3 = math.log(3.0)
def logbase(b, x):
    return math.log(x) / math.log(b)

Mgrid = [10, 30, 100, 300, 1000, 3000, 10000, 20000, 50000, 100000]
log('  %8s | %10s %10s | %10s %10s | %10s' % ('M', 'obs max s0', 'obs max s1', 'model 2+log1.5M', 'MC med s0', 'MC med s1'))
MC = {}
rng = np.random.default_rng(20250801)
TSHARE = 11                    # levels 0..10 shared below (3^11=177147 > 10^5)
# precompute class arrays and trits
cls = [ (ms % (3**t)) for t in range(TSHARE) ]
def trits_of(t):
    return (ms // (3**t)) % 3
TR = [ trits_of(t) for t in range(TSHARE) ]
# MC replicates
REPS = 2000
mc_max0 = np.zeros(REPS); mc_max1 = np.zeros(REPS)
mc_A = {t: np.zeros(REPS) for t in (20, 22, 24, 25, 26, 28, 30, 32, 34)}
for sigma in (0, 1):
    for r in range(REPS):
        # draw forbidden trits for every class node at levels 0..10
        J = [rng.integers(0, 3, size=3**t) for t in range(TSHARE)]
        alive = np.ones(N, dtype=bool)
        death = np.full(N, -1, dtype=np.int64)
        for t in range(TSHARE):
            hit = alive & (J[t][cls[t]] == TR[t])
            death[hit] = t
            alive &= ~hit
        # tail: forced-zero path above level 10: geometric(1/3) per level
        nsurv = int(alive.sum())
        if nsurv:
            u = rng.random(nsurv)
            g = 1 + (np.log(u) / math.log(2.0 / 3.0)).astype(np.int64)
            death[alive] = TSHARE - 1 + g
        dmc = death + 2
        mx = int(dmc.max())
        if sigma == 0: mc_max0[r] = mx
        else: mc_max1[r] = mx
        for t in mc_A:
            mc_A[t][r] = int((dmc >= t + 2).sum())
    obs = d0 if sigma == 0 else d1
    q = np.percentile if False else np.quantile
    mmax = mc_max0 if sigma == 0 else mc_max1
    log('  sigma=%d MC over %d reps: max D distribution: mean=%.2f sd=%.2f quantiles 5%%=%.0f 25%%=%.0f 50%%=%.0f 75%%=%.0f 95%%=%.0f max=%.0f'
        % (sigma, REPS, mmax.mean(), mmax.std(), np.quantile(mmax, .05), np.quantile(mmax, .25),
           np.quantile(mmax, .5), np.quantile(mmax, .75), np.quantile(mmax, .95), mmax.max()))
    obsmax = int(obs.max())
    pmc = float((mmax >= obsmax).mean())
    log('  sigma=%d observed max = %d ; P(MC max >= observed) = %.3f' % (sigma, obsmax, pmc))

log('  record table:')
for M in Mgrid:
    k = M - LO + 1
    m0 = int(d0[:k].max()); m1 = int(d1[:k].max())
    mdl = 2 + logbase(1.5, M)
    q0 = np.quantile(mc_max0, .5); q1 = np.quantile(mc_max1, .5)
    log('  %8d | %10d %10d | %10.2f | %10.0f %10.0f' % (M, m0, m1, mdl, q0, q1))

# record lists + limsup ratio
log('  record points (m, D, (D-2)/log3(m)) vs theoretical limsup ratio 1/log3(3/2) = %.4f:' % (1.0 / (math.log(1.5) / math.log(3))))
for sigma, dd in ((0, d0), (1, d1)):
    recs = []; cur = 0
    for i in range(N):
        if dd[i] > cur:
            cur = int(dd[i]); recs.append((int(ms[i]), cur))
    log('    sigma=%d: %s' % (sigma, ', '.join('(%d,%d,%.2f)' % (m, v, (v - 2) / (math.log(m) / LOG3)) for m, v in recs)))

# ---------------- (c) depletion profile A_t(M) ----------------
log('-' * 100)
log('(c) DEPLETION PROFILE A_t(M) = #{m in [5,10^5]: D_sigma(m) >= t+2} vs M(2/3)^t:')
log('  %4s | %12s %12s | %12s %12s | %s' % ('t', 'obs s0', 'M(2/3)^t', 'obs s1', 'model', 'MC 90% range s0/s1'))
for t in list(range(0, 25)) + [26, 28, 30, 32, 34]:
    o0 = int((d0 >= t + 2).sum()); o1 = int((d1 >= t + 2).sum())
    ex = N * (2.0 / 3.0) ** t
    if t in mc_A:
        lo0, hi0 = np.quantile(mc_A[t], .05), np.quantile(mc_A[t], .95)
        log('  %4d | %12d %12.2f | %12d %12.2f | [%.1f, %.1f]' % (t, o0, ex, o1, ex, lo0, hi0))
    else:
        log('  %4d | %12d %12.2f | %12d %12.2f |' % (t, o0, ex, o1, ex))

# ---------------- (d) tail-death census ----------------
log('-' * 100)
log('(d) TAIL-DEATH CENSUS: #{m: D_sigma(m) - 2 > L(m)} (survived all own choice levels):')
Larr = np.array([int(math.log(m, 3)) for m in ms], dtype=np.int64)
# exact floor(log3 m)
Larr = (np.array(ms, dtype=object) is not None) * 0
Lv = np.zeros(N, dtype=np.int64)
for i, m in enumerate(ms):
    l = 0
    while m >= 3 ** (l + 1): l += 1
    Lv[i] = l
for sigma, dd in ((0, d0), (1, d1)):
    tailcount = int(((dd - 2) > Lv).sum())
    model = float(sum((2.0 / 3.0) ** (int(l) + 1) for l in Lv))
    log('  sigma=%d: observed tail deaths = %d (%.3f%%) ; model sum = %.1f' %
        (sigma, tailcount, 100.0 * tailcount / N, model))
    # distribution of D - 2 - L for tail deaths (how far beyond the trit reach)
    over = (dd - 2) - Lv
    log('    excess (D-2-L) among tail deaths: mean=%.2f max=%d' %
        (over[(dd - 2) > Lv].mean() if tailcount else 0, over.max()))

# ---------------- (e) zero-corridor lemma ----------------
log('-' * 100)
log('(e) ZERO-CORRIDOR LEMMA: m = 3^t k (class 0) and m = 1 + 3^t k (class 1, sigma=1): D >= t+2')
log('  (provable: class 0 resp. 1 in S_t^sigma for all t since 4^0=1 / 4^4=256 quiet)')
log('  %4s | %16s %16s %16s %16s' % ('t', 'D_0(3^t)', 'D_1(3^t)', 'D_0(2*3^t)', 'D_1(1+3^t)'))
POW3 = [3**p for p in range(0, 66)]
MODS = [3**(p + 1) for p in range(64)]
def first2(K, cap=60):
    for p in range(cap):
        if pow(4, K, MODS[p]) // POW3[p] == 2:
            return p
    return None
for t in range(0, 11):
    v00 = first2(3 * POW3[t]) if 3 * POW3[t] > 0 else None
    v10 = first2(3 * POW3[t] + 1)
    v01 = first2(3 * 2 * POW3[t])
    v11 = first2(3 * (1 + POW3[t]) + 1)
    log('  %4d | %16s %16s %16s %16s   (floor: >= t+2 = %d)' % (t, v00, v10, v01, v11, t + 2))
    assert (v00 is None or v00 >= t + 2) and (v10 is None or v10 >= t + 2)
    assert (v01 is None or v01 >= t + 2) and (v11 is None or v11 >= t + 2)
log('  all floors verified: D_sigma(3^t k) >= t+2 (k=1,2), D_1(1+3^t) >= t+2 — PROVABLE corridors')

# ---------------- (f) honest heuristic ----------------
log('-' * 100)
log('(f) HONEST HEURISTIC: E[# counterexamples m>=5, both faces] = sum_m sum_sigma (2/3)^(span(4^K)-1):')
log34 = mlog(4) / mlog(3)
def span(K):
    return int(mfloor(K * log34)) + 1
tot = mpf(0)
terms = {}
for m in range(5, 30000):
    for sigma in (0, 1):
        K = 3 * m + sigma
        w = power = mpow(mpf(2) / 3, span(K) - 1)
        tot += w
        terms[(m, sigma)] = w
r = mpow(mpf(2) / 3, 3 * log34)     # per-m step ratio ~ (2/3)^(3.7856)
tail_est = terms[(29999, 1)] * r / (1 - r)   # geometric tail from m=30000
log('  partial sum m=5..29999 (both faces) = %s' % mp.nstr(tot, 6))
log('  geometric tail estimate m>=30000   = %s' % mp.nstr(tail_est, 4))
log('  TOTAL expected counterexamples over all m >= 5 = %s' % mp.nstr(tot + tail_est, 4))
# conditional on the verified wall m <= 20000 (KD-01) and this census (m <= 100000)
w20001 = terms.get((20000, 0), mpow(mpf(2) / 3, span(60001) - 1))
# sum_{m>=20001}: approximately w at m=20001 / (1-r)
c1 = mpow(mpf(2) / 3, span(3 * 20001) - 1) / (1 - r)
c2 = mpow(mpf(2) / 3, span(3 * 100001) - 1) / (1 - r)
log('  E[# cx with m > 20000]  ~ (2/3)^(span-1) at m=20001 / (1-r) = %s  (= 10^%.1f)' % (mp.nstr(c1, 4), mlog(c1, 10)))
log('  E[# cx with m > 100000] ~ %s  (= 10^%.1f)' % (mp.nstr(c2, 4), mlog(c2, 10)))
# decomposition identity check: choice x tail = (2/3)^(L+1) * (2/3)^(span-2-L) = (2/3)^(span-1)
log('  decomposition: P = (2/3)^(L(m)+1) [EXACT class-averaged] x (2/3)^(span-2-L(m)) [heuristic tail]')
log('                = (2/3)^(span(m)-1); the L(m) factors cancel — self-consistent.')
# global K-level view (all powers, not just the two faces)
log('  K-level view (all K>=5 incl. r=2 face): E[# quiet powers 4^K] = sum_K (2/3)^(span-1):')
totK = mpf(0)
for K in range(5, 3000):
    totK += mpow(mpf(2) / 3, span(K) - 1)
rK = mpow(mpf(2) / 3, log34)
log('    partial K=5..2999 = %s ; + tail ~ %s ; total ~ %s'
    % (mp.nstr(totK, 4), mp.nstr(totK * 0 + mpow(mpf(2) / 3, span(3000) - 1) * rK / (1 - rK), 4),
       mp.nstr(totK + mpow(mpf(2) / 3, span(3000) - 1) * rK / (1 - rK), 4)))

# ---------------- (g) near-threat counts ----------------
log('-' * 100)
log('(g) THRESHOLD COUNTS (both faces pooled) vs model 2*10^5*(2/3)^(d-2):')
for thr in (20, 23, 25, 27, 28, 30, 31, 32, 36):
    obs = int((d0 >= thr).sum() + (d1 >= thr).sum())
    ex = 2 * N * (2.0 / 3.0) ** (thr - 2)
    log('  D >= %2d: observed %3d   model %8.2f' % (thr, obs, ex))

log('-' * 100)
log('TOTAL TIME %.1fs' % (time.time() - T0))
LOG.close()

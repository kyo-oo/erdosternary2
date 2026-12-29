#!/usr/bin/env python3
# KE-03 addendum: MC record-vs-M curves under exact tree dependence (per-M medians/quantiles)
import numpy as np, math, pickle
N = 100000 - 5 + 1
ms = np.arange(5, 100001, dtype=np.int64)
TSHARE = 11
cls = [ (ms % (3**t)) for t in range(TSHARE) ]
TR = [ (ms // (3**t)) % 3 for t in range(TSHARE) ]
Mgrid = [10, 30, 100, 300, 1000, 3000, 10000, 20000, 50000, 100000]
kidx = {M: M - 5 + 1 for M in Mgrid}
rng = np.random.default_rng(114514)
REPS = 400
res = {0: {M: [] for M in Mgrid}, 1: {M: [] for M in Mgrid}}
resmax = {0: [], 1: []}
for sigma in (0, 1):
    for r in range(REPS):
        J = [rng.integers(0, 3, size=3**t) for t in range(TSHARE)]
        alive = np.ones(N, dtype=bool)
        death = np.full(N, -1, dtype=np.int64)
        for t in range(TSHARE):
            hit = alive & (J[t][cls[t]] == TR[t])
            death[hit] = t
            alive &= ~hit
        ns = int(alive.sum())
        if ns:
            u = rng.random(ns)
            death[alive] = TSHARE - 1 + 1 + (np.log(u) / math.log(2.0/3.0)).astype(np.int64)
        dmc = death + 2
        run = -10
        for M in Mgrid:
            k = kidx[M]
            loc = dmc[:k].max()
            res[sigma][M].append(int(loc))
        resmax[sigma].append(int(dmc.max()))
    print('sigma=%d:' % sigma)
    for M in Mgrid:
        a = np.array(res[sigma][M])
        print('  M=%7d: MC median=%2.0f  [5%%..95%%: %2.0f..%2.0f]  model 2+log1.5(M)=%6.2f'
              % (M, np.median(a), np.quantile(a,.05), np.quantile(a,.95), 2 + math.log(M)/math.log(1.5)))
    a = np.array(resmax[sigma])
    print('  full-range max: median=%.0f [5%%..95%%: %.0f..%.0f]' % (np.median(a), np.quantile(a,.05), np.quantile(a,.95)))

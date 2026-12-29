#!/usr/bin/env python3
"""Analysis of census_*.npz: coverage by order, distribution of r(K), max r(K) by decade.
Usage: python3 -I analyze.py"""
import sys, os, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import core as c

HERE = os.path.dirname(os.path.abspath(__file__))
files = sorted(glob.glob(os.path.join(HERE, 'census_*_*.npz')), key=lambda f: int(os.path.basename(f).split('_')[1]))
rK = np.concatenate([np.load(f)['rK'] for f in files])
f2 = np.concatenate([np.load(f)['f2'] for f in files])
sma = np.concatenate([np.load(f)['smax'] for f in files])
nda = np.concatenate([np.load(f)['ndec'] for f in files])
Ks = 5 + np.arange(len(rK))
X = int(Ks[-1]) + 1
N = len(rK)
print(f'loaded {N} exponents, K = 5..{X - 1}')

has_dec = nda > 0
ND = ~has_dec
print(f'no decomposition: {ND.sum()} ({ND.mean():.6f}); all are K=2 mod 3: {np.all((Ks[ND] % 3) == 2)}')
print(f'with decomposition but r(K) undefined (no 2 found): {np.sum(has_dec & (rK < 0))}   <- counterexample candidates if > 0')
print(f'first2 >= 64 (capped 999): {np.sum(f2 >= 64)}')
r = rK.copy()
r[r < 0] = 0
val, cnt = np.unique(r, return_counts=True)
print('distribution of r(K) (0 = no decomposition):')
tot_dec = has_dec.sum()
for v, ct in zip(val, cnt):
    tag = 'ND' if v == 0 else ''
    print(f'   r={v:>3}: {ct:>8}  all={ct / N:.6f}  of-decomposable={ct / tot_dec:.6f}  {tag}')
cum = {R: np.mean((rK >= 1) & (rK <= R)) for R in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 30)}
print('cumulative coverage (fraction of ALL K in [5,X) killed at order <= R):')
for R, v in cum.items():
    print(f'   R={R:>2}: {v:.6f}')
print(f'killed at some order: {np.mean(rK >= 1):.6f};  1 - ND density = {1 - ND.mean():.6f}')
mx = int(r.max())
where = Ks[r == mx]
print(f'max r(K) = {mx} at K = {where.tolist()[:10]} (count {len(where)})')
print('\nby decade: X, ND, cov<=1, cov<=2, cov<=3, cov<=4, cov<=6, cov<=10, killed-any, max r, K at max r, first2 there, smax there, ndec there')
for Xd in [10, 100, 1000, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8]:
    if Xd > X:
        break
    m = Ks < Xd
    rr = r[m]
    mxd = int(rr.max())
    wm = np.where(m)[0][rr == mxd]
    kk = Ks[wm]
    print(f'  {Xd:>9}: ND={np.mean(rr == 0):.4f}  ' + '  '.join(f'{np.mean((rr >= 1) & (rr <= R)):.4f}' for R in (1, 2, 3, 4, 6, 10))
          + f'  any={np.mean(rr >= 1):.5f}  maxr={mxd:>2} at K={kk[:3].tolist()}  f2={f2[wm[:3]].tolist()} smax={sma[wm[:3]].tolist()} ndec={nda[wm[:3]].tolist()}')
print('\nmax r(K) among K < X for X = 3^m (finer):')
for mpow in range(2, 16):
    Xd = 3 ** mpow
    if Xd > X:
        break
    m = Ks < Xd
    rr = r[m]
    mxd = int(rr.max())
    wm = np.where(m)[0][rr == mxd]
    print(f'   X=3^{mpow}={Xd:>8}: max r = {mxd:>2} at K = {Ks[wm[0]]}, f2 = {f2[wm[0]]}, smax = {sma[wm[0]]}, ndec = {nda[wm[0]]}')
print('\nrecord holders (running max of r(K)):')
rec = -1
for i in np.argsort(Ks):
    if r[i] > rec:
        rec = int(r[i])
        print(f'   K={Ks[i]:>9} r={rec:>2} f2={f2[i]:>3} smax={sma[i]} ndec={nda[i]} dec={c.decomp(int(Ks[i]))}')
print('\nfor K with r(K) >= 10: K, r, f2, smax, ndec, (f2+1)/(smax+1)')
sel = np.where(r >= 10)[0]
for i in sel[np.argsort(-r[sel])][:25]:
    print(f'   K={Ks[i]:>9} r={r[i]:>2} f2={f2[i]:>3} smax={sma[i]} ndec={nda[i]} ratio={(f2[i] + 1) / (sma[i] + 1):.2f}')
print(f'count r>=10: {len(sel)}, r>=15: {np.sum(r >= 15)}, r>=20: {np.sum(r >= 20)}')

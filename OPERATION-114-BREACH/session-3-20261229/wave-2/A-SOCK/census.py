#!/usr/bin/env python3
"""Task 3 census: r(K) for K = 5..X via the oracle + Theorem VR (rK_fast), cross-checked against the direct
prediction computation on a subrange.  Checkpoints per chunk of 10^6 into census_<chunk>.npz.
Usage: python3 -I census.py Xmax [chunk]"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import core as c

HERE = os.path.dirname(os.path.abspath(__file__))
Xmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 6
CH = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 6
LIM = 64

# validity tables NE[s][r] (exact) for s <= 20, r <= 160
NE = [[0] * 200] + [[0] * 200 for _ in range(20)]
for s in range(1, 21):
    for r in range(1, 160):
        NE[s][r] = c.Nval_exact(r, s)


def rK_table(K, f2):
    best = None
    for (s, a, j) in c.decomp(K):
        ne = NE[s]
        for r in range(1, 160):
            if ne[r] > f2:
                if best is None or r < best:
                    best = r
                break
    return best


def run_chunk(k0, k1, crosscheck):
    n = k1 - k0
    rK = np.full(n, -1, dtype=np.int16)
    f2a = np.full(n, -1, dtype=np.int16)
    sma = np.zeros(n, dtype=np.int8)
    nda = np.zeros(n, dtype=np.int8)
    U = c.ustar_robust(80)
    mism = 0
    x = pow(4, k0 - 1, 3 ** LIM)          # after the first multiply-by-4 below this is 4^k0
    M = 3 ** LIM
    t0 = time.time()
    for i in range(n):
        K = k0 + i
        x = x * 4 % M
        d = c.digits_low(x, LIM)
        if 2 in d:
            f2 = d.index(2)
        else:
            f2 = c.first_two(K, 300)
            print('NO 2 below position', LIM, 'K =', K, 'extended first2 =', f2, flush=True)
            if f2 is None:
                f2 = 999
        dec = c.decomp(K)
        nda[i] = len(dec)
        sma[i] = max((s for (s, a, j) in dec), default=0)
        r = rK_table(K, f2)
        if r is not None:
            rK[i] = r
        f2a[i] = min(f2, 999)
        if crosscheck and K <= 30000:
            rd, det = c.rK_direct(K, U, rmax=100)
            if rd != r:
                mism += 1
                print('MISMATCH', K, rd, r, det, flush=True)
    dt = time.time() - t0
    print(f'chunk {k0}..{k1}: {dt:.1f}s ({1e6 * dt / n:.1f} us/K), direct/fast mismatches {mism}', flush=True)
    np.savez(os.path.join(HERE, f'census_{k0}_{k1}.npz'), rK=rK, f2=f2a, smax=sma, ndec=nda)
    return mism


if __name__ == '__main__':
    k0 = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    cc = k0 == 5
    while k0 < Xmax:
        k1 = min(Xmax, k0 + CH)
        fn = os.path.join(HERE, f'census_{k0}_{k1}.npz')
        if os.path.exists(fn):
            print('skip', fn)
        else:
            run_chunk(k0, k1, cc)
        cc = False
        k0 = k1

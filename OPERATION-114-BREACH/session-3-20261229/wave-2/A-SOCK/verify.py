#!/usr/bin/env python3
"""Task 2: verify Theorem VR (exactness + sharpness of order-r predictions) against the oracle, on a labelled range.
Usage: python3 -I verify.py Kmax rmax
Checks per (K, decomposition, r):
  (i)  digits of P_r at positions < Nval_exact(r,s) equal the oracle digits (exactness);
  (ii) digit of P_r at position Nval_exact(r,s) differs from the oracle unless the entering terms cancel:
       oracle[N] == (P_r[N] + sum_{k in E_r} delta_k) mod 3, delta_k = (c^k u_k^{-1}) mod 3, c = j mod 3 (sharpness law);
  (iii) rK computed from predictions == rK computed from the oracle via Nval_exact."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core as c

Kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
rmax = int(sys.argv[2]) if len(sys.argv) > 2 else 6
LIM = c.Nval(rmax, 14) + 2
U = c.ustar_robust(LIM + 2)


def uk(k):
    p = 1
    for i in range(2, k + 1):
        m = i
        while m % 3 == 0:
            m //= 3
        p *= m
    return p


t0 = time.time()
nK = ndec = nchk = ndig = nfail = nlaw_fail = nwrong_at_N = ncancel = 0
nfail_list = []
mism = 0
hist_r = {}
edge_cases = 0
for K in range(5, Kmax + 1):
    dec = c.decomp(K)
    nK += 1
    od = c.oracle_digits(K, LIM)
    f2 = od.index(2) if 2 in od else None
    rdir, det = c.rK_direct(K, U, rmax=200)
    rfast = c.rK_fast(K, f2, rmax=400) if f2 is not None else None
    if rdir != rfast:
        mism += 1
        if mism < 5:
            print('MISMATCH direct/fast', K, rdir, rfast, det, f2)
    if rdir is not None:
        hist_r[rdir] = hist_r.get(rdir, 0) + 1
    for (s, a, j) in dec:
        n = s + 1
        ndec += 1
        for r in range(1, rmax + 1):
            Nx = c.Nval_exact(r, s)
            if Nx != c.Nval(r, s):
                edge_cases += 1
            P, _ = c.predict(a, s, j, r, U, extra=1)
            d = c.digits_low(P % 3 ** Nx, Nx)
            if d != od[:Nx]:
                nfail += 1
                if len(nfail_list) < 5:
                    nfail_list.append((K, s, a, j, r, Nx))
            nchk += 1
            ndig += Nx
            if Nx + 1 <= LIM:
                m, E = c.entering_set(r, n)
                assert n + m == Nx and all(c.vk(k, n) == m for k in E)
                dl = sum(pow(j, k, 3) * pow(uk(k) % 3, -1, 3) for k in E) % 3
                pN = (P // 3 ** Nx) % 3
                if od[Nx] != (pN + dl) % 3:
                    nlaw_fail += 1
                if od[Nx] == pN:
                    ncancel += 1
                else:
                    nwrong_at_N += 1
print(f'range K=5..{Kmax}, r=1..{rmax}, LIM={LIM}')
print(f'K with >=1 decomposition: {sum(1 for K in range(5, Kmax+1) if c.decomp(K))}; decompositions: {ndec}')
print(f'(i) exactness: {nchk} (decomposition, r) checks, {ndig} digit comparisons, failures: {nfail} {nfail_list}')
print(f'(ii) sharpness law failures: {nlaw_fail}; prediction wrong at position N: {nwrong_at_N}, cancelled (right at N): {ncancel}')
print(f'    cases with Nval_exact != Nval (edge of validity): {edge_cases}')
print(f'(iii) rK direct vs fast mismatches: {mism}')
print('histogram r(K):', dict(sorted(hist_r.items(), key=lambda kv: kv[0])))
print(f'{time.time() - t0:.1f}s')

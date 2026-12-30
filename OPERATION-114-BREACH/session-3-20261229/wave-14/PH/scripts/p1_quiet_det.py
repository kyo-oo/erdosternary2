#!/usr/bin/env python3
"""exact-integer scan of targets (1),(3): consecutive-cell determinants on the quiet band of 4^K"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ph_lib import d, c, det, quiet_len

lo, hi = 1, 400
n1 = nsum = nfail1 = nfail3 = nfailsharp = 0
maxsum = -10 ** 9
minsum = 10 ** 9
maxratio = -10
dist = {-1: 0, 0: 0, 1: 0}
distv = {0: 0, 1: 0, 2: 0}   # det=+1 cells (C,d,d') ; det=-1 ; det=0
for K in range(lo, hi + 1):
    R = 4 ** K
    L, nd = quiet_len(K)          # rows 0..L-1 are quiet (L = first2 or nd)
    P = L - 1                      # quiet prefix 0..P
    if P < 0:
        continue
    v = [(c(R, p), d(R, p)) for p in range(P + 2)]   # need d_{P+1}? no: only rows <= P
    v = v[:P + 1]
    s = 0
    for p in range(P):             # consecutive pairs (v_p, v_{p+1}), p+1 <= P
        u, w = v[p], v[p + 1]
        D = det(u, w)
        n1 += 1
        dist[D] = dist.get(D, 0) + 1
        if D not in (-1, 0, 1):
            nfail1 += 1
        # decided by the move table: D = C_p * d_{p+1} - d_p (uses C_{p+1} = d_p)
        if D != u[0] * w[1] - u[1]:
            nfail1 += 1
        s += D
    nsum += 1
    if s > P:
        nfail3 += 1
    if s > 1 - d(R, 0):
        nfailsharp += 1
    maxsum = max(maxsum, s)
    minsum = min(minsum, s)
print('K in [%d,%d]: quiet prefixes (P>=0): %d ; consecutive quiet pairs: %d' % (lo, hi, nsum, n1))
print('det distribution over quiet consecutive pairs:', dist)
print('failures of |det|<=1 / move-table formula:', nfail1)
print('failures of  sum <= P (rows):', nfail3, ' | failures of sharp bound sum <= 1 - d_0:', nfailsharp)
print('max sum over K:', maxsum, ' min sum:', minsum)

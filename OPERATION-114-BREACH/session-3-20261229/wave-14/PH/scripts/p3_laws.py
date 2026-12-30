#!/usr/bin/env python3
"""exact-integer verification of the PH laws on the cell lattice (general R and powers 4^K).
Laws (R, quiet prefix 0..P means digit3 R q <> 2 for all q <= P):
 L2  p+1 <= P : det(v_p, v_{p+1}) = C_p d_{p+1} - d_p
 L3  p+1 <= P : det in {-1,0,1}
 L4  kernel: det = 0 <-> C_p d_{p+1} = d_p ;  det = 1 <-> (C_p,d_p,d_{p+1}) = (1,0,1) ;
     det = -1 <-> d_p = 1 and not (C_p = 1 and d_{p+1} = 1)
 L5  quiet cells: det(u,w) = 0 <-> u = w or u = (0,0) or w = (0,0)
 L6  P >= 1 : detSum + d_0 + d_1 <= d_P
 L7  -P <= detSum <= P
 L8  powers: detSum <= 0 for P >= 1
 L9  exit (first digit 2 at f >= 2): det(v_{f-1}, v_f) = 2 d_{f-2} - d_{f-1} ; = 2 <-> cell (1,0) at f-1 ;
     parity(det) = carry4 R f ;  SURVIVE <-> det even ; DESTROY <-> det odd ; f = 1: det(v_0,v_1) = -d_0
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ph_lib import d, c, det, out

Q = [(0, 0), (1, 0), (0, 1), (1, 1)]
cnt = {}
def hit(k):
    cnt[k] = cnt.get(k, 0) + 1

# L5 (pure cell lattice)
for u in Q:
    for w in Q:
        hit('L5 pairs')
        if (det(u, w) == 0) != (u == w or u == (0, 0) or w == (0, 0)):
            hit('L5 FAIL')

def check_R(R):
    # quiet prefix length
    f = 0
    while d(R, f) != 2:
        f += 1
        if R // 3 ** f == 0 and d(R, f) != 2:
            f = None
            break
    P = (f - 1) if f is not None else 10 ** 6
    P = min(P, 12)              # rows beyond are also quiet if f is None
    s = 0
    for p in range(P):          # p+1 <= P
        u, w = (c(R, p), d(R, p)), (c(R, p + 1), d(R, p + 1))
        D = det(u, w)
        hit('L2 pairs')
        if D != u[0] * w[1] - u[1]:
            hit('L2 FAIL')
        if D not in (-1, 0, 1):
            hit('L3 FAIL')
        if (D == 0) != (u[0] * w[1] == u[1]):
            hit('L4a FAIL')
        if (D == 1) != ((u[0], u[1], w[1]) == (1, 0, 1)):
            hit('L4b FAIL')
        if (D == -1) != (u[1] == 1 and not (u[0] == 1 and w[1] == 1)):
            hit('L4c FAIL')
        s += D
    if P >= 1:
        hit('L6 cases')
        if s + d(R, 0) + d(R, 1) > d(R, P):
            hit('L6 FAIL')
        if not (-P <= s <= P):
            hit('L7 FAIL')
    # L9 exit
    if f is not None and f >= 2:
        u, w = (c(R, f - 1), d(R, f - 1)), (c(R, f), d(R, f))
        D = det(u, w)
        hit('L9 cases')
        if D != 2 * d(R, f - 2) - d(R, f - 1):
            hit('L9 FAIL')
        if (D == 2) != ((c(R, f - 1), d(R, f - 1)) == (1, 0)):
            hit('L9b FAIL')
        if D % 2 != c(R, f):
            hit('L9 parity FAIL')
        surv = (c(R, f) == 0)          # SURVIVE <-> carry 0 at the first two (PF species law)
        if surv != (D % 2 == 0):
            hit('L9 species FAIL')
        if D not in (-1, 0, 1, 2):
            hit('L9 range FAIL')
    if f == 1:
        D = det((c(R, 0), d(R, 0)), (c(R, 1), d(R, 1)))
        if D != -d(R, 0):
            hit('L9 f=1 FAIL')

N = int(sys.argv[1]) if len(sys.argv) > 1 else 3 ** 8
for R in range(0, N + 1):
    check_R(R)
hit('R range 0..%d' % N)
KMAX = 300
for K in range(1, KMAX + 1):
    R = 4 ** K
    nd = len(sys.argv) and 0
    f = 0
    while f < 400 and d(R, f) != 2:      # 4^300 has 190 ternary digits; K = 4 is the only quiet power < 400 digits
        f += 1
    if d(R, f) != 2:
        continue
    P = f - 1
    if P >= 1:
        s = sum(det((c(R, p), d(R, p)), (c(R, p + 1), d(R, p + 1))) for p in range(P))
        hit('L8 cases')
        if s > 0:
            hit('L8 FAIL')
        if d(R, 0) != 1:
            hit('L8 d0 FAIL')
for k in sorted(cnt):
    print('%-22s %d' % (k, cnt[k]))

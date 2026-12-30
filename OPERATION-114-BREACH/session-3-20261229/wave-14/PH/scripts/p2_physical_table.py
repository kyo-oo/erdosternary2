#!/usr/bin/env python3
"""physical table: for R = 4^K, each row p: cell (C,d), event, det(v_p, v_{p+1}), cell of 4*R at p,
det(cell R at p, cell 4R at p), and the PB signed mirror det.  Look for 0 / +-1 patterns by event."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ph_lib import d, c, det, ev, out

K = int(sys.argv[1]) if len(sys.argv) > 1 else 5
R = 4 ** K
S = 4 * R
nd = 0
while S // 3 ** nd > 0:
    nd += 1
print('K=%d  rows of 4R: %d' % (K, nd))
print(' p   cellR  evR | detR(p,p+1) | cell4R ev4R | det(R,4R) | det4R(p,p+1) | PBdet(u,Mu)')
for p in range(nd + 1):
    u = (c(R, p), d(R, p)); u1 = (c(R, p + 1), d(R, p + 1))
    w = (c(S, p), d(S, p)); w1 = (c(S, p + 1), d(S, p + 1))
    m = ((3 - u[0] % 3) % 3, out(*u))
    print('%2d   %s   %s  |   %4d      |   %s   %s   |   %4d    |     %4d      |  %4d' % (
        p, u, ev(*u), det(u, u1), w, ev(*w), det(u, w), det(w, w1), det(u, m)))

"""Task 1: n_t = min{n>=1 : D(n) >= t} = min_{e in E_t} least positive rep of e*u*^{-1} mod 3^t.
Three independent computations: (A) brute force over E_t (t <= 24), (B) tree DFS with pruning (all t),
(C) direct scan n = 1,2,3,... using ustar_mod.  Output file t1_nt.txt."""
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02')
from common import *

TMAX = 40
U = ustar_mod(TMAX + 2)
P3 = [3 ** i for i in range(TMAX + 3)]

def digits(x, t):
    return [(x // P3[i]) % 3 for i in range(t)]

def D_of(n, cap=TMAX + 2):
    """least i with digit i of n*u* = 2, searching below cap."""
    x = (n * U) % P3[cap]
    for i in range(cap):
        if (x // P3[i]) % 3 == 2:
            return i
    return cap

# (A) brute force over E_t
def nt_brute(t):
    inv = pow(ustar_mod(t), -1, P3[t])
    best = P3[t]
    for m in range(2 ** t):
        e = 0
        mm = m
        i = 0
        while mm:
            if mm & 1:
                e += P3[i]
            mm >>= 1
            i += 1
        r = (e * inv) % P3[t]
        if r == 0:
            r = P3[t]
        if r < best:
            best = r
    return best

# (B) tree DFS: node n in S_k, children n + j*3^k for the two j in {0,1,2} with digit k of (n+j3^k)u* in {0,1}
def nt_tree(t):
    best = [P3[t]]
    def rec(k, n):
        if k == t:
            if 0 < n < best[0]:
                best[0] = n
            return
        if n >= best[0]:
            return
        d = digits((n * U) % P3[t + 1], t + 1)[k]
        for j in range(3):
            if (d + j) % 3 != 2:
                rec(k + 1, n + j * P3[k])
    rec(0, 0)
    return best[0]

# (C) direct scan
def nt_scan(t):
    n = 1
    while True:
        if D_of(n, t + 1) >= t:
            return n
        n += 1

rows = []
for t in range(1, TMAX + 1):
    b = nt_tree(t)
    c = nt_scan(t)
    a = nt_brute(t) if t <= 24 else None
    ok = (b == c) and (a is None or a == b)
    rows.append((t, b, c, a, ok))

with open('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02/t1_nt.txt', 'w') as f:
    f.write('# t  n_t(tree)  n_t(scan)  n_t(brute E_t, t<=24)  agree\n')
    for r in rows:
        f.write('%d %d %d %s %s\n' % (r[0], r[1], r[2], r[3], r[4]))
# summary: distinct values
prev = None
for t, b, c, a, ok in rows:
    if b != prev:
        print('n_t = %d first at t = %d  (agree=%s)' % (b, t, ok))
        prev = b
print('all agree:', all(r[4] for r in rows))
print('D(7)=%d D(679)=%d D(3495775)=%d' % (D_of(7), D_of(679), D_of(3495775)))

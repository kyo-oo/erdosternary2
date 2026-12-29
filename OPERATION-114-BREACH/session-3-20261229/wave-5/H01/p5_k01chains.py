from h01_lib import *
import itertools
U = ustar_mod(64)
def tree_res(eps, d):
    Md = 3**d; u = pow(U % Md, -1, Md); r = 0; up = 1
    for k in range(d):
        up = up*u % Md; r = (r + eps[k]*pow(3, k, Md)*up) % Md
    return r
def chain_pts(eps, N):
    pts = []
    for d in range(1, N+1):
        x = tree_res(eps[:d], d)
        if x in pts: x += 3**d
        pts.append(x)
    return pts
print('K01 chains with CORRECT log3 (K01 table used natural log): N, v3, C(N+1,3), log3|V|, ln|V|, balance, bal/C(N+1,3)')
for name, eps in (('all-ones', [1]*10), ('rand1', [1,0,1,1,0,0,1,0,0,1]), ('rand2', [0,1,0,0,1,1,0,1,1,0])):
    for N in (4, 6, 8):
        pts = chain_pts(eps, N); V = vdm(pts)
        print(f'  {name:8s} N={N}: v3={v3(V):4d} C={math.comb(N+1,3):4d} log3|V|={log3(V):8.2f} ln|V|={math.log(abs(V)):8.2f} bal={v3(V)-log3(V):8.2f} ratio={(v3(V)-log3(V))/math.comb(N+1,3):+.3f}')
# K01 riders chains
inv2u = pow(2*U % 3**64, -1, 3**64)
for m in (1, -1, 5, -5, 7, -7):
    pts = []
    for d in range(1, 9):
        x = (m*inv2u) % 3**d
        if x in pts: x += 3**d
        pts.append(x)
    V = vdm(pts)
    print(f'  rider m={m:+d} N=8: v3={v3(V):4d} log3|V|={log3(V):8.2f} ln|V|={math.log(abs(V)):8.2f} bal={v3(V)-log3(V):8.2f} ratio={(v3(V)-log3(V))/84:+.3f}')

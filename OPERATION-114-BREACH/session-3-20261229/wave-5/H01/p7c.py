from h01_lib import *
import time
def truev(n, K):
    N = (n+1)*(n+2)//2; U = ustar_mod(K); M = 3**K
    cols = [(i, j) for i in range(n+1) for j in range(n+1-i)]
    e = [pow(4, t, M) for t in range(1, N+1)]; l = [U*t % M for t in range(1, N+1)]
    mat = [[pow(e[v], i, M) * pow(l[v], j, M) % M for (i, j) in cols] for v in range(N)]
    vdm = sum(1 + v3(b-a) for a in range(1, N+1) for b in range(a+1, N+1))
    return v3(det_bareiss(mat)), vdm
for n, K in ((3, 300), (4, 300), (5, 400)):
    T0 = time.time(); v, vd = truev(n, K)
    print(f'n={n}: v3 of det with entries mod 3^{K}: {v}  | v3(Vandermonde(4^t)) = {vd}  | log3 of det bound ~ N*{(n+1)}  {time.time()-T0:.1f}s')

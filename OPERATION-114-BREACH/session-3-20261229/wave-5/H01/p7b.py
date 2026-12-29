from h01_lib import *
import time
U = ustar_mod(110); K = 110; M = 3**K
print('true 3-adic valuation v3(det_Z3[4^{it}(u*t)^j]) vs K04 W=8 integer-representative valuation')
k04 = {5: 113, 6: 166, 7: 225, 8: 293}
for n in (5, 6, 7, 8):
    N = (n+1)*(n+2)//2; T0 = time.time()
    cols = [(i, j) for i in range(n+1) for j in range(n+1-i)]
    e = [pow(4, t, M) for t in range(1, N+1)]; l = [U*t % M for t in range(1, N+1)]
    mat = [[pow(e[v], i, M) * pow(l[v], j, M) % M for (i, j) in cols] for v in range(N)]
    v = v3(det_bareiss(mat))
    print(f'n={n} N={N}: true v3={v}  (K04 W=8 artifact: {k04[n]})  [{"<" if v >= K else "="} {K}]  {time.time()-T0:.1f}s')

from h01_lib import *
# true 3-adic valuation of the Laurent determinant det[4^{it} (u* t)^j], i+j<=n, t=1..N: raise modulus until stable
for n in (3, 4):
    N = (n+1)*(n+2)//2
    cols = [(i, j) for i in range(n+1) for j in range(n+1-i)]
    out = []
    for K in (40, 70, 100, 130):
        U = ustar_mod(K); M = 3**K
        e = [pow(4, t, M) for t in range(1, N+1)]; l = [U*t % M for t in range(1, N+1)]
        mat = [[pow(e[v], i, M) * pow(l[v], j, M) % M for (i, j) in cols] for v in range(N)]
        out.append((K, v3(det_bareiss(mat))))
    print(f'n={n} N={N}: (modulus 3^K, v3 of integer det) =', out)

from h01_lib import *
# THE ONE OBJECT (K27 s4 / K32 C1) on the provably eternal rider c = -1/2 (digits 111...):
# points x_d = c mod 3^d, d = 1..N (chain), columns (i,j): i+j<=n, N=(n+1)(n+2)/2,
# entries x_d^i * (log3(x_d)/3)^j  -- log is Iwasawa log on 1+3Z_3 (x_d = 1 mod 3).
# Integer avatar = entries reduced mod 3^K (the ONLY way to make it an integer matrix).
def iwasawa_log(u, K):
    # log(u) = sum_{t>=1} (-1)^(t+1) (u-1)^t / t ; term valuation t*v3(u-1) - v3(t) ; work mod 3^(K + 60) then shift
    M = 3**(K+60); x = (u - 1) % M; vx = v3(x); s = 0; t = 1
    while t*vx - v3(t) < K + 60:
        tp = t // 3**v3(t)
        term = pow(3, t*vx - v3(t), M) * pow(x // 3**vx, t, M) % M * pow(tp, -1, M) % M
        s = (s + (term if t % 2 else -term)) % M
        t += 1
    return s % 3**K
def object_det(n, K, rider=-1):
    N = (n+1)*(n+2)//2; M = 3**K
    half_inv = pow(2, -1, M); c = (rider*half_inv) % M
    pts = [c % 3**d for d in range(1, N+1)]
    # lift coalesced points
    for d in range(1, N+1):
        while pts.count(pts[d-1]) > 1: pts[d-1] += 3**d
    logs = [(iwasawa_log(x, K+1) // 3) % M for x in pts]  # log3(x) = log(x)/3, v3(log x)>=1 since x=1 mod 3
    cols = [(i, j) for i in range(n+1) for j in range(n+1-i)]
    mat = [[pow(pts[v], i, M) * pow(logs[v], j, M) % M for (i, j) in cols] for v in range(N)]
    D = det_bareiss(mat)
    norm = 1
    for (i, j) in cols: norm *= math.factorial(i)*math.factorial(j)
    R = sum(math.log(math.factorial(i), 3) + math.log(math.factorial(j), 3) - v3(math.factorial(i)) - v3(math.factorial(j)) for (i, j) in cols)
    return D, norm, R, N
print('ONE OBJECT on rider -1/2: n, N, K(modulus), v3(det), log3|det|, sep, sepN(rational), norm|det?')
for n in (2, 3, 4):
    for K in (6, 10, 20, 40):
        D, norm, R, N = object_det(n, K)
        print(f'  n={n} N={N:2d} K={K:2d}: v3={v3(D):5d} log3|det|={log3(D):9.2f} sep={v3(D)-log3(D):9.2f} sepN={v3(D)-log3(D)+R:+8.2f}  integral-normalization? {"YES" if D % norm == 0 else "NO"}')

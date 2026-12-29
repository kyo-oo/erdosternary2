from h01_lib import *
# K04 B2 grid (nodes 4^t mod 3^W, logs u*t) at fixed n, growing W: is sepN>0 a small-W artifact?
def k04(n, W):
    N = (n+1)*(n+2)//2; M = 3**W; U = ustar_mod(W)
    e = [pow(4, t, M) for t in range(1, N+1)]; l = [U*t % M for t in range(1, N+1)]
    cols = [(i, j) for i in range(n+1) for j in range(n+1-i)]
    R = sum(math.log(math.factorial(i), 3) + math.log(math.factorial(j), 3) - v3(math.factorial(i)) - v3(math.factorial(j)) for (i, j) in cols)
    mat = [[pow(e[v], i, M) * pow(l[v], j, M) % M for (i, j) in cols] for v in range(N)]
    D = det_bareiss(mat); return v3(D), log3(D), v3(D) - log3(D) + R, N
for n in (4, 5, 7):
    row = []
    for W in (8, 12, 16, 20):
        v, l, sN, N = k04(n, W); row.append(f'W={W}: v3={v} l3={l:.1f} sepN={sN:+.1f}')
    print(f'n={n} N={N} | ' + ' | '.join(row))

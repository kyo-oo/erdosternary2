from h01_lib import *
# K04 B2 grid: nodes 4^t mod 3^W, logs u* t mod 3^W, columns (i,j) i+j<=n, t=1..N
# ledger (n: v3, log3|D|, sep, sepN): 3:35,67.6,-32.6 | 5:113,-44.7 | 8:293,359.6,-66.6,+57.8 | 6:-5.6 | 7:+18.5
U = ustar_mod(40)
def laurent_det(n, W, reduce_entries=True):
    N = (n+1)*(n+2)//2; M = 3**W
    e = [pow(4, t, M) for t in range(1, N+1)]; l = [U*t % M for t in range(1, N+1)]
    cols = [(i, j) for i in range(n+1) for j in range(n+1-i)]
    mat = [[(pow(e[v], i, M) * pow(l[v], j, M)) % M if reduce_entries else pow(e[v], i) * pow(l[v], j) for (i, j) in cols] for v in range(N)]
    return det_bareiss(mat), cols, N
def Rn(cols): return sum(math.log(math.factorial(i), 3) + math.log(math.factorial(j), 3) - v3(math.factorial(i)) - v3(math.factorial(j)) for (i, j) in cols)
print('K04 B2 at W=8 (reduced entries):')
for n in range(3, 9):
    D, cols, N = laurent_det(n, 8)
    sep = v3(D) - log3(D); sepN = sep + Rn(cols)
    norm = 1
    for (i, j) in cols: norm *= math.factorial(i)*math.factorial(j)
    print(f'n={n} N={N}: v3={v3(D)} log3|D|={log3(D):.1f} sep={sep:.1f} sepN={sepN:+.1f}  norm|D? {"YES" if D % norm == 0 else "NO"}')
print('same grids with entries mod 3^30 (true 3-adic determinant to 30 trits):')
for n in range(3, 9):
    D, cols, N = laurent_det(n, 30)
    print(f'n={n} N={N}: v3 of det mod 3^30 = {v3(D)}  (cap 30 means >=30)')

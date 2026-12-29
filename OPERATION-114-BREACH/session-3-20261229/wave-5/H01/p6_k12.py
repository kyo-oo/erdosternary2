from h01_lib import *
import itertools
U = ustar_mod(64)
# K12 matched-depth 6pt: addresses {0..5} (base 2), window [k-3,k) == scaling by 3^(k-3); level-3 grid
t = pow(U % 27, -1, 27)
pts = []
for a in range(6):
    x = sum(((a >> i) & 1) * t * 3**i for i in range(3)) % 27
    pts.append(x)
V = vdm(pts)
print('K12 war 6pt level-3: points', pts, 'v3 =', v3(V), '(ledger 8)', 'sep =', round(v3(V) - log3(V), 3), '(ledger -19.089)')
# K07: no 3 distinct integers have all pairwise differences pure powers of 3: brute check small range
bad = 0
for a in range(0, 60):
    for b in range(a+1, 60):
        for c in range(b+1, 60):
            if all((lambda d: d and (d//3**v3(d)) == 1)(y-x) for x, y in ((a,b),(b,c),(a,c))): bad += 1
print('triples in [0,60) with all pairwise differences pure powers of 3:', bad)

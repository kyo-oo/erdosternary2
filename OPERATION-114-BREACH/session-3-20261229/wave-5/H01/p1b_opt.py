from h01_lib import *
from itertools import combinations
def sep(J):
    D = vdm([4**j for j in J]); return v3(D) - log3(D)
print('exhaustive MIN of (-sep) over J subset [1,12]:')
for n in (2, 3, 4, 5, 6):
    best = min(((-sep(J), J) for J in combinations(range(1, 13), n)))
    print(f'  n={n}: min c={best[0]:.3f} at J={best[1]}')

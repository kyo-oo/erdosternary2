from h01_lib import *
from itertools import combinations
L4 = math.log(4, 3)
def f(m): return (4**m - 1) // 3**(1 + v3(m))
def sep(J):  # v3 - log3|Vandermonde(4^j)|
    pts = [4**j for j in J]
    D = vdm(pts)
    return v3(D) - log3(D)
print('K06 Iron Law table: c_n = -sep({1..n}); ledger 1.262 6.512 17.320 37.218 68.735 113.393 174.718 (D01: 255.232 at n=9)')
for n in range(2, 10):
    c = -sep(range(1, n+1))
    form = L4*(n**3-n)/6 + sum((n-m)*math.log(f(m), 3) for m in range(1, n))
    print(f'n={n}: c_n={c:8.3f}  closed-form={form:8.3f}  c_n/n^3={c/n**3:.4f}  (log3 4/3)n^3={L4/3*n**3:.2f}')
print('asymptotic coefficient log3(4)/3 =', L4/3)
# exhaustive optimum search, small range
print('exhaustive max(-sep) over J subset [1,12], |J|=n:')
for n in (2, 3, 4, 5):
    best = max(((-sep(J), J) for J in combinations(range(1, 13), n)))
    print(f'  n={n}: best c={best[0]:.3f} at J={best[1]}')
# geometric chain law: v3 = C(n,2)(1+v3 j) + C(n,3)
print('chain law v3(VdM(4^{j 3^s}, s=0..n-1)) = C(n,2)(1+v3 j)+C(n,3):')
for j in (1, 2, 5, 7):
    for n in (3, 5, 7):
        pts = [4**(j*3**s) for s in range(n)]
        lhs = v3(vdm(pts)); rhs = math.comb(n, 2)*(1+v3(j)) + math.comb(n, 3)
        print(f'  j={j} n={n}: {lhs} vs {rhs} {"OK" if lhs == rhs else "MISMATCH"}')

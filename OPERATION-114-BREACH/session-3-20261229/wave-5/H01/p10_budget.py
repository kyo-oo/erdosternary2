from h01_lib import *
L4 = math.log(4, 3)
def f(m): return (4**m - 1) // 3**(1 + v3(m))
def c(n): return L4*(n**3-n)/6 + sum((n-m)*math.log(f(m), 3) for m in range(1, n))
print('Iron Law c_n/n^3 (D01: 0.398/0.409/0.413/0.417 at n=30/60/100/200):', [round(c(n)/n**3, 3) for n in (30, 60, 100, 200)], '-> log3(4)/3 =', round(L4/3, 4))
# Object P's own divisibility: v3(VdM(4^1..4^n)) = sum_{m<n}(n-m)(1+v3(m))
for n in (4, 6, 8):
    pts = [4**j for j in range(1, n+1)]; D = vdm(pts)
    rhs = sum((n-m)*(1+v3(m)) for m in range(1, n))
    print(f'Object P n={n}: v3={v3(D)} (closed form {rhs}, ~ n^2/2={n*n//2})  balance={v3(D)-log3(D):.3f} = -c_n')
# exact chain balance formula check
for N in (4, 6, 8, 10, 14):
    pts = [(3**d-1)//2 for d in range(1, N+1)]; D = vdm(pts)
    form = -sum((N-m)*math.log((3**m-1)/2, 3) for m in range(1, N))
    asym = -(N**3-N)/6 + (math.log(2, 3)/2)*N*(N-1)
    print(f'chain -1/2 N={N}: v3={v3(D)} (N^3-N)/6={(N**3-N)//6}  balance={v3(D)-log3(D):.3f}  closed-form={form:.3f}  asymptote={asym:.2f}')

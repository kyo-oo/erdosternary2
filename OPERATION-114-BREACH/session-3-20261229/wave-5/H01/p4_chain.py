from h01_lib import *
U = ustar_mod(64); M64 = 3**64
def chain(c, N, lift=True):
    pts = []
    for d in range(1, N+1):
        x = c % 3**d
        if lift and x in pts: x += 3**d
        pts.append(x)
    return pts
print('(C) chain Vandermonde on eternal riders (K01/K03 E1 credit). columns: N, v3, (N^3-N)/6, log3|V|, upper bound sum_b b(b-1), balance, bal/N^3')
for name, c in (('-1/2', (-pow(2, -1, M64)) % M64), ('-7/2', (-7*pow(2, -1, M64)) % M64)):
    for N in (4, 6, 8, 10):
        pts = chain(c, N)
        assert len(set(pts)) == N
        V = vdm(pts); v = v3(V); l = log3(V)
        ub = sum(b*(b-1) for b in range(1, N+1))
        print(f'  {name:5s} N={N:2d}: v3={v:4d} ideal={(N**3-N)//6:4d}  log3|V|={l:8.2f}  ub={ub:4d}  balance={v-l:9.2f}  /N^3={(v-l)/N**3:+.3f}')
print('(M12/K01 rider grid) points m/(2u*) mod 3^k, m in {+-1,+-5,+-7}: k, v3, log3|V|, ln|V|, sep')
inv2u = pow(2*U % M64, -1, M64)
for k in (4, 8, 10, 12):
    pts = [(m*inv2u) % 3**k for m in (1, -1, 5, -5, 7, -7)]
    V = vdm(pts)
    print(f'  k={k:2d}: v3={v3(V)} log3|V|={log3(V):7.2f} ln|V|={math.log(abs(V)):7.2f} sep={v3(V)-log3(V):8.2f}')
print('(K02 Nesterenko rebate) R(n)=sum_{j<n}(log3 j! - v3 j!): ledger 0,0.63,1.26,3.16,6.51,10.50,16.26 for n=2..8')
print('  ', [round(sum(math.log(math.factorial(j), 3) - v3(math.factorial(j)) for j in range(1, n)), 2) for n in range(2, 9)])

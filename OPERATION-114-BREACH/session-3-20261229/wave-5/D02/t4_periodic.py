import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02')
from common import *
N = 200
dg = digits_low(ustar_mod(N), N)
assert ustar_mod(N) == ustar_ref(N)
hits = [(L, T) for L in range(N) for T in range(1, (N - L) // 2 + 1) if dg[L:N - T] == dg[L + T:N]]   # >= two full periods verified
# also: if u* = a/b (3 !| b, b <= B) then b*u* is an integer < 3^N/... i.e. (b*u* mod 3^N) < b*3^? -- check b*u* mod 3^N has a long zero tail is wrong; instead
# u* rational with denominator b => u* = A/(1-3^T) + preperiod =>  ruled out by (L,T) test.  Direct test: b*u* = integer m with m < b*u*_real? no archimedean size.
# Simple direct test: b*u* mod 3^N must be an ordinary integer m with |m| < b*3^{small}; test whether (b*u* mod 3^N) has > N-40 zero top digits or >N-40 two-digits (negative)
U = ustar_mod(N)
small_b = []
for b in range(1, 2000):
    if b % 3 == 0: continue
    x = (b * U) % 3 ** N
    top = digits_low(x // 3 ** (N - 30), 30)
    if all(d == 0 for d in top) or all(d == 2 for d in top):
        small_b.append(b)
print('N=%d digits; eventually-periodic (L,T) with L+2T<=N: %s' % (N, hits))
print('b<2000 with b*u* having 30 zero/two top digits: %s' % small_b)

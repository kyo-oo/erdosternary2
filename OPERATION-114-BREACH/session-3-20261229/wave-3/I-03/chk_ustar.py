import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/I-03")
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts')
import mylib as L
from audit_intelligence import ustar_mod
for N in (12, 24, 40, 80, 130):
    a = L.ustar_limit(N); b = L.ustar_series(N); c = ustar_mod(N)
    print(N, a == b, a == c, L.digits(a, 6))
print('digits 0..23', L.digits(L.ustar_limit(24), 24))
# exp(3u*) = 4 mod 3^60
N = 60; M = 3 ** N; U = L.ustar_limit(N + 2); W = 3 * U
e = 1; Wk = 1; f = 1; k = 0
while True:
    k += 1; Wk = Wk * W % (M * 9); f *= k
    term = Wk * pow(f, -1, M * 9) % (M * 9)
    if term % M == 0 and k > 3 * N: break
    e = (e + term) % (M * 9)
print('exp(3u*) == 4 mod 3^60:', e % M == 4)

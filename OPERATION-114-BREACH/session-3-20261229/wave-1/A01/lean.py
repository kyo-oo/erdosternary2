"""Lean extended check: Theorems I, II, 4, 5 and the general digit formula, s=1..3, j<=JMAX."""
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/A01')
from core import ustar_mod, digits_low
JMAX = int(sys.argv[1]); SMAX = int(sys.argv[2])
N = 20; M3 = 3 ** (N + 10); U = ustar_mod(N + 10)
cnt = dict(cases=0, A=0, Af=0, B=0, Bf=0, C=0, Cf=0, D=0, Df=0)
for s in range(1, SMAX + 1):
    n = s + 1
    for a in range(0, 12):
        if 4 ** a >= 3 ** n: break
        fa = pow(4, a, M3); i2 = pow(2 * 4 ** a, -1, M3); i3 = pow(2 * 16 ** a, -1, M3)
        for j in range(1, JMAX + 1):
            if j % 3 == 0: continue
            cnt['cases'] += 1
            c = fa * j % M3 * U % M3; L = digits_low(c, N)
            K = a + 3 ** s * j
            Hd = (pow(4, K, 3 ** (N + n)) - 4 ** a) // 3 ** n
            D = digits_low(Hd, N)
            H2 = digits_low((c + 3 ** n * c * c % M3 * i2) % M3, N)
            H3 = digits_low((c + 3 ** n * c * c % M3 * i2 + 3 ** (2 * n - 1) * c ** 3 % M3 * i3) % M3, N)
            for i in range(n):
                cnt['A'] += 1; cnt['Af'] += (D[i] != L[i])
            cnt['B'] += 1; cnt['Bf'] += (D[n] != (L[n] + 2) % 3)
            for i in range(n, 2 * n - 1):
                cnt['C'] += 1; cnt['Cf'] += (D[i] != H2[i])
            for i in range(2 * n - 1, 3 * n - 1):
                cnt['D'] += 1; cnt['Df'] += (D[i] != H3[i])
print('range s=1..%d, all admissible a, 1<=j<=%d, 3∤j: cases=%d' % (SMAX, JMAX, cnt['cases']))
for k in 'ABCD':
    print('%s checks=%d failures=%d' % (k, cnt[k], cnt[k + 'f']))

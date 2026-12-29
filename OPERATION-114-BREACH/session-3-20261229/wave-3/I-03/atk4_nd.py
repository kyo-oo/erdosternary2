"""Attack 4a: dens(ND) by a digit DP over K mod 3^m.  ND_mod(m) = {K mod 3^m : no admissible s in [1, m-1]}."""
import sys
from fractions import Fraction as F
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/I-03")
import mylib as L
_A = [0]
def A(s):
    while len(_A) <= s:
        t = len(_A); a = _A[t - 1]
        while 4 ** (a + 1) < 3 ** (t + 1): a += 1
        _A.append(a)
    return _A[s]
for s in range(1, 16): A(s)
print('A(1..15) =', _A[1:16])

def nd_count(m):
    """# of K mod 3^m with no admissible s, 1 <= s <= m-1."""
    memo = {}
    def g(s, a):
        if s == m: return 1
        if a > A(m - 1): return 3 ** (m - s)
        if (s, a) in memo: return memo[(s, a)]
        tot = 0
        for d in (0, 1, 2):
            if a <= A(s) and d != 0: continue      # admissible at s
            tot += g(s + 1, a + d * 3 ** s)
        memo[(s, a)] = tot
        return tot
    return g(1, 0) + g(1, 1) + g(1, 2)   # digit d_0 free (s >= 1 only)

def tau(S):
    return sum(F(2 * (A(s) + 1), 3 ** (s + 1)) for s in range(S, S + 400))

c13 = nd_count(13)
print(f'm=13: count of K mod 3^13 with no admissible s<=12: {c13}  (A-SOCK: 352085)  match: {c13 == 352085}')
m = 25
cnt = nd_count(m)
nd_hi = F(cnt, 3 ** m); nd_lo = nd_hi - tau(m - 1)
print(f'm={m}: dens(ND) in [{float(nd_lo):.10f}, {float(nd_hi):.10f}]  width {float(nd_hi - nd_lo):.2e}')
# brute-force cross-check of the DP at m = 8
br = sum(1 for K in range(3 ** 8) if not any(K % 3 ** s <= A(s) and (K // 3 ** s) % 3 != 0 for s in range(1, 8)))
print('m=8 brute force', br, 'DP', nd_count(8), 'equal', br == nd_count(8))
open('nd_bracket.txt', 'w').write(repr(nd_lo) + '\n' + repr(nd_hi) + '\n')

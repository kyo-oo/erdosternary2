"""Extra probes: PER-S (r=1, s=1..4, exact by period), census record holder K=9267817, N_R(s)=N_R^*(s) for R<=10, s<=15."""
import sys
from fractions import Fraction as F
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/I-03")
import mylib as L
Qs = {s: sum(1 for a in range(L.Amax(s) + 1) if 2 not in L.digits(4 ** a, s + 1)) for s in range(1, 5)}
print('Q(s) =', Qs)
for s in range(1, 5):
    N = (1 + 1) * (s + 1) - L.v3fact(2); per = 3 ** (N - 1); M = 3 ** N
    cnt = 0
    for K in range(per):
        a = K % 3 ** s
        if a <= L.Amax(s) and (K // 3 ** s) % 3 != 0 and 2 not in L.digits(pow(4, K, M), N): cnt += 1
    formula = Qs[s] * F(1, 3 ** (s + 1)) * F(2, 3) ** (N - s - 2)
    print(f'PER-S r=1 s={s}: N={N}, count/period = {F(cnt, per)}  formula = {formula}  equal: {F(cnt, per) == formula}')
# census record holder
K = 9267817; D = L.oracle_digits(K, 64); f2 = D.index(2)
print(f'K={K}: first2 = {f2}, decompositions: {[(s, a, j == K // 3) for s, a, j in L.decomps(K)]}, N_r(1) for r=26..28: {[2 + L.min_v(r, 2)[0] for r in (26, 27, 28)]}')
# N_R(s) vs N_R^*(s)
bad = [(R, s) for R in range(1, 11) for s in range(1, 16) if max(2 + L.min_v(r, s + 1)[0] for r in range(1, R + 1)) != 2 + L.min_v(R, s + 1)[0]]
print('N_R^*(s) != N_R(s) for R<=10, s<=15:', bad)
# repeats of entry rows v_k = v_{k'} for k<k'<=130 (s=1): list r with N_r(1) = N_{r-1}(1)
rep = [r for r in range(1, 130) if 2 + L.min_v(r, 2)[0] == 2 + L.min_v(r - 1, 2)[0]]
print('s=1: r with N_r(1) = N_(r-1)(1) (orders adding nothing), r<130:', rep)

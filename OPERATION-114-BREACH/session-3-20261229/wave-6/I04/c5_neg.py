# I04 claim (5): R^(eps)_inf ∩ Z for NEGATIVE integers v (4^(3v+eps) in Z_3), and the -1/2 repunit point.
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/I04')
from i04_lib import *
N = 120; M = 3 ** N
inv4 = pow(4, -1, M)
quiet_neg = {0: [], 1: []}; minf = {0: 10**9, 1: 10**9}
for v in range(-2000, 0):
    for eps in (0, 1):
        k = 3 * v + eps
        x = pow(inv4, -k, M)
        f = first2(x)
        if f is None:
            quiet_neg[eps].append(v)
        else:
            minf[eps] = min(minf[eps], f)
print("negative v in [-2000,-1] with 4^(3v+eps) quiet mod 3^120:", quiet_neg, "| min first2:", minf)
# the repunit-limit point nu=-1/2: 4^nu = -1/2 in Z_3 -> R_nu = (4^nu-1)/3 = -1/2 (all ones)
half = (M - 1) // 2            # -1/2 mod 3^N  (2*half = -1 mod 3^N)
assert (2 * half) % M == M - 1
print("-1/2 mod 3^20 is", s3(half % 3 ** 20), "(all ones -> quiet):", quiet(half % 3 ** 20))

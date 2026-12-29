"""Extra checks: T3 hypothesis 3-free is necessary; 871070230939 core status; powers of two to 2^6000."""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-02")
from engine_i02 import quiet, first2, digits
# T3 with 3 | Y: does the displayed formula d_{p+1}(Z) = ((A//3^{p+1}) + 2) mod 3 fail?
fails = []; total = 0; ex = None
for Y in range(3, 20000, 3):
    p = first2(Y)
    if p is None or p < 1:
        continue
    for eps in (0, 1):
        A = (4 ** eps) * (Y % 3 ** p) ** 3
        Z = (4 ** eps) * Y ** 3
        pred = ((A // 3 ** (p + 1)) + 2) % 3
        actual = (Z // 3 ** (p + 1)) % 3
        total += 1
        if pred != actual:
            fails.append((Y, eps, p))
            if ex is None: ex = (Y, eps, p, pred, actual, digits(Z)[:p + 3])
print(f"[T3 without '3 does not divide Y'] instances {total}, formula failures {len(fails)}; first {ex}")
# T3 with p = 0 (y_0 = 2): hypothesis p>=1 necessary?
fails = 0; total = 0; ex = None
for Y in range(2, 20000, 3):   # Y = 2 mod 3
    for eps in (0, 1):
        p = 0; A = (4 ** eps) * (Y % 3) ** 3; Z = (4 ** eps) * Y ** 3
        pred = ((A // 3) + 2) % 3; actual = (Z // 3) % 3
        total += 1
        if pred != actual:
            fails += 1
            if ex is None: ex = (Y, eps, pred, actual)
print(f"[T3 with p=0] instances {total}, formula failures {fails}; first {ex}")
# core status of 871070230939 in F_1
n = 871070230939
rem = []
j = 0
while 3 ** j + 1 <= n:
    f = 3 ** j + 1
    if n % f == 0 and quiet(4 * (n // f) ** 3):
        rem.append(j)
    j += 1
print("[871070230939] in F_1:", quiet(4 * n ** 3), "; removable shift factors j:", rem, " -> core:", rem == [])
# powers of two: 4^eps * (2^k)^3 quiet for k <= 6000 (both eps)
hits = []
for k in range(0, 6001):
    for eps in (0, 1):
        if quiet(4 ** (3 * k + 2 * eps)):
            hits.append((k, eps))
print("[E3] (k, eps) with 4^eps*2^(3k) quiet, k<=6000:", hits)
# first2(4^K) for K=3m+eps, m<=40: where do the 4^m instances die?
print("[first2(4^K)] K:pos for K in 2..60:", [(K, first2(4 ** K)) for K in range(2, 61)])

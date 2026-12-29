"""I-01: Theorem TD (top digits), quiet K list, margin(4), OMEGA-2 hypotheses, Theorem M."""
import sys
import mpmath as mp
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-01")
from lib import *
mp.mp.prec = 900
alpha = mp.log(4, 3)
NM = 140; U = ustar_log(NM); M3 = P3[NM]
def Dfun(n):
    x = n * U % M3; p = 0
    while x:
        if x % 3 == 2: return p
        x //= 3; p += 1
    return None
print("=== (C1) Theorem TD: ternary digits of 3^{K alpha} (computed from alpha only) vs top digits of 4^K ===")
ok = tot = 0; quiet = []; inT = []
for K in range(0, 121):
    x = mp.frac(K * alpha)
    y = mp.power(3, x)              # in [1,3)
    n = int(mp.floor(K * alpha)) + 1
    # read ternary digits of y from the top: integer part then fractional
    digits = [int(mp.floor(y))]
    f = y - mp.mpf(digits[0])
    for _ in range(min(60, n - 2)):
        f *= 3
        digits.append(int(mp.floor(f)))
        f -= mp.mpf(digits[-1])
    D = oracle_digs(K, n + 2)[:n]          # digits of 4^K, LSB first, n digits
    top = D[::-1]
    m = min(len(digits), n)
    agree = digits[:m] == top[:m]
    tot += 1; ok += agree
    if all(d <= 1 for d in D): quiet.append(K)
    if all(d <= 1 for d in digits) and all(x <= 1 for x in D[len(digits) - 1:]): inT.append(K)
print("K=0..120: digits of 3^{K alpha} == top digits of 4^K: %d / %d" % (ok, tot))
print("quiet 4^K (K<=120): %s ; K with 3^{K alpha} all digits in {0,1}: %s ; sets equal: %s" % (quiet, inT, quiet == inT))
print("{K alpha} for quiet K: %s ; log_3(3/2) = %s" % ([str(mp.nstr(mp.frac(K * alpha), 8)) for K in quiet], mp.nstr(mp.log(mp.mpf(3)/2, 3), 8)))
print("=== (C2) Theorem M / margin for the quiet exponent K=4 ; OMEGA-2 hypotheses ===")
def decomps(K):
    out = []; kk = K; s = 0
    while kk:
        d = kk % 3
        if s >= 1 and d != 0:
            a = K % P3[s]
            if a <= amax(s): out.append((s, a, (K - a) // P3[s]))
        kk //= 3; s += 1
    return out
for K in quiet:
    print("K=%d decompositions %s ; margins (s - D(4^a j)): %s" % (K, decomps(K) if K >= 3 else "none (K<3)", [s - Dfun(pow(4, a, M3) * j % M3) for (s, a, j) in decomps(K)] if K >= 3 else []))
# OMEGA-2: Quiet(4^(a+3^s j)) fails for every s with 4^a < 3^(s+1), s >= D  (and the small-s cases where 4^a >= 3^(s+1) are outside the theorem)
viol = 0; outside = 0; cnt = 0
for a in (0, 1, 4, 12):
    for j in (1, 2, 5, 40):
        d = Dfun(pow(4, a, M3) * j % M3)
        for s in range(1, 20):
            K = a + P3[s] * j
            q = quiet_int = all(x <= 1 for x in oracle_digs(K, 4 * s + 40)[:4 * s + 40])
            if s >= max(d, 1) and 4 ** a < P3[s + 1]:
                cnt += 1
                if q: viol += 1
            elif q:
                outside += 1
print("OMEGA-2 / Theorem S: quiet 4^(a+3^s j) despite s >= D and 4^a < 3^(s+1): %d (of %d) ; quiet cases with s below the theorem's hypotheses: %d" % (viol, cnt, outside))

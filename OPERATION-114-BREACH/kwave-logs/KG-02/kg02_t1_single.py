#!/usr/bin/env python3
# KG-02 ATTACK 1 (part 2): single-pass histogram method at Tmax = 15, both faces.
# Enumerate m in [0, 3^15) once, x = 4^(3m+sigma) mod 3^17 (x <- 64x), record qd(m) =
# position of first ternary digit 2 (or 17 if quiet). Then
#   N_t = #{m: qd >= t+2} / 3^(15-t)   (quiet mod 3^(t+2) depends only on m mod 3^t)
# with exact-divisibility asserts. This replicates/extends KE-07's M2 with fresh code.
import time
LOG = open('/home/z/breach-reports/K-work/KG-02/kg02_t1_single.log', 'w', buffering=1)
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n')

def single_pass(T, sigma):
    MOD = 3**(T+2)
    K = T+2
    x = pow(4, sigma, MOD)
    hist = [0]*(K+1)     # hist[p] = #{m: first 2 at digit p}; hist[K] = fully quiet mod 3^K
    for m in range(3**T):
        y = x; p = 0
        while p < K:
            y, d = divmod(y, 3)
            if d == 2: break
            p += 1
        hist[p] += 1
        x = x*64 % MOD
    res = {}
    for t in range(T+1):
        c = sum(hist[t+2:])
        assert c % 3**(T-t) == 0, (sigma, t, c)
        res[t] = c // 3**(T-t)
        assert res[t] == 2**t, (sigma, t, res[t])
    return res, hist

t0 = time.time()
P("=== KG-02 single-pass N_t certification, Tmax=15, both faces ===")
for sigma in (0, 1):
    res, hist = single_pass(15, sigma)
    P(f"sigma={sigma}: N_t = 2^t for t=0..15: {[res[t] for t in range(16)]}")
    P(f"  quiet-depth histogram (first-2 position -> count), positions 2..12: {hist[2:13]}")
    P(f"  deep tail: positions 13..16: {hist[13:17]} (17 = fully quiet mod 3^17)")
    P(f"  runtime {time.time()-t0:.1f}s")
P("=> single-pass division method (KE-07 M2 analog, fresh code): N_t = 2^t CONFIRMED t<=15 both faces,"
  " 3^15 = 14348907 classes per face, exact divisibility asserted at every t.")
P(f"total {time.time()-t0:.1f}s")

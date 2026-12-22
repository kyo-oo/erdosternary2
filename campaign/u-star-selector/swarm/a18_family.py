#!/usr/bin/env python3
# A18 part 5: THE FAMILY HUNT — push k = 55..80 with modest j-caps. The deep landmarks
# have TINY j (795 at k=64!), so a 3e7 cap finds the next deep landmark if it exists.
# THE question: does the envelope rate v2/digits -> log2(3)=1.585 (lane dead as kill)
# or plateau < 1.585 (LO extinction alive with margin)?
import numpy as np, time
t0 = time.time()
def clean3(n):
    while n:
        if n % 3 == 2: return False
        n //= 3
    return True
def digits3(n):
    ds = []
    while n: ds.append(n % 3); n //= 3
    return ds
M16 = 3**16
def vmin_capped(k, jcap):
    r16 = pow(2, k, M16)
    CH = 8_000_000; j0 = 1
    while j0 <= jcap:
        j1 = min(j0 + CH, jcap + 1)
        j = np.arange(j0, j1, dtype=np.int64)
        w16 = (j % M16) * r16 % M16
        alive = np.ones(len(j), dtype=bool); v = w16.copy()
        for _ in range(16):
            alive &= (v % 3) != 2; v //= 3
            if not alive.any(): break
        for jj in j[alive]:
            if clean3(jj << k):
                return int(jj), int(jj) << k
        j0 = j1
    return None, None

CAP = 30_000_000
lm = []
for k in range(55, 81):
    j, w = vmin_capped(k, CAP)
    if j is not None:
        v2 = (w & -w).bit_length() - 1; L = len(digits3(w))
        lm.append((k, j, v2, L))
        print(f"  k={k}: j*={j:>9d}  trueV2={v2}  digits={L}  deficit={v2-L}  rate={v2/L:.4f}", flush=True)
    else:
        print(f"  k={k}: no clean multiple with j <= 3e7  => next deep landmark (if any) has value > 3e7*2^k", flush=True)
    if time.time() - t0 > 420: print("  (time budget)"); break

print(f"\n[elapsed {time.time()-t0:.0f}s]")
# envelope summary
best = (0, 0)
for k, j, v2, L in lm:
    if v2 / L > best[0]: best = (v2 / L, (k, j, v2, L))
print("envelope rate so far (deep landmarks): 256:(8,6)=1.333, 4745*2^47:(47,38)=1.237, 795*2^64:(64,47)=1.362")
if lm: print(f"new best in k=55..80: rate={best[0]:.4f} at k={best[1][0]}, j={best[1][1]}, (v2,digits)=({best[1][2]},{best[1][3]})")
print("enemy needs rate log2(3)=1.5850 (the shadow line 2m/L(m) -> 2/log3(4)); LO kill needs rate bounded away.")

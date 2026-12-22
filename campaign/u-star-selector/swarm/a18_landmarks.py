#!/usr/bin/env python3
# A18 part 4: push k = 45..54 — the DEFICIT DRIFT / LANDMARK law.
# Landmarks: clean w with v2(w)=k, minimal digits L*(k); D(k)=k-L*(k); within a landmark's
# range D climbs with slope 1; the envelope grows only at new landmarks. Enemy needs rate
# v2/digits -> 1.585 (=2/1.262); kill needs envelope rate << 1.585.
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
def vmin_big(k, mult=30):
    M16 = 3**16; r16 = pow(2, k, M16)
    jcap = min(int(mult * 1.5**k) + 1000, (1 << 61))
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

vk = {}
for k in range(45, 55):
    j, w = vmin_big(k)
    vk[k] = (j, w)
    if j:
        L = len(digits3(w))
        print(f"  k={k}: j*={j:>10d}  L*={L}  D(k)=k-L*={k-L:+d}   [t={time.time()-t0:.0f}s]", flush=True)
    else:
        print(f"  k={k}: NOT FOUND under cap {int(30*1.5**k)}  [t={time.time()-t0:.0f}s]", flush=True)

# landmark list: (digits, v2) of each new minimal
print("\nlandmarks (first-seen k where v changes):")
prev = None
LST = {2:(1,4),3:(5,8*3),4:(7,16),5:(8,32),6:(4,64),7:(2,128),8:(1,256)}
# recompute landmarks k=2..44 quickly from prior run's data:
known = {2:(1,4),3:(5,24),4:(7,112),5:(8,256),6:(4,256),7:(2,256),8:(1,256),
         9:(134,None),12:(1360,None)}
for k in sorted(vk):
    j, w = vk[k]
    if w:
        v2 = (w & -w).bit_length() - 1
        L = len(digits3(w))
        print(f"  k={k}: v = j*2^k, j={j}, TRUE v2(v)={v2}, digits={L}, deficit={v2-L}, rate v2/digits={v2/L:.3f}")
# digits of the deep landmark
w = 4745 << 47
print(f"\nlandmark 4745*2^47: clean={clean3(w)}, digits={len(digits3(w))}, v2={(w&-w).bit_length()-1}")
print("  ternary digits (low->high):", digits3(w))
w2 = 20717 << 35
print(f"landmark 20717*2^35: clean={clean3(w2)}, digits={len(digits3(w2))}, v2={(w2&-w).bit_length()-1}")
print("  ternary digits (low->high):", digits3(w2))
print(f"\n[elapsed {time.time()-t0:.0f}s]")

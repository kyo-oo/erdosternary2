#!/usr/bin/env python3
# A18 part 3: deficit drift D(k) = k - L*(k) for k = 37..44 (big-int cascade filter),
# landmark verification, and the extinction-zone summary.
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

# cascade filter: cheap modular rejection then exact big-int check on survivors
def vmin_big(k):
    M8, M16 = 3**8, 3**16
    r16 = pow(2, k, M16)
    jcap = min(int(200 * 1.5**k) + 1000, (1 << 61) // 3)  # safety
    CH = 4_000_000
    j0 = 1
    while j0 <= jcap:
        j1 = min(j0 + CH, jcap + 1)
        j = np.arange(j0, j1, dtype=np.int64)
        # stage 1: low 16 ternary digits of j*2^k must avoid 2
        w16 = (j % M16) * r16 % M16
        alive = np.ones(len(j), dtype=bool)
        v = w16.copy()
        for _ in range(16):
            alive &= (v % 3) != 2
            v //= 3
            if not alive.any(): break
        cand = j[alive]
        for jj in cand:
            if clean3(jj << k):
                return int(jj), int(jj) << k
        j0 = j1
    return None, None

res = {}
for k in range(37, 45):
    j, w = vmin_big(k)
    res[k] = (j, w)
    if j:
        print(f"  k={k}: j*={j}  L*={len(digits3(w))}  deficit k-L* = {k-len(digits3(w))}")
    else:
        print(f"  k={k}: not found (cap)")
    print(f"    [elapsed {time.time()-t0:.0f}s]", flush=True)

# landmarks table + running max deficit
LST = {2:2,3:4,4:5,5:6,6:6,7:6,8:6,9:11,10:11,11:12,12:15,13:15,14:15,15:15,16:15,
       17:20,18:21,19:22,20:24,21:24,22:24,23:24,24:24,25:24,26:28,27:28,28:28,
       29:31,30:31,31:32,32:32,33:32,34:32,35:32,36:37}
for k in range(37, 45):
    if res[k][1]: LST[k] = len(digits3(res[k][1]))
print("\nD(k) = k - L*(k) full table (k=2..44):")
D = {k: k - LST[k] for k in sorted(LST)}
print("  " + " ".join(f"{k}:{D[k]}" for k in sorted(D)))
runmax, rk = 0, None
for k in sorted(D):
    if D[k] > runmax: runmax, rk = D[k], k
print(f"  running max deficit = {runmax} at k = {rk}")
print(f"  => measured law: v2(w) <= digits3(w) + {runmax} for every Cantor-clean w with v2(w)=k <= 44")
print("     (paid point 256 = 4^4: deficit 8-6 = 2; anonymous landmark 20717*2^35: deficit 3)")

# verify landmark cleanliness independently
for w in (256, 20717 << 35, 85 << 16, 3791 << 25):
    print(f"  verify clean: w = {w}: clean={clean3(w)}, digits={len(digits3(w))}, v2={w.bit_length()-1 if w%2==0 else 0}"
          f" -> {w & -w} ... v2 exact = {(w & -w).bit_length()-1}, deficit = {(w&-w).bit_length()-1-len(digits3(w))}")

# expected drift law: max deficit up to length L ~ log2(L)+O(1)?
print("\n  random-model prediction: deficit D at length L has ~2^(1-D) chance per length;")
print("  => D_max(L) ~ log2(L)+O(1) drift; measured D_max = %d at L=%d (log2(L)=%d)" %
      (runmax, LST[rk], np.log2(LST[rk]).round(1)))
print(f"[total elapsed {time.time()-t0:.0f}s]")

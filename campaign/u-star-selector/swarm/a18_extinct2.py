#!/usr/bin/env python3
# A18 part 2: fill k=17..21,33,35; LO ratio table; f(L) law; isolation ratios j*(2m).
import numpy as np, math, time
t0 = time.time()
def digits3(n):
    ds = []
    while n: ds.append(n % 3); n //= 3
    return ds
LOG34 = math.log(4, 3)
def Lm(m): return int(m * LOG34) + 1

# DP |S(L,k)| k<=24 (recompute, save)
S = {}
for k in list(range(2, 25)):
    n = 1 << k
    cnt = np.zeros(n, dtype=np.int64); cnt[0] = 1
    res = [1]; p3 = 1
    for i in range(k + 10):
        p3 = (p3 * 3) % n
        cnt = cnt + np.roll(cnt, p3)
        res.append(int(cnt[0]))
    S[k] = res
np.save("a18_S_cache.npy", np.array([0]))  # marker

def vmin(k):
    jcap = int(90 * 1.5**k) + 1000
    jcap = min(jcap, (1 << 62) >> k)
    CH = 2_000_000; j0 = 1
    while j0 <= jcap:
        j1 = min(j0 + CH, jcap + 1)
        j = np.arange(j0, j1, dtype=np.int64)
        w = j << k; bad = np.zeros(len(j), dtype=bool); v = w.copy()
        while v.any():
            bad |= (v % 3) == 2; v //= 3
        hits = j[~bad]
        if len(hits): return int(hits[0]), int(hits[0]) << k
        j0 = j1
    return None, None

vk = {}
for k in list(range(2, 37)):
    j, w = vmin(k)
    vk[k] = (j, w)
print("v(k): k: (j*, digits(v), L*-k)")
seq = []
for k in sorted(vk):
    j, w = vk[k]
    dd = len(digits3(w)) if w else None
    seq.append(dd - k if dd else None)
    print(f"  k={k:2d}: j*={j:>9d}  L*={dd}  L*-k={dd-k:+d}")
print("L*-k (k=2..36):", seq)
print("max deficit k-L* (i.e. max v2(w)-digits(w) over clean w) =",
      max(-(s) for s in seq if s is not None), " at k =",
      [k for k in sorted(vk) if seq[k-2] is not None and -seq[k-2] == max(-s for s in seq if s is not None)])

print("\n=== LO ratio |S(L,k)| / 2^(L-k) (k=16,20,24) ===")
for k in (16, 20, 24):
    Lstar = next(L for L, v in enumerate(S[k]) if v >= 2)
    row = [(L, S[k][L], round(S[k][L] / 2**(L - k), 3)) for L in range(Lstar, min(Lstar + 7, len(S[k])))]
    print(f"  k={k}: L*={Lstar} (L, |S|, |S|/2^(L-k)): {row}")

print("\n=== f(L) = max v2 over nonzero clean L-digit words (from DP) ===")
fmax = []
for L in range(1, 35):
    ks = [k for k in S if L < len(S[k]) and S[k][L] >= 2]
    fmax.append((L, max(ks) if ks else 0))
print("  (L, f(L), f(L)-L):", [(L, f, f - L) for L, f in fmax])

print("\n=== isolation ratios: first clean multiple of 2^(2m) vs 4^m ===")
print("  m: k=2m: j*(2m)=v(2m)/2^k : v(2m)/4^m : isolation width W(m)=L*(2m)-L(m)")
for m in range(5, 19):
    k = 2 * m
    j, w = vk[k]
    print(f"  m={m:2d}: j*={j:>8d}  v/4^m = {j:6d}x  W(m)={len(digits3(w)) - Lm(m)}")
print(f"\n[elapsed {time.time()-t0:.0f}s]")

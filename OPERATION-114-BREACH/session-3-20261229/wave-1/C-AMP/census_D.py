#!/usr/bin/env python3
"""Census of D(n) for n = 1..NMAX_N (default 10^7, optional 10^8).
D(n) = least i with digit_i(n u*) = 2 (None if none in NMAX=130 digits).
Method: low 13 ternary digits of n*u* via (n mod 3^13)*(u* mod 3^13) mod 3^13 (int64, vectorised),
lookup table for the first 2 in the limb; big-int fallback for the rest.
Checkpoint: census_D_<N>.txt with distribution, champions, and all n with D >= 30."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import core

N = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 7
t0 = time.time()
P, LIMB, TAB = core.P, core.LIMB, core.TAB
u13 = core.U % P
tab = np.frombuffer(TAB, dtype=np.uint8)

dist = {}                      # D value -> count (None -> count of D >= 130)
champs = []                    # (n, D) records
big = []                       # n with D >= 30
best = -1
# for the exact count law: count of n < 3^t with D >= t, t <= 14
pow3 = [3 ** t for t in range(16)]
cnt_ge = {t: 0 for t in range(1, 16)}   # number of n < 3^t with D(n) >= t

CH = 10 ** 7
start = 1
while start <= N:
    stop = min(N, start + CH - 1)
    n = np.arange(start, stop + 1, dtype=np.int64)
    c = (n * u13) % P
    pos = tab[c]
    D = pos.astype(np.int16)
    # indices where the limb has no 2
    idx = np.nonzero(pos == LIMB)[0]
    for i in idx:
        D[i] = core.D(int(n[i])) if core.D(int(n[i])) is not None else -1
    # records
    mx = int(D.max())
    if mx > best:
        # find the first n in this chunk achieving a new record (process sequentially)
        for i in np.nonzero(D > best)[0]:
            v = int(D[i])
            if v > best and v >= 0:
                best = v
                champs.append((int(n[i]), v))
    for v in np.unique(D):
        dist[int(v)] = dist.get(int(v), 0) + int((D == v).sum())
    hi = np.nonzero(D >= 30)[0]
    big.extend((int(n[i]), int(D[i])) for i in hi)
    # exact count law
    for t in range(1, 16):
        if 3 ** t > stop:
            if 3 ** t <= start - 1:
                continue
            else:
                break
        # n < 3^t in this chunk: n in [start, 3^t - 1]
        m = int((3 ** t - 1 - start) + 1)
        if m > 0:
            cnt_ge[t] += int((D[:m] >= t).sum())
    start = stop + 1
    if (start - 1) % 10 ** 7 == 0:
        print(f"n up to {start-1}: {time.time()-t0:.1f}s", flush=True)

# patch: D = -1 means None (>=130); rename key
if -1 in dist:
    dist[None] = dist.pop(-1)

out = os.path.join(os.path.dirname(os.path.abspath(__file__)), f"census_D_{N}.txt")
with open(out, "w") as f:
    f.write(f"# Census D(n), n=1..{N}; u* mod 3^{core.NMAX}; D=None means no digit 2 in 130 digits\n")
    tot = sum(dist.values())
    f.write(f"# total {tot}\n")
    f.write("# D value : count : expected N*2^i/3^(i+1)\n")
    for k in sorted(dist, key=lambda z: (z is None, z)):
        exp = N * 2 ** k / 3 ** (k + 1) if k is not None else 0
        f.write(f"{k} : {dist[k]} : {exp:.1f}\n")
    f.write("# champions (n, D(n)) records\n")
    for n_, d_ in champs:
        f.write(f"{n_} {d_}\n")
    f.write(f"# all n with D >= 30: {len(big)}\n")
    for n_, d_ in big:
        f.write(f"B {n_} {d_}\n")
    f.write("# exact count law: #{1<=n<3^t : D(n) >= t} vs 2^t-1 (n=0 has D=inf and is excluded)\n")
    for t in range(1, 16):
        if 3 ** t <= N:
            f.write(f"t={t} count(n>=1)={cnt_ge[t]} expected 2^t-1={2**t-1} {'OK' if cnt_ge[t]==2**t-1 else 'MISMATCH'}\n")
print(open(out).read()[:3000])
print("written", out, f"{time.time()-t0:.1f}s")

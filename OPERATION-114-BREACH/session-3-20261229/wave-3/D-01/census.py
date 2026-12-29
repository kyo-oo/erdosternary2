#!/usr/bin/env python3
"""Task 1 census: D(n) for 1 <= n <= NMAX.  Lists every n with D(n) >= 20, the distribution,
the exact count law #{n < 3^t : D(n) >= t} = 2^t, and the survivor tree (two lifts per class)."""
import sys, time
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/D-01')
import numpy as np, core
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 7
t0 = time.time()
C = core.Census(LIMB=13, NMAX=130)
P, LIMB = C.P, C.LIMB
tab = np.frombuffer(C.TAB, dtype=np.uint8)
dist, big, champs, best = {}, [], [], -1
CH = 10 ** 6
for start in range(1, NMAX + 1, CH):
    stop = min(NMAX, start + CH - 1)
    n = np.arange(start, stop + 1, dtype=np.int64)
    pos = tab[(n * C.u13) % P]
    D = pos.astype(np.int32)
    for i in np.nonzero(pos == LIMB)[0]:
        v = C.D_big(int(n[i]))
        D[i] = -1 if v is None else v
    for i in np.nonzero(D > best)[0]:
        if D[i] > best and D[i] >= 0:
            best = int(D[i]); champs.append((int(n[i]), best))
    for v in np.unique(D):
        dist[int(v)] = dist.get(int(v), 0) + int((D == v).sum())
    big.extend((int(n[i]), int(D[i])) for i in np.nonzero(D >= 20)[0])
print(f"# census D(n), n=1..{NMAX}; D=-1 means no digit 2 in 130 digits.  [{time.time()-t0:.0f}s]")
print("# distribution  D : count : expected N*2^D/3^(D+1)")
for v in sorted(dist):
    exp = NMAX * 2 ** v / 3 ** (v + 1) if v >= 0 else 0
    print(f"{v} : {dist[v]} : {exp:.1f}")
print("# champions (n, D):", champs[1:])
print(f"# all n with D >= 20: {len(big)}")
for n, v in big:
    print(f"B {n} {v}")
# exact count law and tree structure
print("# exact count law #{0 <= n < 3^t : D(n) >= t} vs 2^t, and survivors S_t = {n mod 3^t : D(n) >= t}")
S = {0}
for t in range(1, 16):
    S2 = set()
    for r in S:
        for e in (0, 1, 2):
            n = r + e * 3 ** t
            d = (n * C.u % 3 ** (t + 1)) // 3 ** t
            if d != 2:
                S2.add(n)
    lifts = [sum(1 for e in (0,1,2) if (r + e * 3 ** t) in S2) for r in S]
    S = S2
    print(f"t={t:2d}: |S_t|={len(S):6d} (2^t={2**t:6d}) min lifts={min(lifts)} max lifts={max(lifts)}")

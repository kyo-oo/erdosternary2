#!/usr/bin/env python3
# ka03_census_numpy.py — KA-03 method A: FULL F1 census to 3^27 (every leaf of the S1 tree).
#
# MATH (all exact, int64 with proven bounds; no floats):
#   F1 := {n >= 1 : 4n^3 quiet}.  n = 3^a m, 3∤m: 4n^3 = 3^{3a} * 4m^3, so
#   4n^3 quiet <=> 4m^3 quiet (pure digit shift).  Primitives (3∤n) need n ≡ 1 (mod 3)
#   (4n^3 ≡ n^3 ≡ n mod 3 ∈ {0,1}, and 3∤n).
#   S1_t := {r mod 3^t : 3∤r, 4r^3 quiet mod 3^t}.  TREE LAW (Theorem A, all-or-nothing):
#     4(r + j*3^t)^3 = 4r^3 + 4r^2 j 3^{t+1} + 4 r j^2 3^{2t+1} + 4 j^3 3^{3t}
#                    ≡ 4r^3 (mod 3^{t+1}),
#   so digit_t(4c^3) is identical for all three children c = r + j*3^t:
#   S1_{t+1} = {r + j*3^t : r in S1_t, digit_t(4r^3) != 2, j in {0,1,2}}.
#   Level-27 leaves = ALL naturals n < 3^27, 3∤n, 4n^3 quiet mod 3^27 (3*2^25 = 100,663,296
#   if the count law holds to t=27).  Leaf is an F1 core iff digits 27..82 of 4n^3 quiet
#   too (4n^3 < 4*3^81 < 3^83).  Digits 27..36 filtered exactly via int64 (4n^3 mod 3^37);
#   survivors -> exact bigint full check.  Census members = cores x 3^a.
import sys, time, json
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-03")
import numpy as np
from ka03_lib import P3, emod4r3, quiet, first2

LOG = open("/home/z/breach-reports/K-work/KA-03/census_numpy.log", "w")
def log(*a):
    print(*a, flush=True)
    print(*a, file=LOG, flush=True)

B27 = P3[27]
t0 = time.time()

# ---------- Phase 1: full-array tree, levels 1..24; also snapshot S1_t (t<=12) ----------
R = np.array([1], dtype=np.int64)   # S1_1 = {1}
counts = {1: 1}
law_all = True
for t in range(1, 24):               # transitions t=1..23 build levels 2..24
    E = emod4r3(R, t + 1)
    gate = (E // np.int64(P3[t])) % 3
    Rf = R[gate <= 1]
    del E, gate
    p3 = np.int64(P3[t])
    R = np.concatenate((Rf, Rf + p3, Rf + 2 * p3))
    del Rf
    counts[t + 1] = len(R)
    exp = 3 * 2**(t - 1)
    ok = (len(R) == exp)
    law_all &= ok
    log(f"|S1_{t+1}| = {len(R)}  law 3*2^{t-1} = {exp}  {'OK' if ok else 'MISMATCH'}  [{time.time()-t0:.0f}s]")
assert law_all, "S1 count law broke at some level <= 24"
log(f"Phase1 done: level-24 array = {len(R)} nodes [{time.time()-t0:.0f}s]")

# snapshot S1_t sets for t=2..12 (for independent brute-force set-equality check)
small = {}
R2 = np.array([1], dtype=np.int64)
for t in range(1, 12):
    E = emod4r3(R2, t + 1)
    gate = (E // np.int64(P3[t])) % 3
    Rf = R2[gate <= 1]
    p3 = np.int64(P3[t])
    R2 = np.concatenate((Rf, Rf + p3, Rf + 2 * p3))
    small[t + 1] = sorted(R2.tolist())
    assert len(small[t + 1]) == 3 * 2**(t - 1)
json.dump(small, open("/home/z/breach-reports/K-work/KA-03/S1_small.json", "w"))
log("saved S1_t sets for t=2..12 (for brute-force set equality check)")

# ---------- Phase 2: chunked 24 -> 25 -> 26 -> 27 + leaf filtering ----------
CH = 1_000_000                      # level-24 parents per chunk
tot25 = tot26 = tot27 = 0
cores = []                           # F1 unit cores: 3∤n, n < 3^27, 4n^3 fully quiet
nchunks = (len(R) + CH - 1)//CH
log(f"Phase2: {nchunks} chunks of <= {CH} level-24 parents")

def leaf_filter(R27):
    """F1 cores among level-27 leaves R27 (4n^3 quiet at ALL digits 0..82)."""
    E37 = emod4r3(R27, 37)
    keep = ((E37 // np.int64(P3[27])) % 3) <= 1
    E37 = E37[keep]; Rf = R27[keep]
    for p in range(28, 37):
        keep = ((E37 // np.int64(P3[p])) % 3) <= 1
        E37 = E37[keep]; Rf = Rf[keep]
    out = []
    for u, e37 in zip(Rf.tolist(), E37.tolist()):
        E = 4 * u * u * u
        # cross-check int64 limb value against bigint at digit 27 (limb-bug tripwire)
        assert (E // P3[27]) % 3 == (e37 // P3[27]) % 3
        if quiet(E):
            out.append(u)
    return out

for ci in range(nchunks):
    Rc = R[ci*CH:(ci+1)*CH]
    E = emod4r3(Rc, 25); gate = (E // np.int64(P3[24])) % 3
    Rf = Rc[gate <= 1]; del E, gate
    p3 = np.int64(P3[24]); L25 = np.concatenate((Rf, Rf + p3, Rf + 2*p3)); del Rf
    tot25 += len(L25)
    E = emod4r3(L25, 26); gate = (E // np.int64(P3[25])) % 3
    Rf = L25[gate <= 1]; del E, gate
    p3 = np.int64(P3[25]); L26 = np.concatenate((Rf, Rf + p3, Rf + 2*p3)); del Rf
    tot26 += len(L26)
    E = emod4r3(L26, 27); gate = (E // np.int64(P3[26])) % 3
    Rf = L26[gate <= 1]; del E, gate
    p3 = np.int64(P3[26]); L27 = np.concatenate((Rf, Rf + p3, Rf + 2*p3)); del Rf
    tot27 += len(L27)
    got = []
    for s in range(0, len(L27), 4_000_000):
        got.extend(leaf_filter(L27[s:s+4_000_000]))
    del L27, L26, L25
    cores.extend(got)
    log(f"  chunk {ci+1}/{nchunks}: |L25|={tot25} |L26|={tot26} |L27|={tot27} cores+={len(got)}  [{time.time()-t0:.0f}s]")

log(f"|S1_25| = {tot25}  law 3*2^23 = {3*2**23}  {'OK' if tot25==3*2**23 else 'MISMATCH'}")
log(f"|S1_26| = {tot26}  law 3*2^24 = {3*2**24}  {'OK' if tot26==3*2**24 else 'MISMATCH'}")
log(f"|S1_27| = {tot27}  law 3*2^25 = {3*2**25}  {'OK' if tot27==3*2**25 else 'MISMATCH'}")

cores.sort()
assert len(set(cores)) == len(cores)
log(f"F1 unit cores < 3^27: {len(cores)}")
nq = [u for u in cores if not quiet(u)]
log(f"non-quiet cores (L1 falsifiers): {nq}")
for u in nq:
    log(f"   {u} first2(n) = {first2(u)}")
tot = 0
for u in cores:
    v = u
    while v < B27:
        tot += 1
        v *= 3
log(f"F1 members < 3^27 (cores x 3^a): {tot}")
with open("/home/z/breach-reports/K-work/KA-03/cores27.txt", "w") as f:
    for u in cores:
        f.write(f"{u}\n")
log(f"total time {time.time()-t0:.0f}s")

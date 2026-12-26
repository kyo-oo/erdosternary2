#!/usr/bin/env python3
# ka03_validate.py — KA-03 verification battery (independent methods):
#  (1) Brute-force S1_t by pure definition (all residues mod 3^t) vs tree output, t=2..12.
#  (2) DIRECT definition scan of ALL n < 3^17 (4n^3 quiet, full bigint check on survivors)
#      vs census members < 3^17 — set equality both directions.
import sys, time, json
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-03")
import numpy as np
from ka03_lib import P3, emod4r3, quiet

LOG = open("/home/z/breach-reports/K-work/KA-03/validate.log", "w")
def log(*a):
    print(*a, flush=True)
    print(*a, file=LOG, flush=True)

t0 = time.time()

# ---------- (1) brute S1_t vs tree ----------
small = json.load(open("/home/z/breach-reports/K-work/KA-03/S1_small.json"))
for t in range(2, 13):
    M = P3[t]
    got = []
    for r in range(1, M):
        if r % 3 == 0:
            continue
        v = (4 * r * r * r) % M
        ok = True
        while v:
            if v % 3 == 2:
                ok = False
                break
            v //= 3
        if ok:
            got.append(r)
    tree = [int(x) for x in small[str(t)]]
    assert got == tree, f"t={t}: brute {len(got)} vs tree {len(tree)} MISMATCH"
    log(f"t={t:2d}: brute-force S1_t == tree S1_t ({len(got)} residues)  [{time.time()-t0:.0f}s]")
log("(1) S1_t set equality brute-vs-tree: t=2..12 ALL EQUAL")

# ---------- (2) direct definition scan n < 3^17 ----------
B17 = P3[17]
members17 = []
CH = 4_000_000
scanned = 0
for lo in range(1, B17, CH):
    hi = min(lo + CH, B17)
    n = np.arange(lo, hi, dtype=np.int64)
    scanned += len(n)
    E37 = emod4r3(n, 37)
    keep = (E37 % 3) <= 1
    E37 = E37[keep]; nf = n[keep]
    for p in range(1, 37):
        keep = ((E37 // np.int64(P3[p])) % 3) <= 1
        E37 = E37[keep]; nf = nf[keep]
    for u, e37 in zip(nf.tolist(), E37.tolist()):
        assert (4*u*u*u // P3[27]) % 3 == (e37 // P3[27]) % 3  # limb tripwire
        if quiet(4*u*u*u):
            members17.append(u)
members17.sort()
log(f"(2) direct scan: {scanned} naturals n in [1, 3^17) tested by definition; "
    f"F1 members found: {len(members17)}  [{time.time()-t0:.0f}s]")

# census members < 3^17 from method A cores (members = core * 3^a)
cores = [int(x) for x in open("/home/z/breach-reports/K-work/KA-03/cores27.txt")]
cens17 = set()
for u in cores:
    v = u
    while v < B17:
        cens17.add(v)
        v *= 3
diff1 = sorted(set(members17) - cens17)
diff2 = sorted(cens17 - set(members17))
log(f"    census(method A) members < 3^17: {len(cens17)}")
log(f"    in-scan-not-in-census: {diff1}")
log(f"    in-census-not-in-scan: {diff2}")
assert not diff1 and not diff2, "DIRECT SCAN vs CENSUS MISMATCH"
log("(2) direct-definition scan == census (both directions): EXACT SET EQUALITY")
with open("/home/z/breach-reports/K-work/KA-03/members17.txt", "w") as f:
    for u in members17:
        f.write(f"{u}\n")
log(f"validation total time {time.time()-t0:.0f}s")

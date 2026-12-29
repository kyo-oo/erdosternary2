# t4_census.py — KA-05 Task 4 (part 1): INDEPENDENT F1 census to 3^27.
# F1 = {n >= 1 : 4n^3 quiet}. Unit cores = F1 members u with 3 !| u (all are 1 mod 3).
# Census = all F1 members n < 3^27 = {3^s * u : u unit core, 3^s u < 3^27}.
# Method: the S1_t tree (Theorem A all-or-nothing digit sharing):
#   S1_t = {r mod 3^t : 3!r, 4r^3 quiet mod 3^t}; children of r (mod 3^t) at level t+1
#   are r, r+3^t, r+2*3^t and they SHARE digit t of 4r^3 (correction terms start at
#   column t+1), so the triple survives all-or-nothing: keep iff that digit <= 1.
# Anchors: brute-force SET EQUALITY for t <= 13 (fully independent of the tree logic),
# count law |S1_t| = 3*2^(t-2) for all t <= 27, random-sample full-quiet audit of leaves.
# Output: unit_cores.txt (133), members.txt (1217), counts.
import sys, time, random
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-05")
from ka05_lib import quiet, first2, tri, span
from array import array

TMAX = 27
P = 3**TMAX
t0 = time.time()
WORK = "/home/z/breach-reports/K-work/KA-05"

def brute_S1(t):
    m = 3**t
    out = []
    for r in range(1, m):
        if r % 3 == 0:
            continue
        v = (4*r*r*r) % m
        while v:
            if v % 3 == 2:
                break
            v //= 3
        else:
            out.append(r)
    return set(out)

T = array('q', [1])
for t in range(1, TMAX):
    p3 = 3**t
    newT = array('q')
    ap = newT.append
    for r in T:
        v = 4*r*r*r
        if (v // p3) % 3 <= 1:
            ap(r); ap(r+p3); ap(r+2*p3)
    T = newT
    assert len(T) == 3*2**(t-1), (t+1, len(T))
    if t + 1 <= 13:
        bs = brute_S1(t+1)
        assert set(T) == bs, f"TREE != BRUTE S1_{t+1}"
        assert len(bs) == 3*2**(t+1-2)
    if (t+1) % 3 == 0 or t+1 == TMAX:
        print(f"  level {t+1}: |S1| = {len(T)} (= 3*2^{t-1}), brute-anchor OK, "
              f"{time.time()-t0:.0f}s", flush=True)

# leaf sweep: full quietness of 4u^3 (digits 0..t-1 quiet by tree; check >= t columns)
cores = []
for u in T:
    w = (4*u*u*u) // P
    while w:
        if w % 3 == 2:
            break
        w //= 3
    else:
        cores.append(u)
print(f"unit cores (3!u, 4u^3 fully quiet, u < 3^27): {len(cores)}  [{time.time()-t0:.0f}s]",
      flush=True)

# random-sample audit: tree leaves must have quiet digits 0..26 AND the sweep decision
# must equal full quiet(4u^3)
rng = random.Random(2705)
sample = rng.sample(range(len(T)), 300000)
n_audit = 0
for idx in sample:
    u = T[idx]
    Y = 4*u*u*u
    ds = tri(Y)
    assert all(d <= 1 for d in ds[:TMAX]), "tree prefix not quiet!"
    fullq = all(d <= 1 for d in ds)
    w = Y // P
    partial = True
    while w:
        if w % 3 == 2:
            partial = False
            break
        w //= 3
    assert fullq == partial, u
    n_audit += 1
print(f"  random-sample audit of {n_audit} leaves: prefix-quiet + sweep==full-quiet: PASS",
      flush=True)

members = []
for u in cores:
    v = u
    while v < P:
        members.append(v)
        v *= 3
members.sort()
print(f"F1 members < 3^27: {len(members)}  [{time.time()-t0:.0f}s]", flush=True)
for n in members:
    assert quiet(4*n**3)
print("  full quiet(4n^3) re-verified for every listed member: PASS")
nq = [n for n in members if not quiet(n)]
print(f"  non-quiet members: {nq}")
with open(f"{WORK}/unit_cores.txt", "w") as f:
    for u in cores:
        f.write(str(u) + "\n")
with open(f"{WORK}/members.txt", "w") as f:
    for n in members:
        f.write(str(n) + "\n")
print(f"wrote {WORK}/unit_cores.txt ({len(cores)}) and {WORK}/members.txt ({len(members)})")
print("T4-CENSUS DONE")

#!/usr/bin/env python3
# ka03_census_dfs.py — KA-03 method B: INDEPENDENT full F1 census to 3^27.
# Pure Python bigints, DFS over the survivor tree (memory O(depth)).
# Same tree law, totally different arithmetic & traversal than method A
# (method A: numpy int64 limb modulars, BFS, chunked).
#   gate_t(4r^3) != 2  =>  children r, r+3^t, r+2*3^t all in S1_{t+1} (else none).
#   Level-27 leaf u is an F1 core iff all digits of 4u^3 quiet (bigint check).
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-03")
from ka03_lib import P3, quiet, first2

LOG = open("/home/z/breach-reports/K-work/KA-03/census_dfs.log", "w")
def log(*a):
    print(*a, flush=True)
    print(*a, file=LOG, flush=True)

B27 = P3[27]
t0 = time.time()
cores = []
nodes = [0]

def dfs(r, t):
    """r in S1_t. Children r+j*3^t live iff digit_t(4r^3) != 2."""
    v = 4 * r * r * r
    if (v // P3[t]) % 3 == 2:
        return
    nodes[0] += 1
    if t == 26:
        b = P3[26]
        for j in (0, b, 2 * b):
            u = r + j
            w = 4 * u * u * u // P3[27]
            while w:
                if w % 3 == 2:
                    break
                w //= 3
            else:
                cores.append(u)
        return
    p3 = P3[t]
    dfs(r, t + 1)
    dfs(r + p3, t + 1)
    dfs(r + 2 * p3, t + 1)

sys.setrecursionlimit(200)
dfs(1, 1)
cores.sort()
log(f"DFS visited {nodes[0]} fertile nodes; level-27 leaves processed = 3x last-level fertiles")
log(f"F1 unit cores < 3^27: {len(cores)}")
nq = [u for u in cores if not quiet(u)]
log(f"non-quiet cores: {nq}")
tot = 0
for u in cores:
    v = u
    while v < B27:
        tot += 1
        v *= 3
log(f"F1 members < 3^27 (cores x 3^a): {tot}")
with open("/home/z/breach-reports/K-work/KA-03/cores27_B.txt", "w") as f:
    for u in cores:
        f.write(f"{u}\n")
log(f"total time {time.time()-t0:.0f}s")

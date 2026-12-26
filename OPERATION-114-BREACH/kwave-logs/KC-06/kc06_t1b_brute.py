# kc06_t1b_brute.py — KC-06 second method: FULLY INDEPENDENT brute-force member census.
# For EVERY n in [1, 3^T) (no tree, no 3-stripping, no ladder law): quiet(n^3) directly.
# SET EQUALITY with the tree+census member list (kc06_t1_census.py output) is the
# double-verification demanded by the brief for the census itself.
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-06")
from kc06_lib import quiet

WORK = "/home/z/breach-reports/K-work/KC-06"
for T in (13, 15):
    t0 = time.time()
    P = 3 ** T
    found = []
    ap = found.append
    for n in range(1, P):
        v = n * n * n
        while v:
            if v % 3 == 2:
                break
            v //= 3
        else:
            ap(n)
    M = [int(x) for x in open(f"{WORK}/f0_members{T}.txt").read().split()]
    assert sorted(found) == M, f"BRUTE != CENSUS at 3^{T}"
    print(f"3^{T}: FULL BRUTE (every n < 3^{T}, direct quiet(n^3)): {len(found)} members "
          f"found; SET EQUALITY with tree census list: PASS  [{time.time()-t0:.0f}s]",
          flush=True)
print("T1B DONE")

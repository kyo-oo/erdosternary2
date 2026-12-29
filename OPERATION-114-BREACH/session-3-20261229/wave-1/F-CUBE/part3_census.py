"""Part 3: census of F_eps = {n >= 1 : 4^eps * n^3 quiet} for n <= 3^12 (and extended by tree pruning).
Outputs census data to census.json for later analysis.
"""
import sys, json, time
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE")
from engine import quiet

def census(eps, N):
    out = []
    m4 = 4 ** eps
    for n in range(1, N + 1):
        if quiet(m4 * n ** 3):
            out.append(n)
    return out

t0 = time.time()
N = 3 ** 12
F0 = census(0, N)
F1 = census(1, N)
t1 = time.time()
print(f"brute census to 3^12={N}: |F0|={len(F0)} |F1|={len(F1)} time={t1-t0:.1f}s")
json.dump({"N": N, "F0": F0, "F1": F1}, open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE/census12.json", "w"))

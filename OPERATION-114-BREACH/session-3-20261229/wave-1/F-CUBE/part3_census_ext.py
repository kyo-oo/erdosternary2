"""Extended brute census to 3^16 (both eps)."""
import sys, json, time
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE")
from engine import quiet
def census(eps, N):
    out = []; m4 = 4 ** eps
    for n in range(1, N + 1):
        if quiet(m4 * n ** 3):
            out.append(n)
    return out
t0 = time.time(); N = 3 ** 16
F0 = census(0, N); F1 = census(1, N)
print(f"brute census to 3^16={N}: |F0|={len(F0)} |F1|={len(F1)} time={time.time()-t0:.1f}s")
for k in range(10, 17):
    Nk = 3 ** k
    print(f"  n <= 3^{k}: |F0|={sum(1 for n in F0 if n <= Nk)} |F1|={sum(1 for n in F1 if n <= Nk)}")
json.dump({"N": N, "F0": F0, "F1": F1}, open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE/census16.json", "w"))

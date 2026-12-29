"""Independent census of F_eps via the survivor tree (no brute force over n).
Node at depth t: n mod 3^t with 4^eps n^3 quiet mod 3^t. Children: n + d 3^t (d=0,1,2), tested at depth t+1.
At depth N the fully-quiet survivors (n>=1) plus 3^N are exactly F_eps ∩ [1, 3^N]."""
import sys, json, time
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-02")
from engine_i02 import quiet

N = int(sys.argv[1]) if len(sys.argv) > 1 else 18
OUT = sys.argv[2] if len(sys.argv) > 2 else None
res = {}
for eps in (0, 1):
    m = 4 ** eps
    t0 = time.time()
    cur = [n for n in range(3) if quiet(m * n ** 3 % 3)]
    hist = {1: len(cur)}
    for t in range(1, N):
        mod = 3 ** (t + 1)
        b3 = 3 ** t
        nxt = []
        for n in cur:
            # digit t of 4^eps n^3 is independent of the new ternary digit d of n:
            # (n + d 3^t)^3 = n^3 + 3^{t+1} n^2 d + 3^{2t+1} n d^2 + 3^{3t} d^3 == n^3 (mod 3^{t+1})
            if ((m * n ** 3) % mod) // b3 in (0, 1):
                nxt.extend((n, n + b3, n + 2 * b3))
        # safety net: direct child test for small depths
        if t <= 8:
            allc = [n + d * b3 for n in cur for d in (0, 1, 2)]
            if sorted(nxt) != sorted(c for c in allc if quiet((m * c ** 3) % mod)):
                print("SAFETY NET TRIPPED at depth", t)
        cur = nxt
        hist[t + 1] = len(cur)
    F = sorted(n for n in cur if n >= 1 and quiet(m * n ** 3))
    F.append(3 ** N)
    res[eps] = F
    print(f"eps={eps}: survivors per depth {hist}  ({time.time()-t0:.1f}s)")
    print(f"   |F_{eps} ∩ [1,3^{N}]| = {len(F)}")
    for k in range(10, N + 1):
        Nk = 3 ** k
        print(f"   n <= 3^{k}: |F_{eps}|={sum(1 for n in F if n <= Nk)}", end="")
    print()
if OUT:
    json.dump({"N": 3 ** N, "F0": res[0], "F1": res[1]}, open(OUT, "w"))

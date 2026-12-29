import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07")
from i07lib import *
import time

# 1. pinned u* vs independent limit reference at the precisions used
for N in (50, 80, 100, 13):
    print("u* check N=%d:" % N, ustar(N) == ustar_limit(N), ustar(N) == ustar_limit(N, t=N + 1))

# 2. chart census
t0 = time.time()
ch = charts(5000)
from collections import Counter
print("charts K<=5000:", len(ch), sorted(Counter(s for _, s, _, _ in ch).items()), "%.1fs" % (time.time() - t0))
ch3 = charts(3000)
print("charts K<=3000:", len(ch3), sorted(Counter(s for _, s, _, _ in ch3).items()))

# 3. smoke: one chart
K, s, a, j = 4, 1, 1, 1
r = analyse(K, s, a, j, 40, direct=True)
print("K=4 ok_sum", r["ok_sum"], "ok_digits", r["ok_digits"], "b0", r["b0"], "bound", r["bound_ok"])
print("Gamma rows 0..22:", [r["gamma"][s + 1 + i] for i in range(23)])
print("first2", r["first2"], "fcar", r["fcar"], "g_first", r["g_first"])
K, s, a, j = 5, 1, 2, 1
r = analyse(K, s, a, j, 40)
print("K=5 (s=1,a=2) ok_sum", r["ok_sum"], "ok_digits", r["ok_digits"], "b0", r["b0"], "first2", r["first2"])

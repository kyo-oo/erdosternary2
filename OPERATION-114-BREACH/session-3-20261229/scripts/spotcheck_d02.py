# Command spot-check of seat D02: record values of D(n) and the first champions n_t.
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts')
from audit_intelligence import ustar_mod
N = 60
u = ustar_mod(N)
def dig(x, p): return (x // 3 ** p) % 3
def D(n):
    x = (n * u) % 3 ** N
    for p in range(N):
        if dig(x, p) == 2: return p
    return None
for n, exp in [(7, 14), (679, 19), (4111, 22), (5215, 27), (2729236, 33), (3495775, 45), (94385925, 48), (1701, None), (567, None)]:
    print("D(%d) =" % n, D(n), "(claimed %s)" % exp)
# smallest n with D(n) >= t, for t = 1..16, by direct scan up to 4111
best = {}
for n in range(1, 4112):
    d = D(n)
    if d is not None:
        for t in range(1, d + 1):
            best.setdefault(t, n)
print("n_t for t=1..16:", [best.get(t) for t in range(1, 17)])
print("claimed        : [1, 3, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 21, 63]")

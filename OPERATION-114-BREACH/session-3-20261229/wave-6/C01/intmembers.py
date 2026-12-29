"""Integer quiet Y < 3^30 with Y^3 quiet (resp. 4Y^3 quiet): classify primitives vs shift products."""
import sys, time, pickle
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, support

t0 = time.time()
P = 30
def integer_members(mult):
    nodes = [0, 1]
    for p in range(1, P):
        m = 3 ** (p + 2)
        nxt = []
        for n in nodes:
            for e in (0, 1):
                nn = n + e * 3 ** p
                if quiet((mult * nn ** 3) % m):
                    nxt.append(nn)
        nodes = nxt
        if p % 10 == 0:
            print("  level", p, len(nodes), flush=True)
    return sorted(n for n in nodes if quiet(mult * n ** 3))

def span(n):
    s = support(n)
    return (s[-1] + 1) if s else 0

def strip_shift_products(M):
    """M sorted list of quiet integers with quiet cube (mult=1). Mark those = c*(3^j+1), c in M."""
    S = set(M)
    prim = []
    for y in M:
        if y == 0:
            continue
        is_sp = False
        j = 1
        while 3 ** j + 1 <= y:
            d = 3 ** j + 1
            if y % d == 0 and (y // d) in S and span((y // d) ** 3) + 2 <= j:
                is_sp = True
                break
            j += 1
        if not is_sp:
            prim.append(y)
    return prim

M0 = integer_members(1)
print("integer quiet Y < 3^30 with Y^3 quiet:", len(M0), "time", round(time.time() - t0), flush=True)
prim0 = strip_shift_products(M0)
print("primitives (not clean shift product of a smaller member):", len(prim0))
for y in prim0:
    print("  y=%d S=%s" % (y, support(y)))
pickle.dump((M0, prim0), open('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01/M0.pkl', 'wb'))
print("time", round(time.time() - t0))

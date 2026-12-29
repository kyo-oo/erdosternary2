"""Task 2 structure: double trees per level, supports of quiet members, core digits."""
import sys, pickle
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, support, digs

F0u, F1u = pickle.load(open('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01/F_units.pkl', 'rb'))
P = 30
def double_tree(mult, also_quiet_cube):
    """nodes n mod 3^p, n quiet mod 3^p, mult*n^3 quiet mod 3^(p+1) [and n^3 quiet if also_quiet_cube]."""
    levels = [[0, 1]]
    for p in range(1, P):
        m = 3 ** (p + 2)
        nxt = []
        for n in levels[-1]:
            for e in (0, 1):
                nn = n + e * 3 ** p
                if not quiet(mult * nn ** 3 % m):
                    continue
                if also_quiet_cube and not quiet(nn ** 3 % m):
                    continue
                nxt.append(nn)
        levels.append(nxt)
    return [len(x) for x in levels]
c0 = double_tree(1, False)
c1 = double_tree(4, False)
cb = double_tree(4, True)
print("level p: 1..%d  counts of quiet n mod 3^p with n^3 quiet mod 3^(p+1):" % P)
print(c0)
print("same with 4n^3 quiet:", c1)
print("same with both n^3 and 4n^3 quiet:", cb)

Q0 = sorted(n for n in F0u if quiet(n))
print("quiet units < 3^20 with quiet cube:", len(Q0))
sizes = {}
for n in Q0:
    sizes[len(support(n))] = sizes.get(len(support(n)), 0) + 1
print("by support size:", sorted(sizes.items()))
print("supports of those with |S| >= 3 (MSB-first positions):")
for n in Q0:
    s = support(n)
    if len(s) >= 3:
        print("  n=%d S=%s" % (n, s))
print("supports with |S| = 2 (gaps):", sorted(set(s[1] - s[0] for n in Q0 for s in [support(n)] if len(s) == 2)))

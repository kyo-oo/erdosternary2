"""Task 2 census: separate unit trees for n^3 and 4n^3, counts per level, double trees."""
import sys, time, pickle
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, no11, support

t0 = time.time()
P = 20
def unit_tree(mult):
    """nodes n mod 3^p with mult*n^3 quiet mod 3^(p+1), unit n; returns list per level."""
    levels = [[1]]  # level 1: n mod 3
    for p in range(1, P):
        m = 3 ** (p + 2)
        nxt = []
        for n in levels[-1]:
            for e in (0, 1, 2):
                nn = n + e * 3 ** p
                if quiet((mult * nn ** 3) % m):
                    nxt.append(nn)
        levels.append(nxt)
    return levels

L0 = unit_tree(1)
L1 = unit_tree(4)
print("unit tree sizes per level 1..20 (n^3):", [len(x) for x in L0[1:]])
print("unit tree sizes per level 1..20 (4n^3):", [len(x) for x in L1[1:]])
S0 = set(L0[P - 1]); S1 = set(L1[P - 1])
F0u = sorted(n for n in S0 if quiet(n ** 3))
F1u = sorted(n for n in S1 if quiet(4 * n ** 3))
print("units < 3^20 with n^3 quiet:", len(F0u), " with 4n^3 quiet:", len(F1u))
print("  both:", len(set(F0u) & set(F1u)), " 4n^3 quiet only:", len(set(F1u) - set(F0u)), " n^3 quiet only:", len(set(F0u) - set(F1u)))

def full_count(U, bound_pow=P):
    c = 1
    for m in U:
        a = 0
        while 3 ** a * m < 3 ** bound_pow:
            c += 1
            a += 1
    return c
print("F_0 below 3^20:", full_count(F0u), " F_1 below 3^20:", full_count(F1u))
# check against brute force at 3^14: expect 201 and 196
print("F_0 below 3^14:", full_count([m for m in F0u if m < 3 ** 14], 14), "(brute 201)  F_1 below 3^14:", full_count([m for m in F1u if m < 3 ** 14], 14), "(brute 196)")

# quiet members
Q0 = [n for n in F0u if quiet(n)]
Q1 = [n for n in F1u if quiet(n)]
Q1only = [n for n in Q1 if not quiet(n ** 3)]
print("quiet units < 3^20 in F_0:", len(Q0), " in F_1:", len(Q1), " in F_1 with loud cube:", len(Q1only))
print("F_1 units with loud cube:", len([n for n in F1u if not quiet(n ** 3)]), " of which loud n:", len([n for n in F1u if not quiet(n ** 3) and not quiet(n)]))
loudF1 = sorted(n for n in F1u if not quiet(n))
print("loud units in F_1 < 3^20:", len(loudF1), " smallest:", loudF1[:6])
loudF0 = sorted(n for n in F0u if not quiet(n))
print("loud units in F_0 < 3^20:", len(loudF0), " smallest:", loudF0[:6])
for c in (562, 7489, 61933):
    print("core", c, "cube quiet:", quiet(c ** 3), " 4cube quiet:", quiet(4 * c ** 3), " v3:", (lambda n: next(k for k in range(100) if n % 3 ** (k + 1)))(c))
print("time", round(time.time() - t0, 1))
pickle.dump((F0u, F1u), open('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01/F_units.pkl', 'wb'))

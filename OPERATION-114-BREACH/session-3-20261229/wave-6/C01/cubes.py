"""Task 1 (Z_3 part, corrected window) and Task 2: cubes, F_eps, double tree."""
import sys, time
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, no11, support, quiet_numbers

t0 = time.time()
# --- corrected Z_3 tree for squares: node Y mod 3^p, Y quiet mod 3^p, Y^2 quiet mod 3^(2p-1)
nodes = [0]
counts = []
for p in range(1, 21):
    nxt = []
    m = 3 ** (2 * p - 1)
    for y in nodes:
        for e in (0, 1):
            yy = y + e * 3 ** (p - 1)
            if quiet(yy * yy % m):
                nxt.append(yy)
    nodes = nxt
    counts.append(len(nodes))
print("Z_3 square tree (window 2p-1), levels 1..20:", counts)
print("  == [p+1 for p in 1..20]:", counts == [p + 1 for p in range(1, 21)])

# --- F_0, F_1 below 3^20 via the unit tree (level 20), then integer check on n^3
P = 20
unit_nodes = [1, 2]
for p in range(1, P):
    m = 3 ** (p + 2)
    nxt = []
    for n in unit_nodes:
        for e in (0, 1, 2):
            nn = n + e * 3 ** p
            if quiet((nn ** 3) % m):
                nxt.append(nn)
    unit_nodes = nxt
print("unit tree level", P, ": n mod 3^20 with n^3 quiet mod 3^21 ->", len(unit_nodes), "(2^20 =", 2 ** 20, ")")
F0u = [n for n in unit_nodes if quiet(n ** 3)]
F1u = [n for n in unit_nodes if quiet(4 * n ** 3)]
print("units m < 3^20 with m^3 quiet:", len(F0u), "; with 4m^3 quiet:", len(F1u))
# full counts below 3^20 (n = 3^a m, m unit or n = 0)
def full_count(U):
    c = 1  # n = 0
    for m in U:
        a = 0
        while 3 ** a * m < 3 ** P:
            c += 1
            a += 1
    return c
print("F_0 below 3^20 (n^3 quiet):", full_count(F0u), " ; F_1 below 3^20 (4n^3 quiet):", full_count(F1u))
print("units with both m^3 and 4m^3 quiet:", len([m for m in F0u if m in set(F1u)]),
      "; units with m^3 loud and 4m^3 quiet:", len([m for m in F1u if not quiet(m ** 3)]))
print("time", round(time.time() - t0, 1))
import pickle
pickle.dump((F0u, F1u), open('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01/F_units.pkl', 'wb'))

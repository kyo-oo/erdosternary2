"""Task 1: squares. Exhaustive below 3^16, and tree search in Z_3 modulo 3^20."""
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, quiet_numbers

P = 16
sol = [y for y in quiet_numbers(P) if quiet(y * y)]
print("quiet Y < 3^16 with Y^2 quiet:", len(sol))
print("  equals {0} u {3^a : a<16}?", sol == [0] + [3 ** a for a in range(P)])
print("  members:", sol)

# loud Y with quiet square, below 3^12 (context only)
P2 = 12
loud_q = [y for y in range(1, 3 ** P2) if (not quiet(y)) and quiet(y * y)]
print("loud Y < 3^12 with Y^2 quiet:", len(loud_q), " smallest:", loud_q[:12])

# tree search in Z_3: nodes = Y mod 3^p with Y quiet mod 3^p and Y^2 quiet mod 3^p
nodes = [0]  # level 0
print("level : #nodes (Y quiet mod 3^p and Y^2 quiet mod 3^p)")
for p in range(1, 21):
    nxt = []
    m = 3 ** p
    for y in nodes:
        for e in (0, 1):
            yy = y + e * 3 ** (p - 1)
            if quiet(yy * yy % m):
                nxt.append(yy)
    nodes = nxt
    if p <= 6 or p % 5 == 0 or p == 20:
        print(p, len(nodes), "expected p+1 =", p + 1)
print("level-20 nodes == {0,1,3,...,3^19}:", nodes == [0] + [3 ** a for a in range(20)])

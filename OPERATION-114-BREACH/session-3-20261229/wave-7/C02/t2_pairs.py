# Task 2: X*(1+3^m) = 4^f * Y, X quiet, Y quiet, f >= 1, m >= L(X), m <= 24, X < 3^12, N >= 4^5
import sys
def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def L(x):
    l = 0
    while x:
        x //= 3
        l += 1
    return l

quietX = [x for x in range(1, 3**12) if quiet(x)]
sols = []
small = 0
for x in quietX:
    lx = L(x)
    for m in range(lx, 25):
        N = x * (1 + 3**m)
        if N < 4**5:
            small += 1
            continue
        v2 = (N & -N).bit_length() - 1
        for f in range(1, v2 // 2 + 1):
            Y = N >> (2 * f)
            if quiet(Y):
                sols.append((x, m, f, Y))
print("pairs (X,m) with X<3^12 quiet, m in [L,24]:", sum(25 - L(x) for x in quietX), " skipped small (N<4^5):", small)
print("solutions:", len(sols))
# classify
div = [s for s in sols if (s[0] % 4**s[2]) == 0]
nondiv = [s for s in sols if (s[0] % 4**s[2]) != 0]
print("with 4^f | X:", len(div), " without:", len(nondiv))
qdiv = [s for s in div if quiet(s[0] // 4**s[2])]
print("  of which X/4^f quiet:", len(qdiv), " X/4^f NOT quiet:", len(div) - len(qdiv))
print("f values (divisible case):", sorted(set(s[2] for s in div)))
print("f values (non-divisible case):", sorted(set(s[2] for s in nondiv)))
print("m parity in non-divisible case: odd", sum(1 for s in nondiv if s[1] % 2), "even", sum(1 for s in nondiv if s[1] % 2 == 0))
print("sample non-divisible:", nondiv[:10])
ex = [s for s in div if not quiet(s[0] // 4**s[2])]
print("sample divisible but X/4^f not quiet:", ex[:10])
with open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/C02/t2_solutions.txt", "w") as fo:
    for s in sols:
        fo.write("%d %d %d %d\n" % s)

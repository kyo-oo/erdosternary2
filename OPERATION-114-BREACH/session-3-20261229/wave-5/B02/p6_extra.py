"""B02 part 6: extra candidates -- 3-adic inverse X -> X^{-1}, and cyclic rotation (x 3^j mod 3^L-1)."""
import sys
KM = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
P = 12
def digs(x):
    out = []
    while x:
        out.append(x % 3); x //= 3
    return out
def quiet_low(x, P):
    return all((x // 3 ** i) % 3 != 2 for i in range(P))

# 1. inverse: 4^{-K} in Z_3 quiet below column P ?   (4 is a unit; 4^{-K} = inverse of 4^K mod 3^P)
inv_quiet = [K for K in range(1, KM + 1) if quiet_low(pow(pow(4, K, 3 ** P), -1, 3 ** P), P)]
print("K in [1,%d] with 4^{-K} quiet below column %d:" % (KM, P), inv_quiet)
print("1/4 in Z_3, low digits:", digs(pow(4, -1, 3 ** 8)))

# 2. rotation: x quiet (L digits) <=> 3^j x mod (3^L-1) quiet for every j  -- check on all x < 3^7 and on 4^K
bad = 0
for L in (3, 5, 7):
    M = 3 ** L - 1
    for x in range(1, 3 ** L):
        q = all(d != 2 for d in digs(x))
        for j in range(L):
            y = pow(3, j, M) * x % M
            if all(d != 2 for d in digs(y)) != q:
                bad += 1
print("rotation-equivalence violations (all x < 3^3, 3^5, 3^7; all j):", bad)
# the family derived from a hypothetical quiet 4^K: N_j = 3^j 4^K mod (3^L - 1)
K = 4; L = len(digs(4 ** K)); M = 3 ** L - 1
print("K=4: rotations", [pow(3, j, M) * 4 ** K % M for j in range(L)], " all quiet:", all(all(d != 2 for d in digs(pow(3, j, M) * 4 ** K % M)) for j in range(L)))
# 3. X+1 dead: digit0(4^K + 1) = 2 for all K<=KM ;  -4^K (mod 3^P) has digit0 = 2
print("digit0(4^K+1)==2 for K<=2000:", all((4 ** K + 1) % 3 == 2 for K in range(KM + 1)),
      "; digit0(-4^K)==2:", all((-pow(4, K, 3 ** P)) % 3 == 2 for K in range(200)))

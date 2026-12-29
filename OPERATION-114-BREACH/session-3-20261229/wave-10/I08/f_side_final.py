# I08 final check of the side result (4^x = 1 + 3x in Z_3), python3 -I.
# Tree from ALL residues mod 3^5 (B03 T9 convention S_m), lifted to level 40; then the descent structure at level 30.
def ok(x, m):                       # 4^x = 1 + 3x (mod 3^(m+2)), x taken mod 3^(m+1)
    M = 3 ** (m + 2)
    return pow(4, x, M) == (1 + 3 * x) % M

def v3(x, cap=10 ** 9):
    v = 0
    while x != 0 and x % 3 == 0 and v < cap:
        x //= 3; v += 1
    return v

S = [x for x in range(3 ** 5) if ok(x, 4)]
print("level m=4 (x mod 3^5, eq. mod 3^7): %d residues (brute force over 243)" % len(S))
for m in range(5, 41):
    S = [x + t * 3 ** m for x in S for t in range(3) if ok(x + t * 3 ** m, m)]
    assert len(S) == 21, (m, len(S))
print("levels m = 5..40: 21 residues at every level (every child tested).")
m = 29; M = 3 ** (m + 1)
# recompute S_29 from S_40 is impossible downwards; recompute forward quickly
S = [x for x in range(3 ** 5) if ok(x, 4)]
for mm in range(5, 30):
    S = [x + t * 3 ** mm for x in S for t in range(3) if ok(x + t * 3 ** mm, mm)]
half = (M - 1) // 2
T29 = sorted(set(x % 3 ** 29 for x in S))          # the 7 classes mod 3^29 (g = 0 mod 3^29)
print("x mod 3^30 with 4^x = 1+3x (mod 3^32): %d residues; classes mod 3^29: %d" % (len(S), len(T29)))
print("   classes mod 3^29:", T29)
print("   0, 1, -1/2 present:", 0 in T29, 1 in T29, ((3 ** 29 - 1) // 2) in T29)
# which of the 7 classes have a child at level 30 (g = 0 mod 3^30)?
for x0 in T29:
    kids = [t for t in range(3) if ok(x0 + t * 3 ** 29, 30)]
    print("   class x0=%d : children at next level: %s" % (x0, kids))
# series check of Strassmann's data with enough terms: g(x) = (4^x-1-3x)/9 = sum_{k>=1} a_k x^k
N = 20; t = 24
u = ((pow(4, 3 ** t, 3 ** (N + t + 1)) - 1) // 3 ** (t + 1)) % 3 ** N
u2 = ((pow(4, 3 ** (t + 1), 3 ** (N + t + 2)) - 1) // 3 ** (t + 2)) % 3 ** N
assert u == u2
Mq = 3 ** N
a = {1: ((u - 1) // 3) % Mq}
for k in range(2, 25):
    fk = 1
    for j in range(2, k + 1): fk *= j
    e = v3(fk); assert k - 2 >= e
    a[k] = pow(3, k - 2 - e, Mq) * pow(u, k, Mq) % Mq * pow(fk // 3 ** e, -1, Mq) % Mq
print("v_3(a_k), k=1..24:", [v3(a[k]) for k in range(1, 25)])
for x in (2, 3, 5, 7, 10, 100):
    g = ((pow(4, x, 3 ** (N + 2)) - 1 - 3 * x) // 9) % Mq
    series = sum(a[k] * pow(x, k, Mq) for k in range(1, 25)) % Mq
    print("   g(%d) mod 3^20: direct %d, series %d, equal %s" % (x, g, series, g == series))
print("v_3(u*-1) = %d (g'(0) unit), v_3(4u*-1) = %d (g'(1) = (4u*-1)/3 has v_3 = %d), v_3(u*+2) = %d (g'(-1/2) = -(u*+2)/6 has v_3 = %d)"
      % (v3(u - 1), v3(4 * u - 1), v3(4 * u - 1) - 1, v3(u + 2), v3(u + 2) - 1))

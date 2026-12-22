#!/usr/bin/env python3
# M09 follow-ups: P2 at k=2,3; P4 branch-diff orientation fix; verdict trend k=13..16.
PREC = 65; M = 3 ** PREC
inv = lambda a, m: pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M; k += 1
ustar = L4 // 3
assert ustar % 3**20 == 235352482
def Elist(k):
    p3 = [3**i for i in range(k)]
    return [sum(((mask >> i) & 1) * p3[i] for i in range(k)) for mask in range(1 << k)]

# P2: k=2,3 (does E^x.E^x = principal units hold from the start?)
for k in (2, 3):
    U = [x for x in Elist(k) if x % 3 == 1]; m = 3**k
    P = {a * b % m for a in U for b in U}
    print(f"P2 k={k}: |U|={len(U)} |P|={len(P)} principal=3^(k-1)={3**(k-1)} equal: {P == set(range(1, m, 3))}")

# P4: branch diffs must lie in {+/- 3^(k-1) * (n^-1 mod 3)}
for n in (2, 5, 7):
    for k in range(4, 9):
        m = 3**k; i = inv(n, m)
        S = sorted({e * i % m for e in Elist(k)})
        m0 = 3**(k-1)
        byred = {}
        for x in S: byred.setdefault(x % m0, []).append(x)
        dexp = 3**(k-1) * (i % 3) % m
        difs = {(v[1] - v[0]) % m for v in byred.values()}
        assert difs <= {dexp, (m - dexp) % m}, (n, k, difs, dexp)
    print(f"P4 n={n}: all lift-pairs differ by +/- 3^(k-1)*(n^-1 mod 3), n^-1 mod 3 = {inv(n,27)%3}: OK for k=4..8")

# VERDICT extension: witness counts k=6..16 vs borderline-dimension prediction (4/3)^k/2
print("\nVERDICT trend: witnesses b with u*^-1*b in E_k, k=6..16")
for k in range(6, 17):
    m = 3**k; ui = inv(ustar % m, m)
    Eset = set(Elist(k))
    hits = [b for b in Elist(k) if b % 3 == 1 and (ui * b) % m in Eset]
    print(f"k={k:2d}: witnesses={len(hits):3d}   (4/3)^k/2 = {(4/3)**k/2:6.1f}")
    if k == 16 and hits:
        b = hits[0]; a = ui * b % m
        print(f"   k=16 witness: a={a}, b={b}, u*·a ≡ b mod 3^16: {ustar * a % m == b}")

# k=12 witness arithmetic, both directions
m = 3**12; ui = inv(ustar % m, m)
b = 253; a = ui * b % m
print("\nk=12 witness a=%d b=%d: a in E_12: %s, b in E_12: %s, u*·a ≡ b mod 3^12: %s"
      % (a, all((a // 3**i) % 3 in (0, 1) for i in range(12)),
         all((b // 3**i) % 3 in (0, 1) for i in range(12)), ustar * a % m == b))
print("a ternary:", ''.join(str((a // 3**i) % 3) for i in range(11, -1, -1)),
      " b ternary:", ''.join(str((b // 3**i) % 3) for i in range(11, -1, -1)))

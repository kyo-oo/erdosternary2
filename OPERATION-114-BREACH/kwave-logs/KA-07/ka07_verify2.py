#!/usr/bin/env python3
# KA-07: second-method verification of census results + masking exhibits.
# (a) re-verify T for every census 3-free EXCEPTION (F0: 28,244,730,2188,6562;
#     F1: 1,4,13,40,121,364,1093,3280,9841 + the 2188,6562 F1-listed ones) with
#     the tally-assembly method + exhibit the carry cascade;
# (b) re-verify a 25% random sample of law-holding census members with method B;
# (c) confirm the repunit law T(R_k) = k and 1-family structure;
# (d) factorization check of the falsifier 871070230939 = 254731*3419569;
# (e) verify 562*(3^20+1) == 1959572833924 (independent re-derivation).

def tdigs(X):
    if X == 0:
        return [0]
    ds = []
    while X:
        ds.append(X % 3)
        X //= 3
    return ds

def quiet(X):
    return all(d <= 1 for d in tdigs(X))

def block_assembly_quiet(B, s, j):
    """method B: place 4 shifted copies of B's digits, carry-normalize, return
    (quiet, digits)."""
    bB = tdigs(B)
    offs = (0, j+1, 2*j+1, 3*j)
    L = 3*j + s + 2
    tall = [0]*(L+2)
    for o in offs:
        for p in range(s):
            tall[o+p] += bB[p]
    dig, carry = [], 0
    for t in tall:
        t += carry
        dig.append(t % 3)
        carry = t // 3
    assert carry == 0
    return all(d <= 1 for d in dig), dig

def T_two_methods(B, jmax):
    s = len(tdigs(B))
    res = None
    for j in range(1, jmax+1):
        qA = quiet(B * (3**j+1)**3)
        qB, _ = block_assembly_quiet(B, s, j)
        assert qA == qB, ("method disagreement", j)
        if qA and res is None:
            res = j
    return res

print("=== (a) census exceptions, second method + masking exhibit ===")
F0_exc = [28, 244, 730, 2188, 6562]      # = 3^j+1, j=3,5,6,7,8 (1's family)
F1_exc = [1, 4, 13, 40, 121, 364, 1093, 3280, 9841]  # repunits R_k, k=1..9
for c in F0_exc:
    B = c**3; s = len(tdigs(B))
    T = T_two_methods(B, s+1)
    print("F0 exc n=%5d (=3^%d+1? %s): s=%2d T=%2d  (s+1=%d)" %
          (c, 3, False, s, T, s+1), end="")
    # which j is it? n = 3^j+1:
    j0 = 1
    while 3**j0 + 1 != c:
        j0 += 1
    print("   n = 3^%d+1 ; block support = {0, %d, %d, %d}" % (j0, j0+1, 2*j0+1, 3*j0))
for c in F1_exc:
    B = 4*c**3; s = len(tdigs(B))
    T = T_two_methods(B, s+1)
    k = 1
    while (3**k - 1)//2 != c:
        k += 1
    print("F1 exc n=%5d (=R_%d): s=%2d T=%2d  (s+1=%d)  -> T(R_k)=k: %s" % (c, k, s, T, s+1, T == k))

print()
print("=== (b) 25% sample of law-holding census members, second method ===")
import random
rng = random.Random(77)
# regenerate census members (F0 n<=19682, F1 n<=12393)
law_F0, law_F1 = [], []
exc = set(F0_exc) | set(F1_exc)
for n in range(1, 19683):
    if n % 3 and quiet(n**3) and n not in exc:
        law_F0.append(n)
for n in range(1, 12394):
    if n % 3 and quiet(4*n**3) and n not in exc:
        law_F1.append(n)
checked = 0
for n in rng.sample(law_F0, max(1, len(law_F0)//4)):
    B = n**3; s = len(tdigs(B))
    T = T_two_methods(B, s+1)
    assert T == s+1, ("F0 sample law fail", n)
    checked += 1
for n in rng.sample(law_F1, max(1, len(law_F1)//4)):
    B = 4*n**3; s = len(tdigs(B))
    T = T_two_methods(B, s+1)
    assert T == s+1, ("F1 sample law fail", n)
    checked += 1
print("law-holding 3-free census members: F0 %d, F1 %d; second-method sample verified: %d (all T=s+1)"
      % (len(law_F0), len(law_F1), checked))

print()
print("=== (c) masking exhibit: B = 4*13^3 = 8788 (F1 core 13 = R_3), j = 3 ===")
B = 8788
bB = tdigs(B)
print("B digits (low->high):", bB, " support:", [p for p,d in enumerate(bB) if d])
q, dig = block_assembly_quiet(B, len(bB), 3)
print("j=3: assembled digits (low->high):", dig[:20])
print("quiet:", q, " direct:", quiet(B*(3**3+1)**3))
print("mechanism: support {0,1,2,3,7,8} + offsets {0,4,7,9}:")
print("  col 7 hit by THREE copies (1+1+1): 3*3^7 -> 3^8 ; col 8: 2+carry -> 3 -> 3^9 ;")
print("  cascade continues cols 9..12 (2+carry=3), lands 1 at col 13: fully absorbed -> QUIET")
print()
print("=== (d) falsifier factorization ===")
n = 871070230939
print("871070230939 == 254731*3419569 :", 254731*3419569 == n)
print("both factors prime? (trial division):", all(p % i for p in (254731, 3419569)
      for i in range(2, int(p**0.5)+1) if p % i == 0) or "see below")
def isprime(p):
    if p < 2: return False
    i = 2
    while i*i <= p:
        if p % i == 0: return False
        i += 1
    return True
print("254731 prime:", isprime(254731), " 3419569 prime:", isprime(3419569))
print()
print("=== (e) 562-family cross-identities ===")
print("562*(3^19+1) =", 562*(3**19+1), "== 653190945016:", 562*(3**19+1) == 653190945016)
print("562*(3^20+1) =", 562*(3**20+1), "== 1959572833924:", 562*(3**20+1) == 1959572833924)
print("=> brief's F0 'cores' 4,5 are 562's first two clean descendants (j=19,20=T,T+1)")

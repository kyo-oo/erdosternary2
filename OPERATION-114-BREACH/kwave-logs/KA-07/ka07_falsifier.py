#!/usr/bin/env python3
# KA-07 TASK 1: F1 falsifier core n = 871070230939.
# Verify quietness of 4*(n*(3^j+1))^3 for EVERY j = 1..80 (exact big-int),
# with a SECOND independent method (block-identity + tally assembly) for all j
# (superset of required 76..80), plus a THIRD method (support-translate
# disjointness) for j = 76..80, plus exact digit-2 maps for j = 75,76,77.

def tdigs(X):
    """little-endian ternary digit list of X >= 0"""
    if X == 0:
        return [0]
    ds = []
    while X:
        ds.append(X % 3)
        X //= 3
    return ds

def quiet(X):
    return all(d <= 1 for d in tdigs(X))

def first2(X):
    for p, d in enumerate(tdigs(X)):
        if d == 2:
            return p
    return -1

def twos(X):
    return [p for p, d in enumerate(tdigs(X)) if d == 2]

n = 871070230939
B = 4 * n**3
bB = tdigs(B)
s = len(bB)                      # digit-span of B
A = [p for p, d in enumerate(bB) if d == 1]

print("=== KA-07 TASK 1: falsifier core n = %d ===" % n)
print("n mod 3 = %d (3-free: %s), n mod 9 = %d" % (n % 3, n % 3 != 0, n % 9))
print("first2(n) = %d  (n itself %s)" % (first2(n), "NOT quiet" if not quiet(n) else "quiet"))
print("B = 4*n^3: quiet = %s" % quiet(B))
print("span s = |digits(4n^3)| = %d  (top digit position s-1 = %d)" % (s, s - 1))
print("3^(s-1) <= B < 3^s :", 3**(s-1) <= B < 3**s)
print("B mod 9 = %d  (=> b_0 = b_1 = 1 forced for 3-free core blocks)" % (B % 9))
print("b_0 = %d, b_1 = %d, b_2 = %d, b_3 = %d" % tuple(bB[:4]))
print("b_{s-1} = %d, b_{s-2} = %d, b_{s-3} = %d, b_{s-4} = %d" % (bB[s-1], bB[s-2], bB[s-3], bB[s-4]))
print("|A| = support size = %d of %d positions" % (len(A), s))
print()

# ---------------- full scan j = 1..80, methods A and B on ALL ----------------
rows = []
n_ident = n_AB = 0
for j in range(1, 81):
    # METHOD A: direct big-int cube
    S_A = 4 * (n * (3**j + 1))**3
    dA = tdigs(S_A)
    qA = all(d <= 1 for d in dA)
    # METHOD B: four-copy identity, then tally assembly from B's digits
    S_B = B * (3**(3*j) + 3**(2*j + 1) + 3**(j + 1) + 1)
    assert S_A == S_B, ("identity FAIL", j)          # (3^j+1)^3 = 3^3j+3^(2j+1)+3^(j+1)+1
    n_ident += 1
    offs = (0, j + 1, 2*j + 1, 3*j)
    L = 3*j + s + 2
    tall = [0] * (L + 2)
    for o in offs:
        for p in range(s):
            tall[o + p] += bB[p]
    dig, carry = [], 0
    for t in tall:
        t += carry
        dig.append(t % 3)
        carry = t // 3
    assert carry == 0
    assert dig[:len(dA)] == dA and all(x == 0 for x in dig[len(dA):]), ("assembly mismatch", j)
    n_AB += 1
    qB = all(d <= 1 for d in dig)
    assert qA == qB, ("method disagreement", j)
    rows.append((j, qA, first2(S_A), len(twos(S_A))))

dirty = [j for (j, q, f, c) in rows if not q]
clean = [j for (j, q, f, c) in rows if q]
print("=== FULL SCAN j = 1..80 (method A direct; method B tally-assembly; identity asserted) ===")
print("identity checks passed: %d/80;  method-A/B digit-array equalities: %d/80" % (n_ident, n_AB))
print("DIRTY j (4(n(3^j+1))^3 has a 2): %s" % dirty)
print("CLEAN j: %s" % clean)
print("counts: dirty = %d, clean = %d  (claim: dirty j<=77, clean j>=78)" % (len(dirty), len(clean)))
print("boundary: j=77 quiet? %s ; j=78 quiet? %s" % (rows[76][1], rows[77][1]))
print()

# ---------------- METHOD C (j = 76..80): support-translate disjointness ------
print("=== METHOD C for j = 76..80: are the four translates of A pairwise disjoint? ===")
for j in range(76, 81):
    offs = (0, j + 1, 2*j + 1, 3*j)
    sets_ = [set(p + o for p in A) for o in offs]
    total = sum(len(x) for x in sets_)
    un = set().union(*sets_)
    disj = (total == len(un))
    # expected: j=76: overlap at 3j=228? 2j+1=153, block3=[153,229], block4=[228,304]: cols 228,229
    # j=77: overlap exactly {231}; j>=78: disjoint
    print("j=%d: offsets=%s gaps=%s pairwise-disjoint=%s (union size %d vs sum %d)"
          % (j, offs, [offs[i+1]-offs[i] for i in range(3)], disj, len(un), total))
print()

# ---------------- exact 2-column maps for j = 75, 76, 77 ---------------------
print("=== EXACT 2-COLUMN MAPS j = 75, 76, 77 (block attribution) ===")
for j in (75, 76, 77):
    S = 4 * (n * (3**j + 1))**3
    dS = tdigs(S)
    offs = (0, j + 1, 2*j + 1, 3*j)
    print("--- j = %d: offsets %s, consecutive gaps %s (min gap j-1 = %d vs s = %d) ---"
          % (j, offs, [offs[i+1]-offs[i] for i in range(3)], j - 1, s))
    for p in twos(S):
        contrib = [("blk%d" % (k+1), "pos%d" % (p - o), "b=%d" % bB[p - o])
                   for k, o in enumerate(offs) if 0 <= p - o < s]
        print("   digit 2 at column %3d : %s" % (p, contrib))
    print("   first2 = %d, #twos = %d" % (first2(S), len(twos(S))))
print()
print("PREDICTIONS from theory: j=77: exactly one 2 at column 3*77=231 (top of copy3 b_76 + units of copy4 b_0);")
print("  j=76: 2s at 153 (=2s-1: b_76+b_0) and 229 (=3s-2: b_76+b_1), plus 228 iff b_75=1;")
print("  j=75: 2s at 76 (=s-1: b_76+b_0) and 152 (=2s-2: b_76+b_1), plus extras per b_74,b_75,b_2,b_3.")

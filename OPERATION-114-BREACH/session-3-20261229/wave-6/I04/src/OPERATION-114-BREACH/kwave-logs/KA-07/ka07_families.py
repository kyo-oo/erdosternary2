#!/usr/bin/env python3
# KA-07 TASK 3 (v2): six falsifier-family roots.
# F0 roots: 562, 7489, 61933, 1959572833924, 653190945016  (block B = c^3)
# F1 root:  871070230939                                   (block B = 4c^3)
# NOTE (mod-9 structure, proved): 3-free c with quiet block forces
#   F0: c^3  = 1 (mod 9)  -> b_0 = 1, b_1 = 0
#   F1: 4c^3 = 4 (mod 9)  -> b_0 = 1, b_1 = 1
# For each root: block s = span(B); exhaustive j-scan proves:
#   ALL j <= s dirty, j = s+1 clean  => first clean member EXACTLY at j = s+1.
# Second method (4-term identity + tally assembly) asserted at every step.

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

def twos(X):
    return [p for p, d in enumerate(tdigs(X)) if d == 2]

def scan_family(c, kind, jhi=None):
    B = c**3 if kind == 'F0' else 4 * c**3
    bB = tdigs(B)
    s = len(bB)
    assert quiet(B) and c % 3 != 0
    assert B % 9 == (1 if kind == 'F0' else 4), ("mod 9", c)
    assert bB[0] == 1, ("b_0", c)
    assert bB[1] == (0 if kind == 'F0' else 1), ("b_1", c, kind, bB[:3])
    if jhi is None:
        jhi = s + 1
    dirty, clean = [], []
    n_id = 0
    for j in range(1, jhi + 1):
        m = c * (3**j + 1)
        S_A = m**3 if kind == 'F0' else 4 * m**3
        qA = quiet(S_A)
        S_B = B * (3**(3*j) + 3**(2*j+1) + 3**(j+1) + 1)
        assert S_A == S_B, ("identity", c, j)
        n_id += 1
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
        assert carry == 0 and dig[:len(tdigs(S_A))] == tdigs(S_A), ("assembly", c, j)
        assert qA == all(d <= 1 for d in dig)
        (dirty if not qA else clean).append(j)
    return s, bB, dirty, clean, n_id

F0 = [562, 7489, 61933, 1959572833924, 653190945016]
F1 = [871070230939]

print("=== TASK 3: six family roots, exhaustive threshold verification ===")
tot = tot_id = 0
for c in F0 + F1:
    kind = 'F0' if c in F0 else 'F1'
    hi = 80 if kind == 'F1' else None
    s, bB, dirty, clean, nid = scan_family(c, kind, jhi=hi)
    T = clean[0]
    law_ok = (dirty == list(range(1, s+1))) and (clean == [s+1] if kind == 'F0' else clean == list(range(s+1, 81)))
    tot += len(dirty) + len(clean); tot_id += nid
    print("%s root c=%14d: s(span %s)=%3d | dirty j=1..%d | first clean j=%3d | T=s+1: %s"
          % (kind, c, 'c^3' if kind == 'F0' else '4c^3', s, s, T, "OK" if law_ok else "FAIL"))
    # receipts: proved forced columns
    Sj = (lambda j: (c*(3**j+1))**3 if kind == 'F0' else 4*(c*(3**j+1))**3)
    assert twos(Sj(s)) == [3*s], ("part ii", c)
    assert 2*s - 1 in twos(Sj(s-1)), ("part iii j=s-1", c)
    assert s - 1 in twos(Sj(s-2)), ("part iii j=s-2", c)
    if kind == 'F1':
        assert s - 1 in twos(Sj(s-3)), ("part iii j=s-3 (b_1=1)", c)
    else:
        cols = twos(Sj(s-3))
        print("      j=s-3 2-columns: %s (F0: b_1=0, so col s-1 not forced; structural)"
              % (cols[:6],))
    print("      block digits: low b_0..b_5 = %s ; high b_{s-6}..b_{s-1} = %s ; |A| = %d"
          % (bB[:6], bB[s-6:], sum(bB)))
print()
print("identity (binomial 4-term) checks passed: %d ; total scan steps: %d" % (tot_id, tot))
print()
print("=== cross-relations among the six roots ===")
print("562*(3^19+1) == 653190945016 :", 562 * (3**19 + 1) == 653190945016)
print("  => 653190945016 is the FIRST clean member of 562's family (j=19 = s(562^3)+1, s=18);")
print("     the brief's 5th 'core' is 562's first descendant (its own family then starts at")
print("     j = s(653190945016^3)+1).")
found = False
roots = F0 + F1
for a in roots:
    for b in roots:
        if a != b and b % a == 0:
            q = b // a
            j = 1
            while 3**j + 1 < q:
                j += 1
            if 3**j + 1 == q:
                print("relation: %d = %d*(3^%d+1)" % (b, a, j)); found = True
if not found:
    print("no other (3^j+1)-relations among the six roots")

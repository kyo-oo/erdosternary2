#!/usr/bin/env python3
# KA-02 receipts: (a) ternary digit vectors of the five cores' cubes; (b) primitivity
# classification: is each listed "core" itself c'*(3^j+1) with c' in F0 (cube quiet)?
def tern(X):
    d = []
    while X:
        d.append(X % 3); X //= 3
    return d
def quiet(X): return all(t <= 1 for t in tern(X))
def tostr(X):  # MSB-first ternary string
    return "".join(map(str, reversed(tern(X)))) if X else "0"

def first2(X):
    for p, t in enumerate(tern(X)):
        if t == 2: return p
    return -1

CORES = [562, 7489, 61933, 1959572833924, 653190945016]
print("=== (a) core cubes: ternary digits (MSB first), span M, |P| ===")
for c in CORES:
    c3 = c ** 3
    d = tern(c3)
    print(f"c = {c}:  c^3 ternary = {tostr(c3)}")
    print(f"   span M = {len(d)}  |P| = {sum(1 for t in d if t == 1)}  quiet = {quiet(c3)}"
          f"  c ternary = {tostr(c)}  first2(c) = {first2(c)}")

print()
print("=== (b) primitivity: c = c'*(3^j+1) with c'^3 quiet? (j = 1..40) ===")
for c in CORES:
    hits = []
    for j in range(1, 41):
        f = 3 ** j + 1
        if c % f == 0:
            q = c // f
            hits.append((j, q, quiet(q ** 3), quiet(q)))
    print(f"c = {c}: factorisations c = c'*(3^j+1): "
          f"{[(j,q,qk) for j,q,qk,_ in hits] if hits else 'NONE in j<=40'}")
    for j, q, qk, qq in hits:
        print(f"    j={j}: c'={q}, c'^3 quiet={qk}, c' quiet={qq}"
              f"  ==> {'DEPTH-1 FOREST MEMBER (not primitive)' if qk else 'c\' not in F0, not a forest factorisation'}")

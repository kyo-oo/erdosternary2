#!/usr/bin/env python3
# KA-07: dissect the 3 core-like exceptions from the sweep (M=6 seed1 T=2;
# M=32 seed4 T=28; M=34 seed2 T=28): masked (triple-tally + carry) or
# genuine difference-set miss?  Also verify the D-intersection criterion
# against direct quietness for a large random batch.

import random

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

def from_digits(digs):
    return sum(d * 3**p for p, d in enumerate(digs))

def D_of(A):
    return {a - b for a in A for b in A if a > b}

def analyze(M, seed, Tobs):
    rng = random.Random(1000 * M + seed)
    digs = [1, 1] + [rng.randint(0, 1) for _ in range(M - 3)] + [1]
    X = from_digits(digs)
    s = M
    A = [p for p, d in enumerate(digs) if d == 1]
    D = D_of(A)
    print("exception X: M=%d seed=%d T=%d, |A|=%d, density=%.2f" % (M, seed, Tobs, len(A), len(A)/M))
    # for every j <= s: forbidden set vs D, direct quietness, tally profile
    for j in range(1, min(Tobs + 2, s + 2)):
        forb = {j-1, j, j+1, 2*j-1, 2*j+1, 3*j}
        hit = forb & D
        S = X * (3**j + 1)**3
        q = quiet(S)
        # tally profile
        offs = (0, j+1, 2*j+1, 3*j)
        L = 3*j + s + 2
        tall = [0]*(L+2)
        for o in offs:
            for p in A:
                tall[o+p] += 1
        mx = max(tall)
        print("   j=%2d quiet=%s  forbidden& D = %s  max column tally = %d %s"
              % (j, q, sorted(hit) if hit else "EMPTY", mx,
                 "(masked: tally>=3 + carry)" if (q and hit) else ""))
    print()

print("=== dissection of the 3 core-like exceptions ===")
analyze(6, 1, 2)
analyze(32, 4, 28)
analyze(34, 2, 28)

# criterion cross-check on a fresh random batch: for j >= ceil((s+1)/2):
# quiet(X(3^j+1)^3)  <=>  D(A) cap {j-1,j,j+1,2j-1,2j+1,3j} = empty
print("=== criterion cross-check (200 random core-like X, all j in [ceil((s+1)/2), s+1]) ===")
agree = disagree = 0
for trial in range(200):
    rng = random.Random(555000 + trial)
    M = rng.randint(7, 34)
    digs = [1, 1] + [rng.randint(0, 1) for _ in range(M - 3)] + [1]
    X = from_digits(digs)
    s = M
    A = [p for p, d in enumerate(digs) if d == 1]
    D = D_of(A)
    jlo = -(-(s + 1) // 2)  # ceil
    for j in range(jlo, s + 2):
        pred = (D & {j-1, j, j+1, 2*j-1, 2*j+1, 3*j}) == set()
        act = quiet(X * (3**j + 1)**3)
        if pred == act:
            agree += 1
        else:
            disagree += 1
            print("DISAGREE trial=%d M=%d j=%d pred=%s act=%s" % (trial, M, j, pred, act))
print("criterion agreement: %d agree, %d disagree (expect 0)" % (agree, disagree))

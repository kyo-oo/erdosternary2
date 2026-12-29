#!/usr/bin/env python3 -I
"""Task 3c/4a: (i) structural classification of n by min_j [ minSum(j-1) + ((j-1)+s3(n+j)-s3(n+1))/2 ]
   where minSum(L) = min over x of sum_{t<L} v3(x+t) (min # of 3-factors in L consecutive ints).
   sign<0: later term can enter earlier; sign=0: tie possible; >0: leading term law W_n=n+1+v3(C(K,n+1)) holds for all K>n.
   (ii) Compare with observed cancellation / earlier counts for n=1..40, K<=K2.
   (iii) Task 4: count (K,p) with p > log_3(K)+1 and C(K,p) % 3 != 0 (counterexamples to 'pure carry digit')."""
import sys
from math import comb, log

def v3(x):
    v = 0
    while x and x % 3 == 0:
        x //= 3; v += 1
    return v

def s3(x):
    s = 0
    while x:
        s += x % 3; x //= 3
    return s

_MS = {}
def minSum(L):
    # min over x of sum_{t<L} v3(x+t), cached; brute force over x mod 3^5
    if L not in _MS:
        _MS[L] = min(sum(v3(x + t) for t in range(L)) for x in range(1, 3 ** 5 + 1))
    return _MS[L]

def T(K, n):
    return sum(comb(K, i) * 3 ** i for i in range(n + 1))

if __name__ == "__main__":
    K2, NMAX = (int(x) for x in sys.argv[1:3])
    cls = {}
    for n in range(1, NMAX + 1):
        worst = None
        for j in range(2, 40):
            val = minSum(j - 1) + ((j - 1) + s3(n + j) - s3(n + 1)) / 2
            if worst is None or val < worst: worst = val
        cls[n] = "early" if worst < 0 else ("tie" if worst == 0 else "clean")
    from collections import Counter
    print("classification counts n=1..%d:" % NMAX, Counter(cls.values()))
    print("tie   n:", [n for n in cls if cls[n] == "tie"])
    print("early n:", [n for n in cls if cls[n] == "early"])
    mism = []
    for n in range(1, NMAX + 1):
        c = Counter()
        for K in range(n + 1, K2 + 1):
            R = (4 ** K - T(K, n)) // 3 ** (n + 1)
            w = n + 1 + v3(R); lead = n + 1 + v3(comb(K, n + 1))
            c["gt" if w > lead else ("lt" if w < lead else "eq")] += 1
        pred = cls[n]
        obs = "early" if c["lt"] else ("tie" if c["gt"] else "clean")
        if pred != obs: mism.append((n, pred, obs, dict(c)))
    print("classification mismatches (n=1..%d, K<=%d):" % (NMAX, K2), mism[:8], "total", len(mism))
    # (iii) pure-carry-digit counterexamples
    cnt = 0; ex = []; Ks = set()
    for K in range(5, K2 + 1):
        L = int(log(K, 3))
        for p in range(L + 2, 61):
            if p <= K and comb(K, p) % 3 != 0:
                cnt += 1; Ks.add(K)
                if len(ex) < 5: ex.append((K, p))
    print(f"pure-carry claim: (K,p) with p>log_3(K)+1, p<=60, C(K,p)%3!=0: {cnt} pairs over {len(Ks)} K values; ex={ex}")

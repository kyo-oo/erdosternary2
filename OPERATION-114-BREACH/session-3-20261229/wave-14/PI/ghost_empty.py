#!/usr/bin/env python3
"""GhostRay emptiness test (exact integers).
GhostRay u := forall k >= 3, 3^(k-1) <= (c(k-1)*u) % 3^k < 2*3^(k-1),  c n = (4^(3^n)-1)/3^(n+1).
Condition at level k depends only on u mod 3^k.  Count residues u mod 3^K satisfying all levels k=3..K.
If the count is 0 for some K, GhostRay u is false for every natural u (every u agrees with some residue mod 3^K).
"""
import sys
K = int(sys.argv[1]) if len(sys.argv) > 1 else 14

def c(n):
    return (4 ** (3 ** n) - 1) // 3 ** (n + 1)

# survivors as residues mod 3^k, built level by level
surv = [1, 2]          # level 2: u mod 3 with 3 !| u (necessary: head unit) -- start from all u mod 9 with u%3!=0
surv = [u for u in range(9) if u % 3 != 0]
print("level 2: survivors mod 9 with 3 !| u:", len(surv))
for k in range(3, K + 1):
    ck = c(k - 1)
    lo, hi = 3 ** (k - 1), 2 * 3 ** (k - 1)
    new = []
    for u in surv:                      # u is a residue mod 3^(k-1); lifts are u + t*3^(k-1)
        for t in range(3):
            v = u + t * 3 ** (k - 1)
            r = (ck * v) % 3 ** k
            if lo <= r < hi:
                new.append(v)
    surv = new
    print(f"level {k}: survivors mod 3^{k} = {len(surv)}")
    if not surv:
        print(f"GhostRay is EMPTY: every u fails level k={k} (checked all residues mod 3^{k-1} that passed lower levels).")
        break
else:
    print(f"GhostRay not refuted up to level {K}; surviving residues mod 3^{K}: {surv[:10]}")

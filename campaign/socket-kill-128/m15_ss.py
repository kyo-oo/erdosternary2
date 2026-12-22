#!/usr/bin/env python3
# M15 — receipts 3: war-tree per-class uniformity, SS joint census, twin ghost exponents
from itertools import combinations
from collections import Counter

# ---------- war m-tree: per-class children counts (uniform thirds?) ----------
print("[war m-tree] t: per-class surviving-children histogram (3 lifts each)")
E3 = {0}
prev = {0}   # classes mod 3^1: 4^m mod 3 clean -> m mod 1 = {0}
for t in range(2, 9):
    q = 3**t; parent_mod = 3**(t-1)
    E3t = {0}
    for i in range(t): E3t |= {e + 3**i for e in E3t}
    new = Counter()
    for a in prev:
        c = sum(1 for j in range(3) if pow(4, (a + j*parent_mod) % (3*parent_mod), q) in E3t)
        new[c] += 1
    prev = {m for m in range(3**t) if m % 3**(t-1) in prev and pow(4, m, q) in E3t}
    print("   t=%d hist=%s |A|=%d (2*|A_prev|=%s)" % (t, dict(new), len(prev), 2*len(prev)))

# ---------- twin m-tree: per-class children (uniform halves receipt) ----------
print("[twin m-tree] per-class surviving-children histogram (2 lifts each)")
E4 = {0}
prev = {0}   # classes mod 2^1 (m even)
for t in range(2, 12):
    if t % 2 == 0:
        kk = t//2 + 1; q = 4**kk; mod = 2**t
        E4t = {0}
        for i in range(kk): E4t |= {e + 4**i for e in E4t}
        new = Counter(); nxt = set()
        for a in prev:
            c = 0
            for b in (0, 1):
                if pow(3, (a + b*2**(t-1)) % mod, q) in E4t:
                    nxt.add(a + b*2**(t-1)); c += 1
            new[c] += 1
        prev = nxt
        print("   t=%2d hist=%s |A|=%d" % (t, dict(new), len(prev)))
    else:
        prev = {a + b*2**(t-1) for a in prev for b in (0, 1)}
print("   (law: exactly 1 of 2 always — proof: 3^(2^(t-1)) = 1 + 2^(t+1) mod 2^(t+2) flips")
print("    the high bit of the new top base-4 digit; {d, d+/-2} meets {0,1} exactly once)")

# ---------- twin ghost exponents: the 8 smallest admissible classes at t=30 ----------
Esets = {0: {0}}
for kk in range(1, 18):
    Esets[kk] = Esets[kk-1] | {e + 4**(kk-1) for e in Esets[kk-1]}
A = {0}
for t in range(2, 31):
    if t % 2 == 0:
        kk = t//2 + 1; mod = 2**t; q = 4**kk; Ek = Esets[kk]
        A = {a + b*2**(t-1) for a in A for b in (0, 1)
             if pow(3, (a + b*2**(t-1)) % mod, q) in Ek}
    else:
        A = {a + b*2**(t-1) for a in A for b in (0, 1)}
As = sorted(A)
print("[twin ghosts] |A_30| = %d; smallest 10 classes: %s" % (len(A), As[:10]))
print("[twin ghosts] classes < 512:", [x for x in As if x < 512])
# branch through 16 mod 32: the 2-adic ghost exponents over the 16-mod-32 spine
br = [x for x in As if x % 32 == 16]
print("[twin ghosts] classes = 16 mod 32 at t=30:", br[:6], "... count", len(br))

# ---------- digit receipts ----------
print("[receipts] 2^8 = 256 = 100111_3 clean (last war-clean power);",
      "3^4 = 81 = 1101_4 clean (last twin-clean power, census m<=250)")
def based(n, b):
    ds = []
    while n: ds.append(n % b); n //= b
    return ds[::-1]
print("[receipts] 256 base3:", based(256, 3), " 81 base4:", based(81, 4))
print("[receipts] 3^16 = 43046721 base4 first 12 (dirty, yet class 16 mod 2^t admissible forever):",
      based(3**16, 4)[:12])

# ---------- Senge-Straus joint census ----------
def s3(n):
    c = 0
    while n:
        if n % 3: c += 1
        n //= 3
    return c
def s2(n): return bin(n).count('1')
print("[SS] joint census: numbers with <=K nonzero digits in BOTH base 2 and base 3")
for K in (1, 2, 3):
    for B in (10**5, 10**6, 10**7):
        pws = [1 << i for i in range(24) if (1 << i) <= B]
        cands = {0}
        for r in range(1, K+1):
            for c in combinations(pws, r):
                v = sum(c)
                if v <= B: cands.add(v)
        good = sorted(c for c in cands if c > 0 and s3(c) <= K)
        print("   K=%d B=10^%d: count=%d  %s" % (K, len(str(B))-1, len(good),
              good if len(good) <= 20 else str(good[:20]) + "..."))
# the war face: 2^n has s2=1; SS(k) bounds those with s3(2^n)<=k
print("[SS] war face: s3(2^n) for n=9..20:", [s3(2**n) for n in range(9, 21)])
print("[SS] SS(k=4) would kill clean 2^n with <=4 ternary ones; 256 has 4; the war needs")
print("     digits-VALUE<=1 with UNBOUNDED count — beyond SS: hypothetical clean 2^n, n=30,")
print("     would carry ~%d ternary ones" % round(30*0.6309*2/3))

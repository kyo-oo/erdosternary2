# V03 RETREAT LAW: first2(4^(4+3^t*k)) >= t+1. GLM personal execution.
def d(p, K): return pow(4, K, 3**(p+1)) // 3**p % 3
def first2(K, maxp=64):
    for p in range(0, maxp+1):
        if d(p, K) == 2: return p
    return -1

# THE ANCHOR-BLOCK PROOF (t >= 5): master split, a=4 (4^4=256=100111_3 quiet), s=t:
# d_p(X) = d_p(256) in {0,1} for all p <= t  =>  first2 >= t+1. Machine confirm:
import random
okA = True; checksA = 0
for t in range(5, 13):
    for k in range(1, 40):
        if k % 3 == 0: continue
        K = 4 + 3**t * k
        if K > 600000: break
        p2 = first2(K, maxp=90)
        checksA += 1
        if p2 < t + 1: print("RETREAT VIOLATION t=%d k=%d K=%d first2=%d" % (t, k, K, p2)); okA = False
print("ANCHOR CASE t in [5,12], 3-free k<=39: %d checks, first2 >= t+1: %s" % (checksA, "ALL PASS" if okA else "FAIL"))

# SMALL t (1..4): exhaustive residue-class check. first2 >= t+1 means d_p in {0,1} for p <= t,
# which depends only on K mod 3^(t+1). Check every residue class of the form 4+3^t*r mod 3^(t+1):
okB = True; checksB = 0
for t in range(1, 5):
    M = 3**(t+1)
    for r in range(0, 3):  # K = 4+3^t*(3q+r) covers all K = 4 mod 3^t
        K = (4 + 3**t * r) % M   # representative; d_p(4^K) for p <= t depends on K mod 3^(t+1)
        if K < 5: K += M
        for p in range(0, t+1):
            checksB += 1
            if d(p, K) == 2: print("SMALL-t VIOLATION t=%d r=%d p=%d" % (t, r, p)); okB = False
print("SMALL t (1..4) residue-class sweep: %d digit checks: %s" % (checksB, "ALL PASS" if okB else "FAIL"))

# Also confirm the general anchor-block lemma for a in {0,1}: first2(4^(a+3^s*j)) >= s+1 (s >= 1)
okC = True; checksC = 0
for a in (0, 1):
    for s in range(1, 10):
        for j in range(1, 30):
            if j % 3 == 0: continue
            K = a + 3**s * j
            if K < 5 or K > 400000: continue
            p2 = first2(K, maxp=90); checksC += 1
            if p2 < s + 1: print("ANCHOR a=%d s=%d j=%d first2=%d" % (a, s, j, p2)); okC = False
print("ANCHORS a=0,1: s in [1,9], 3-free j<=29: %d checks: %s" % (checksC, "ALL PASS" if okC else "FAIL"))

# Sharpness of retreat (records): deepest first2 for K = 4+3^t*k, k 3-free, K <= 3*10^5
rec = {}
for t in range(5, 11):
    best = (-1, None)
    k = 1
    while 4 + 3**t * k <= 300000:
        K = 4 + 3**t * k
        if k % 3 != 0:
            p2 = first2(K, maxp=100)
            if p2 > best[0]: best = (p2, K)
        k += 1
    rec[t] = best
    print("t=%d: deepest first2 = %d (K=%d) [t+1=%d]" % (t, best[0], best[1], t+1))

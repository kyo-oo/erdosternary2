#!/usr/bin/env python3 -I
"""F02 Part 3b/4: (A) the no-pure-window construction on QUIET input for every h>=2 (period-2 tail),
   and the h=1 unrestricted example, checked over long ranges; (B) counts N_h(20) = #{w in {0,1}^20 :
   4^h*N(w) quiet} for h=1..6 by direct computation and by carry-DP; (C) 'Y,4Y,16Y all quiet => Y=0'
   brute force (integers < 3^20 quiet) + DP to length 60 + 3-adic check mod 3^n; (D) the window
   description re-derives the digits of 4^K from those of 4^(K-h) for K=5..60, h=1..6."""
import sys, random
from math import comb
from itertools import product

def digits(x, n): return [(x // 3**p) % 3 for p in range(n)]
def quiet(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True
def rect_digits(d, h, n):
    """digits of 4^h*Y from the LSB-first digit list d (zeros beyond), n columns"""
    C = 0; out = []
    for p in range(n):
        S = sum(comb(h, i) * (d[p-i] if p-i >= 0 else 0) for i in range(h+1))
        T = C + S; out.append(T % 3); C = T // 3
    return out
out = []
# (A) quiet-input construction: prefix all-ones (len q) vs all-zeros (len q), common tail 1010.. ; q even
n = 60
for h in range(2, 7):
    res = []
    for q in (4, 6, 10, 20):
        tail = [1 if (p - q) % 2 == 0 else 0 for p in range(q, n)]
        da = [1]*q + tail; db = [0]*q + tail
        Ya = sum(x*3**p for p, x in enumerate(da)); Yb = sum(x*3**p for p, x in enumerate(db))
        ra, rb = rect_digits(da, h, n), rect_digits(db, h, n)
        diff = [p for p in range(n) if ra[p] != rb[p]]
        res.append((q, diff[0] if diff else None, len(diff)))
    out.append(f"[A] h={h}: (q, first differing column, #differing columns of {n}) for prefix len q: {res}")
# carry values on the tail: expect 2^(h-2)-1 vs 2^(h-2)
for h in (2, 3, 6):
    q = 6; tail = [1 if (p - q) % 2 == 0 else 0 for p in range(q, n)]
    cs = []
    for pre in ([1]*q, [0]*q):
        d = pre + tail; C = 0; car = []
        for p in range(n):
            S = sum(comb(h, i) * (d[p-i] if p-i >= 0 else 0) for i in range(h+1)); T = C + S; car.append(C); C = T // 3
        cs.append((car[q+10], car[q+20]))
    out.append(f"[A] h={h}: carries on tail at columns q+10, q+20 for all-ones / all-zeros prefix: {cs}; predicted fixed points {2**(h-2)-1, 2**(h-2)}")
# h=1 unrestricted example over columns 3..n-2
L = 40
Y = 2 + 2*3 + sum(3**p for p in range(2, L)); Yp = 1 + sum(3**p for p in range(2, L))
dY, dYp = digits(4*Y, L), digits(4*Yp, L)
out.append(f"[A] h=1 unrestricted: agree on columns 2..{L-1}: {digits(Y,L)[2:]==digits(Yp,L)[2:]}; digits of 4Y differ at every column in 3..{L-1}: {all(dY[p]!=dYp[p] for p in range(3, L))}")
# h=1 quiet: W=2 suffices (digit_p = d_p + d_{p-1}), W=1 fails
out.append(f"[A] h=1 quiet: digit_1(4*(1+3)) = {digits(12,2)[1]} (d_1=1,d_0=1) vs digit_1(4*3) = {digits(12,2)[1]} ... Y=3: {digits(4*3,2)} ; Y=1+3=4: {digits(16,2)}")

# (B) N_h(20) direct and by DP
def N_direct(h, n):
    cnt = 0
    for w in range(2**n):
        Y = 0
        for p in range(n):
            if (w >> p) & 1: Y += 3**p
        if quiet(4**h * Y): cnt += 1
    return cnt
def N_dp(h, n):
    """DP over (carry, last h digits) reading binary digits; accept if no digit 2 and the zero tail is fine."""
    # state: (C, tuple of last h digits) ; digits beyond window are 0
    from collections import Counter
    cur = Counter({(0, (0,)*h): 1})
    for _ in range(n):
        nxt = Counter()
        for (C, win), c in cur.items():
            for d in (0, 1):
                w2 = (d,) + win[:h] if h > 0 else ()
                S = sum(comb(h, i) * w2[i] for i in range(h+1))
                T = C + S
                if T % 3 == 2: continue
                nxt[(T // 3, w2)] += c
        cur = nxt
    tot = 0
    for (C, win), c in cur.items():
        # continue with zeros: need to check columns until carry dies
        Cc = C; w = list(win); ok = True
        for _ in range(200):
            w = [0] + w[:h]                      # window of the next column, whose digit is 0
            S = sum(comb(h, i) * w[i] for i in range(h+1))
            T = Cc + S
            if T % 3 == 2: ok = False; break
            Cc = T // 3
            if Cc == 0 and all(x == 0 for x in w): break
        if ok: tot += c
    return tot
for h in range(1, 7):
    nd = N_direct(h, 20); ndp = N_dp(h, 20)
    seq = [N_dp(h, n) for n in range(1, 21)]
    out.append(f"[B] h={h}: N_h(20) direct = {nd}, DP = {ndp}; N_h(n) n=1..20: {seq}")
# (C) Y,4Y,16Y all quiet
cnt = 0
for w in range(2**20):
    Y = 0
    for p in range(20):
        if (w >> p) & 1: Y += 3**p
    if quiet(4*Y) and quiet(16*Y): cnt += 1
out.append(f"[C] quiet Y<3^20 (2^20 words) with 4Y and 16Y quiet: {cnt} (expect 1, namely Y=0)")
# DP to length 60 for 'no 11, no 101, no 010' (zeros around): count words
def count_SFT(n):
    from collections import Counter
    cur = Counter({(0, 0): 1})   # (d_{p-1}, d_{p-2}) with virtual zeros
    for _ in range(n):
        nxt = Counter()
        for (a, b), c in cur.items():
            for d in (0, 1):
                if a + d == 2: continue           # 11
                if (b, a, d) in ((1, 0, 1), (0, 1, 0)): continue  # 101 / 010
                nxt[(d, a)] += c
        cur = nxt
    tot = 0
    for (a, b), c in cur.items():
        if (a, 0) != (1, 0) or True:
            # top: next digit is 0: need a+0 != 2 (ok) and (b,a,0) not 010 -> (0,1,0) forbidden
            if (b, a, 0) == (0, 1, 0): continue
            tot += c
    return tot
out.append(f"[C] DP count of quiet words w (length n=1,2,5,10,30,60) with w,4w,16w quiet: {[count_SFT(n) for n in (1,2,5,10,30,60)]}")
# 3-adic check: quiet Y mod 3^n with 4Y,16Y quiet mod 3^n
for nn in (8, 12, 14):
    c = 0
    for w in range(2**nn):
        Y = 0
        for p in range(nn):
            if (w >> p) & 1: Y += 3**p
        if quiet((4*Y) % 3**(nn+3)) and quiet((16*Y) % 3**(nn+3)): c += 1
    out.append(f"[C] 3-adic: quiet Y mod 3^{nn} with 4Y,16Y quiet mod 3^(n+3): {c}")
# (D) window description on the orbit
bad = 0; chk = 0
for K in range(5, 61):
    x = 4**(K-6); dlow = []
    for p in range(80):
        dlow.append((x // 3**p) % 3)
    for h in range(1, 7):
        xK = 4**(K-6+h)
        r = rect_digits(dlow, h, 80)
        if r != digits(xK, 80): bad += 1
        chk += 1
out.append(f"[D] digits of 4^K (K=5..60) recomputed from digits of 4^(K-6) via the width-(h+1) rectangle with carries, compared with 4^(K-6+h): checks = {chk}, mismatches = {bad}")
txt = "\n".join(out); print(txt)
open(sys.argv[1], 'w').write(txt + "\n")

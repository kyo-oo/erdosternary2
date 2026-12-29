#!/usr/bin/env python3 -I
"""F02 Part 4b: (i) N_h(n) for n<=40, h=1..8 (integers: terminating words) and the 3-adic counts
   #{w in {0,1}^n : low n output columns quiet}; (ii) the h=2 carry automaton: reachable states and
   the fact that carry 1 is absorbing; (iii) fix [D] for K>=6."""
import sys
from math import comb
from collections import Counter

def digits(x, n): return [(x // 3**p) % 3 for p in range(n)]
out = []
def dp_states(h, n):
    cur = Counter({(0, (0,)*h): 1})
    for _ in range(n):
        nxt = Counter()
        for (C, win), c in cur.items():
            for d in (0, 1):
                w2 = (d,) + win[:h]
                S = sum(comb(h, i) * w2[i] for i in range(h+1)); T = C + S
                if T % 3 == 2: continue
                nxt[(T // 3, w2)] += c
        cur = nxt
    return cur
def acceptable(h, C, win):
    Cc = C; w = list(win)
    for _ in range(400):
        w = [0] + w[:h]
        S = sum(comb(h, i) * w[i] for i in range(h+1)); T = Cc + S
        if T % 3 == 2: return False
        Cc = T // 3
        if Cc == 0 and all(x == 0 for x in w): return True
    return False
for h in range(1, 9):
    ns = []
    for n in (10, 20, 30, 40):
        cur = dp_states(h, n)
        ns.append(sum(c for (C, win), c in cur.items() if acceptable(h, C, win)))
    a3 = [sum(dp_states(h, n).values()) for n in (10, 20, 30)]
    out.append(f"[i] h={h}: integer counts N_h(10,20,30,40) = {ns}; 3-adic counts (low n columns quiet) n=10,20,30: {a3}")
# (ii) h=2 automaton: states (C, d_{p-1}, d_{p-2}); show carry-1 closed and forcing
trans = {}
for C in (0, 1):
    for a in (0, 1):
        for b in (0, 1):
            for d in (0, 1):
                T = C + d + 2*a + b
                if T % 3 != 2:
                    trans.setdefault((C, a, b), []).append((d, (T // 3, d, a)))
out.append(f"[ii] h=2 quiet-input automaton transitions (state (C,d_(p-1),d_(p-2)) -> [(digit, next state)]):")
for k in sorted(trans): out.append(f"      {k} -> {trans[k]}")
# (iii) [D] fixed
bad = 0; chk = 0
def rect_digits(d, h, n):
    C = 0; o = []
    for p in range(n):
        S = sum(comb(h, i) * (d[p-i] if p-i >= 0 else 0) for i in range(h+1)); T = C + S
        o.append(T % 3); C = T // 3
    return o
for K in range(6, 61):
    x = 4**(K-6); dlow = digits(x, 80)
    for h in range(1, 7):
        chk += 1
        if rect_digits(dlow, h, 80) != digits(4**(K-6+h), 80): bad += 1
out.append(f"[iii] digits of 4^(K-6+h) (K=6..60, h=1..6) recomputed from digits of 4^(K-6) by the width-(h+1) rectangle: checks = {chk}, mismatches = {bad}")
txt = "\n".join(out); print(txt)
open(sys.argv[1], 'w').write(txt + "\n")

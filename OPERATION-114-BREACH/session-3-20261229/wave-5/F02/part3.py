#!/usr/bin/env python3 -I
"""F02 Part 3: the rectangle formula for 4^h * Y, carry bound 2^h, and the failure of a pure
finite digit-window (quietness is finite-STATE, not finite-WINDOW) for every h >= 1 on unrestricted
input and for every h >= 2 already on quiet input."""
import sys, random
from math import comb
from itertools import product

def rect(Y, h, n):
    """digits of 4^h*Y by the rectangle recursion over n columns; returns (digits, carries)"""
    d = [(Y // 3**p) % 3 for p in range(n)]
    C = 0; out = []; car = [0]
    for p in range(n):
        S = sum(comb(h, i) * (d[p-i] if p-i >= 0 else 0) for i in range(h+1))
        T = C + S
        out.append(T % 3); C = T // 3; car.append(C)
    return out, car

def digits(x, n): return [(x // 3**p) % 3 for p in range(n)]

out = []
# (1) rectangle formula vs direct 4^h*Y: all Y < 3^8 for h=1..3; 3000 random Y < 3^30 for h=1..6
bad = 0; cnt = 0
for h in (1, 2, 3):
    for Y in range(3**8):
        n = 14
        if rect(Y, h, n)[0] != digits(4**h * Y, n): bad += 1
        cnt += 1
random.seed(114)
for h in range(1, 7):
    for _ in range(3000):
        Y = random.randrange(3**30)
        n = 32
        r, car = rect(Y, h, n)
        if r != digits(4**h * Y, n): bad += 1
        if max(car) > 2**h: bad += 1
        cnt += 1
out.append(f"[1] rectangle formula vs direct 4^h*Y and carry bound C<=2^h: checks = {cnt}, mismatches = {bad}")
# bound attained: Y = -1 in Z_3 (all digits 2)
for h in range(1, 7):
    r, car = rect(3**20 - 1, h, 20)
    out.append(f"[1] h={h}: carry on all-2 input reaches {max(car)} (2^h = {2**h}) at column {car.index(max(car))}")
# (2a) h=1, unrestricted input: agree on columns >= 2, differ below; digits differ at every p >= 2
L = 12
Y  = sum(2 * 3**p for p in (0, 1)) + sum(1 * 3**p for p in range(2, L))   # (2,2,1,1,1,...)
Yp = sum(1 * 3**p for p in (0, 2)) + sum(1 * 3**p for p in range(3, L))   # (1,0,1,1,1,...)
# fix: Yp digits: d0=1,d1=0,d2..=1
Yp = 1 + sum(1 * 3**p for p in range(2, L))
dY, dYp = digits(4*Y, L), digits(4*Yp, L)
out.append(f"[2a] h=1 general: digits(4Y)[2:6] = {dY[2:6]}, digits(4Y')[2:6] = {dYp[2:6]}, agree on cols>=2: {digits(Y,L)[2:]==digits(Yp,L)[2:]}, differ at all p in 2..{L-1}: {all(dY[p]!=dYp[p] for p in range(2,L))}")
# (2b) quiet input: for each h, search two quiet words agreeing on columns >= q (q<=4) whose 4^h-images differ at a high column
def quiet_word_digits(w, n): return [w[p] if p < len(w) else 0 for p in range(n)]
found = {}
for h in range(1, 7):
    n = 16
    tails = [[1]*(n-4), [1 if p % 2 == 0 else 0 for p in range(n-4)], [0]*(n-4), [1 if p % 3 == 0 else 0 for p in range(n-4)]]
    hit = None
    for tail in tails:
        for a in product((0, 1), repeat=4):
            for b in product((0, 1), repeat=4):
                if a == b: continue
                wa = list(a) + tail; wb = list(b) + tail
                Ya = sum(x * 3**p for p, x in enumerate(wa)); Yb = sum(x * 3**p for p, x in enumerate(wb))
                da, db = digits(4**h * Ya, n), digits(4**h * Yb, n)
                diff = [p for p in range(4, n) if da[p] != db[p]]
                if diff:
                    hit = (a, b, ''.join(map(str, tail[:6])), diff[0], diff[-1], (da[diff[0]], db[diff[0]]))
                    break
            if hit: break
        if hit: break
    found[h] = hit
    out.append(f"[2b] h={h} quiet inputs: prefixes (LSB-first) a={hit[0]} b={hit[1]} common tail {hit[2]}..: digits of 4^h*Y differ at columns {hit[3]}..{hit[4]} (values {hit[5]})" if hit else f"[2b] h={h}: no counterexample found")
# (2c) all-ones tail: which carries are reachable at entry (quiet prefix, length<=6) and which are fixed
for h in range(1, 7):
    reach = set()
    for q in range(0, 7):
        for a in product((0, 1), repeat=q):
            w = list(a) + [1]*10
            Y = sum(x * 3**p for p, x in enumerate(w))
            _, car = rect(Y, h, q + 10)
            reach.add(car[q])
    fixed = [C for C in range(2**h + 1) if (C + 2**h) // 3 == C]
    both = [C for C in fixed if C in reach]
    out.append(f"[2c] h={h}: carries reachable at entry of all-1 tail (quiet prefix<=6) = {sorted(reach)}; fixed points of C->floor((C+2^h)/3) = {fixed}; fixed points reachable = {both}" + (f"; digits on tail: {[ (C + 2**h) % 3 for C in both]}" if len(both) >= 2 else ""))
txt = "\n".join(out); print(txt)
open(sys.argv[1], 'w').write(txt + "\n")

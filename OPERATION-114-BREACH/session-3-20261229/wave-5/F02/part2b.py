#!/usr/bin/env python3 -I
"""F02 Part 2b: the languages L_c = {w in {0,1,2}* : 4*N(w) + c is quiet} (w LSB-first),
Live = union_c L_c, Dead = complement. Carry automaton, live-reachable states,
minimal killers (words u such that NO context v u x is live), counts of dead words."""
import sys, itertools
from collections import Counter

# state = (C, prev); BAD = None
def step(st, d):
    C, prev = st
    T = C + prev + d
    if T % 3 == 2:
        return None
    return (T // 3, d)

def run(w, st):
    for d in w:
        st = step(st, d)
        if st is None:
            return None
    # one extra column with the (prev, 0) pair, then zeros forever: carry<=1 so fine after that
    return step(st, 0)

INIT = {0: (0, 0), 1: (1, 0), 2: (2, 0), 3: (3, 0)}
def live(w):
    return any(run(w, INIT[c]) is not None for c in range(4))
def dead(w):
    return not live(w)

def N(w):
    return sum(d * 3**p for p, d in enumerate(w))

def quiet(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True

out = []
# (1) brute-force cross-check of the automaton against direct arithmetic, all words of length <= 7
bad = 0; cnt = 0
for L in range(0, 8):
    for w in itertools.product(range(3), repeat=L):
        cnt += 1
        if live(w) != any(quiet(4*N(w) + c) for c in range(4)):
            bad += 1
out.append(f"[1] automaton 'live' vs arithmetic, all words length<=7 ({cnt} words): mismatches = {bad}")

# (2) live-reachable states (over live prefixes, any c)
R = set()
frontier = [(INIT[c], c) for c in range(4)]
for st, c in frontier:
    if st is not None: R.add(st)
while frontier:
    st, c = frontier.pop()
    for d in range(3):
        n = step(st, d)
        if n is not None and n not in R:
            R.add(n); frontier.append((n, c))
out.append(f"[2] live-reachable states (C,prev): {sorted(R)}  (all 6 states minus (0,2)?)")
# co-reachable: from every state some digit avoids BAD?
co = set()
for C in range(4):
    for prev in range(3):
        for d in range(3):
            if step((C, prev), d) is not None or (C + prev + d) % 3 != 2:
                co.add((C, prev))
out.append(f"[2] co-reachable states: {sorted(co)}")

# (3) minimal killers: u is a killer iff for all q in R, run from q hits BAD inside u
def is_killer(u):
    for q in R:
        st = q
        ok = True
        for d in u:
            st = step(st, d)
            if st is None:
                ok = False; break
        if ok:
            return False
    return True

killers = []
for L in range(1, 9):
    for u in itertools.product(range(3), repeat=L):
        if is_killer(u):
            if not any(k is not None and tuple(k) != u and tuple(k) in [u[i:i+len(k)] for i in range(len(u)-len(k)+1)] for k in killers):
                killers.append(u)
out.append(f"[3] minimal killers (length<=8 search): {[''.join(map(str,k)) for k in killers]}")
# verify each killer by brute force in all contexts up to total length 9
badk = 0
for k in killers:
    for L in range(0, 9 - len(k) + 1):
        for v in itertools.product(range(3), repeat=L):
            for x in itertools.product(range(3), repeat=min(2, 9 - len(k) - L)):
                if live(list(v) + list(k) + list(x)):
                    badk += 1
out.append(f"[3] killer check in all contexts (|v|<=8, |x|<=2): live contexts found = {badk}")

# (4) Dead is not factorial, Live is not factorial: explicit witnesses
def factors(w):
    return [w[i:j] for i in range(len(w)) for j in range(i+1, len(w)+1)]
wit_d = [w for L in range(1, 5) for w in itertools.product(range(3), repeat=L) if dead(w) and any(live(f) for f in factors(w))]
wit_l = [w for L in range(1, 5) for w in itertools.product(range(3), repeat=L) if live(w) and any(dead(f) for f in factors(w))]
out.append(f"[4] shortest Dead word with a Live factor: {[''.join(map(str,w)) for w in wit_d[:3]]}; shortest Live word with a Dead factor: {[''.join(map(str,w)) for w in wit_l[:3]]}")

# (5) counts of dead words by length and of words containing a killer
for L in range(1, 8):
    nd = sum(1 for w in itertools.product(range(3), repeat=L) if dead(w))
    nk = sum(1 for w in itertools.product(range(3), repeat=L) if any(tuple(k) in [w[i:i+len(k)] for i in range(L-len(k)+1)] for k in killers))
    out.append(f"[5] length {L}: dead words = {nd}, words containing a killer = {nk}, dead without killer = {nd-nk}")
txt = "\n".join(out); print(txt)
open(sys.argv[1], 'w').write(txt + "\n")

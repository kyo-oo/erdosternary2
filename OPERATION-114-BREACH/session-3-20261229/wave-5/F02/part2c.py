#!/usr/bin/env python3 -I
"""F02 Part 2c: corrected minimal-killer search. u is a killer iff for every live prefix state q
(reachable via some (c, v) without BAD) every continuation of u from q is bad, where the run
always ends with the forced top-zero column. Co = states from which some suffix survives."""
import sys, itertools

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
    return step(st, 0)          # forced top-zero column

def survives_from(st, x):
    s = st
    for d in x:
        s = step(s, d)
        if s is None: return False
    return step(s, 0) is not None

INIT = {0: (0, 0), 1: (1, 0), 2: (2, 0), 3: (3, 0)}
def live(w):
    return any(run(w, INIT[c]) is not None for c in range(4))
def dead(w):
    return not live(w)
def N(w): return sum(d * 3**p for p, d in enumerate(w))
def quiet(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True

STATES = [(C, p) for C in range(4) for p in range(3)]
# R: live prefix states
R = set(s for s in INIT.values())
frontier = list(R)
while frontier:
    st = frontier.pop()
    for d in range(3):
        n = step(st, d)
        if n is not None and n not in R:
            R.add(n); frontier.append(n)
# Co: states with a surviving suffix (search suffixes up to length 6, then confirm closure)
Co = set()
for st in STATES:
    found = False
    for L in range(0, 7):
        for x in itertools.product(range(3), repeat=L):
            if survives_from(st, x):
                found = True; break
        if found: break
    if found: Co.add(st)
out = []
out.append(f"R (live prefix states) = {sorted(R)}")
out.append(f"Co (survivable states) = {sorted(Co)}")
# closure check of Co: from every state in Co a digit leads to Co or ... (consistency)
for st in sorted(Co):
    ok = any(step(st, d) is not None and (step(st, d) in Co) for d in range(3)) or step(st, 0) is not None
    out.append(f"  state {st} in Co: direct-surviving top column? {step(st,0) is not None}")

def is_killer(u):
    for q in R:
        st = q; ok = True
        for d in u:
            st = step(st, d)
            if st is None:
                ok = False; break
        if ok and st in Co:
            return False
    return True

def contains(w, k):
    return any(tuple(w[i:i+len(k)]) == tuple(k) for i in range(len(w)-len(k)+1))

killers = []
for L in range(1, 7):
    for u in itertools.product(range(3), repeat=L):
        if is_killer(u) and not any(contains(u, k) for k in killers):
            killers.append(u)
out.append(f"minimal killers (search to length 6): {[''.join(map(str,k)) for k in killers]}")
# brute-force confirmation: no live context for each killer (|v|<=6, |x|<=3), and
# every dead word of length<=7 that has no killer factor is dead only through context
badk = 0
for k in killers:
    for Lv in range(0, 7):
        for v in itertools.product(range(3), repeat=Lv):
            for Lx in range(0, 4):
                for x in itertools.product(range(3), repeat=Lx):
                    if live(list(v) + list(k) + list(x)):
                        badk += 1
out.append(f"killers: live contexts found (|v|<=6,|x|<=3) = {badk}")
# non-killers among dead words: every dead word of length<=7 without a killer factor must have a live context
missed = 0
for L in range(1, 8):
    for w in itertools.product(range(3), repeat=L):
        if dead(w) and not any(contains(w, k) for k in killers):
            if not is_killer(w):
                pass
            else:
                missed += 1   # would be a killer not containing a minimal one -> contradiction
out.append(f"dead words (len<=7) that are killers but contain no listed minimal killer = {missed}")
# the factorial core: words with no killer factor -- count by length, and check all are live? (no: context matters)
for L in range(1, 8):
    nk = sum(1 for w in itertools.product(range(3), repeat=L) if not any(contains(w, k) for k in killers))
    nkl = sum(1 for w in itertools.product(range(3), repeat=L) if not any(contains(w, k) for k in killers) and live(w))
    out.append(f"length {L}: killer-free words = {nk}; of which live = {nkl}; killer-free but dead = {nk-nkl}")
txt = "\n".join(out); print(txt)
open(sys.argv[1], 'w').write(txt + "\n")

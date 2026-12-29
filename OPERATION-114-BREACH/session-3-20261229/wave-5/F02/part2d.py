#!/usr/bin/env python3 -I
"""F02 Part 2d: (i) automaton proof that no killer-free word (avoiding the 7 minimal killers)
is a killer -- reachable (last-2-digits, surviving-set) pairs; (ii) structure of the factorial core F;
(iii) DP counts of Live/Dead words by length."""
import sys, itertools
from collections import Counter

def step(st, d):
    C, prev = st
    T = C + prev + d
    if T % 3 == 2: return None
    return (T // 3, d)

INIT = {0: (0, 0), 1: (1, 0), 2: (2, 0), 3: (3, 0)}
R = set(INIT.values()); fr = list(R)
while fr:
    st = fr.pop()
    for d in range(3):
        n = step(st, d)
        if n is not None and n not in R: R.add(n); fr.append(n)
RM = sorted(R)
KILL = ['22', '002', '011', '102', '110', '201', '210']
out = []
# (i) product automaton: sft state = last two digits (or fewer at start); S = frozenset of surviving states in R
start = ('', frozenset(RM))
seen = {start}; fr = [start]; bad = 0
while fr:
    tail, S = fr.pop()
    for d in '012':
        if any(k in tail + d for k in KILL if len(k) <= len(tail) + d.__len__()):
            continue
        nS = frozenset(q2 for q in S for q2 in [step(q, int(d))] if q2 is not None)
        ntail = (tail + d)[-2:]
        if not nS:
            bad += 1; continue
        if (ntail, nS) not in seen:
            seen.add((ntail, nS)); fr.append((ntail, nS))
out.append(f"[i] killer-free words: reachable (tail,S) pairs = {len(seen)}; killer-free words that are killers = {bad}")
out.append(f"[i] distinct surviving-sets reached: {len(set(S for _, S in seen))}; min |S| = {min(len(S) for _, S in seen)}")
out.append(f"[i] tails reached: {sorted(set(t for t, _ in seen))}")

# (ii) F words by length, via DP; check 2^n
def f_words(n):
    res = []
    for w in itertools.product('012', repeat=n):
        s = ''.join(w)
        if not any(k in s for k in KILL): res.append(s)
    return res
for n in range(1, 8):
    fw = f_words(n)
    out.append(f"[ii] |F ∩ Σ^{n}| = {len(fw)} (2^{n} = {2**n})" + (f" : {fw}" if n <= 3 else ""))
# Live/Dead counts by DP on the 4-tuple automaton
def count_live(n):
    # state: tuple of 4 automaton states or 'X'
    init = tuple(INIT[c] for c in range(4))
    cur = {init: 1}
    for _ in range(n):
        nxt = Counter()
        for st, cnt in cur.items():
            for d in range(3):
                ns = tuple('X' if (s == 'X' or step(s, d) is None) else step(s, d) for s in st)
                if all(x == 'X' for x in ns): continue
                nxt[ns] += cnt
        cur = nxt
    tot = 0
    for st, cnt in cur.items():
        if any(s != 'X' and step(s, 0) is not None for s in st):
            tot += cnt
    return tot
for n in range(1, 21):
    lv = count_live(n)
    out.append(f"[iii] n={n}: Live words = {lv}, Dead words = {3**n - lv}, Dead/3^n = {(3**n - lv)/3**n:.5f}")
txt = "\n".join(out); print(txt)
open(sys.argv[1], 'w').write(txt + "\n")

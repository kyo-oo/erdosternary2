#!/usr/bin/env python3
# KA-10 (Operation 114, K-WAVE). GENERAL 4^j-DIVISION CASCADE AUTOMATA A_j.
# X = 4^j * W, X quiet (x in {0,1}), W quiet (w in {0,1}):
#   x_p + 3 c_{p+1} = sum_i coef_i * w_{p-i} + c_p     (coef = ternary digits of 4^j, coef_0 = 1)
#   => w_p = (x_p - sum_{i>=1} coef_i w_{p-i} - c_p) mod 3 ; DEAD if 2.
# Accepted language of A_j = {X : 4^j | X and X/4^j quiet} (X read little-endian).
# Toxicity (trap-door): no live path from the state after the first 1-digit back to the zero
# state  <=>  no positive quiet X with X/4^j quiet.
import sys, time
sys.setrecursionlimit(100000)
t0 = time.time()

def tern(n):
    d = []
    while n:
        d.append(n % 3); n //= 3
    return d

def quiet(n):
    while n:
        if n % 3 == 2: return False
        n //= 3
    return True

def build(j):
    coef = tern(4**j); s = len(coef)
    assert coef[0] == 1
    rest = coef[1:]
    zero = ((0,)*(s-1), 0)
    def step(state, x):
        win, c = state
        t = x - c
        for i in range(s-1):
            if rest[i]: t -= rest[i]*win[i]
        w = t % 3
        if w == 2: return None            # DEAD: W would have a digit 2
        sv = w + c
        for i in range(s-1):
            if rest[i]: sv += rest[i]*win[i]
        c2 = (sv - x)//3
        assert sv % 3 == x and 0 <= c2 <= 64
        return ((w,) + win[:-1], c2)
    return zero, step

def forward_live(zero, step, cap=4_000_000):
    L = {zero}; frontier = [zero]
    while frontier:
        nf = []
        for st in frontier:
            for x in (0, 1):
                ns = step(st, x)
                if ns is not None and ns not in L:
                    L.add(ns); nf.append(ns)
                    if len(L) > cap: raise RuntimeError("live set too big")
        frontier = nf
    return L

def backward_reach(zero, L, step):
    # states of L from which zero is reachable via live edges
    rev = {}
    for st in L:
        for x in (0, 1):
            ns = step(st, x)
            if ns is not None and ns in L:
                rev.setdefault(ns, []).append((st, x))
    Z = {zero}; frontier = [zero]
    while frontier:
        nf = []
        for st in frontier:
            for (ps, x) in rev.get(st, ()):
                if ps not in Z:
                    Z.add(ps); nf.append(ps)
        frontier = nf
    return Z, rev

def excursions(zero, succ1, Z, step, max_nodes=2_000_000, max_words=5000):
    """All simple live paths succ1 -> zero (excursion words). Also detect cycles in Z\\{zero}
    reachable from succ1 (=> infinitely many excursion words)."""
    # cycle detection: iterative DFS colouring on Z \\ {zero}
    WHITE, GRAY, BLACK = 0, 1, 2
    color = {}
    has_cycle = False
    stack = [(succ1, iter([0, 1]))]
    color[succ1] = GRAY
    while stack:
        node, it = stack[-1]
        advanced = False
        for x in it:
            ns = step(node, x)
            if ns is None or ns not in Z or ns == zero: continue
            c = color.get(ns, WHITE)
            if c == WHITE:
                color[ns] = GRAY
                stack.append((ns, iter([0, 1])))
                advanced = True
                break
            elif c == GRAY:
                has_cycle = True
        if not advanced:
            color[node] = BLACK
            stack.pop()
    # enumerate simple paths (words)
    words = []
    nodes = [0]
    def dfs(st, word, onpath):
        nonlocal nodes
        nodes[0] += 1
        if nodes[0] > max_nodes or len(words) >= max_words: return
        if st == zero:
            words.append(tuple(word)); return
        for x in (0, 1):
            ns = step(st, x)
            if ns is None or ns not in Z or ns in onpath: continue
            word.append(x); onpath.add(ns)
            dfs(ns, word, onpath)
            onpath.discard(ns); word.pop()
    dfs(succ1, [1], {succ1})
    return words, has_cycle

def run_dfa(zero, trans, X):
    st = zero
    for x in tern(X):
        st = trans[(st, x)]
        if st is None: return False
    seen = set()
    while True:
        if st == zero: return True
        if st in seen: return False
        seen.add(st)
        st = trans[(st, 0)]
        if st is None: return False

JMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 24
results = {}
for j in range(1, JMAX + 1):
    tj = time.time()
    zero, step = build(j)
    try:
        L = forward_live(zero, step)
    except RuntimeError as e:
        print(f"j={j:2d}: live set exceeded cap ({e}) — skipped"); continue
    Z, rev = backward_reach(zero, L, step)
    succ1 = step(zero, 1)
    toxic = (succ1 is None) or (succ1 not in Z)
    info = dict(j=j, live=len(L), z=len(Z), toxic=toxic)
    if not toxic:
        words, has_cycle = excursions(zero, succ1, Z, step)
        dict_entries = []
        for wd in words:
            B = sum(x*3**i for i, x in enumerate(wd))
            # emitted W-word: replay from zero
            st = zero; ws = []
            for x in wd:
                st2 = step(st, x)
                # recompute emitted w
                win, c = st
                coef = tern(4**j); rest = coef[1:]
                t = x - c
                for i in range(len(rest)):
                    if rest[i]: t -= rest[i]*win[i]
                ws.append(t % 3)
                st = st2
            Wv = sum(w*3**i for i, w in enumerate(ws))
            ok = (B % 4**j == 0 and quiet(B) and quiet(B//4**j) and Wv == B//4**j)
            dict_entries.append((B, Wv, "".join(map(str, wd))[::-1], "".join(map(str, ws))[::-1], ok))
        info.update(words=len(words), has_cycle=has_cycle, entries=dict_entries)
    results[j] = info
    tag = "TOXIC" if toxic else "nontoxic"
    print(f"j={j:2d} [{tag}] live={len(L)} Z={len(Z)} t={time.time()-tj:.1f}s", flush=True)
    if not toxic:
        print(f"      excursions={info['words']} cycle_in_Z={info['has_cycle']}")
        for (B, Wv, xs, ws, ok) in info['entries'][:12]:
            print(f"      X-block {xs} (= {B})  W-block {ws} (= {Wv})  verified={ok}")
        assert all(e[4] for e in info['entries'])

print("\n================ SUMMARY ================")
tox = [j for j in results if results[j]['toxic']]
non = [j for j in results if not results[j]['toxic']]
print(f"TOXIC j (no positive quiet X with X/4^j quiet, GLOBAL per-j certificate): {tox}")
print(f"NON-TOXIC j: {non}")
for j in non:
    r = results[j]
    print(f"  j={j}: {r['words']} excursion words, cycle={r['has_cycle']}:")
    for (B, Wv, xs, ws, ok) in r['entries']:
        print(f"     X-block {xs} = {B} = 4^{j}*{Wv}, W-block {ws}")

# ---------------- cross-verification against big-int ground truth ----------------
print("\n================ CROSS-CHECK (automaton vs big-int) ================")
BOUND = 18
LIM = 3**BOUND
quiet_vals = []
for mask in range(1 << BOUND):
    X = 0; m = mask; i = 0
    while m:
        if m & 1: X += 3**i
        m >>= 1; i += 1
    quiet_vals.append(X)
quiet_vals.append(LIM)
import random
rng = random.Random(114)
for j in sorted(results):
    zero, step = build(j)
    trans = {}
    for st in {zero} | forward_live(zero, step):
        for x in (0, 1):
            trans[(st, x)] = step(st, x)
    bad = 0; nchk = 0
    # full comparison on all quiet X <= 3^14
    for X in quiet_vals:
        if X > 3**14: break
        r = run_dfa(zero, trans, X)
        g = (X % 4**j == 0 and quiet(X // 4**j))
        nchk += 1
        if r != g: bad += 1; print("  DFA-MISMATCH", j, X)
    # divisible subset at 3^18 + sampled non-divisible
    for X in quiet_vals:
        if X % 4**j == 0:
            r = run_dfa(zero, trans, X)
            g = quiet(X // 4**j)
            nchk += 1
            if r != g: bad += 1; print("  DFA-MISMATCH-div", j, X)
    for _ in range(3000):
        X = rng.choice(quiet_vals)
        if X % 4**j == 0: continue
        r = run_dfa(zero, trans, X)
        nchk += 1
        if r: bad += 1; print("  DFA-ACCEPTS-NONDIV", j, X)
    print(f"  j={j}: DFA == big-int on {nchk} checks, mismatches {bad}")
    assert bad == 0

print(f"\nTOTAL TIME {time.time()-t0:.1f}s")

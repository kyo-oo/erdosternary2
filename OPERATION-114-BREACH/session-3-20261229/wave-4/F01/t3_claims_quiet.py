"""Task 3 (continued): the quiet-INPUT / quiet-OUTPUT subgraph of the x(4^h) carry automaton.
Edges: C --d--> floor((C + 4^h d)/3) with d in {0,1} and output digit (C + 4^h d) mod 3 in {0,1}.
"quiet word" = input word over {0,1}; "persistent" = lies on / can reach a cycle; "rows" = steps."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f01lib import reachable_carries, tern


def analyse_quiet(n):
    allC = list(range(0, 2 * n))  # generous state universe (quiet-input carries are < n/2)
    succ = {}
    for C in allC:
        out = []
        for d in (0, 1):
            t = C + n * d
            if t % 3 != 2:
                out.append((d, t // 3))
        succ[C] = out
    # reachable from 0
    reach = {0}
    fr = [0]
    depth = {0: 0}
    while fr:
        C = fr.pop(0)
        for (d, s) in succ[C]:
            if s not in reach:
                reach.add(s)
                depth[s] = depth[C] + 1
                fr.append(s)
    nodes = sorted(reach)
    # persistent = can reach a cycle, within reachable set
    alive = set(nodes)
    while True:
        dead = {C for C in alive if not any(s in alive for (_, s) in succ[C])}
        if not dead:
            break
        alive -= dead
    persist = sorted(alive)
    adj = {C: [s for (_, s) in succ[C] if s in alive] for C in persist}
    # SCCs
    radj = {C: [] for C in persist}
    for C in persist:
        for s in adj[C]:
            radj[s].append(C)
    visited = set()
    order = []
    for s0 in persist:
        if s0 in visited:
            continue
        stack = [(s0, iter(adj[s0]))]
        visited.add(s0)
        while stack:
            v, it = stack[-1]
            adv = False
            for w in it:
                if w not in visited:
                    visited.add(w)
                    stack.append((w, iter(adj[w])))
                    adv = True
                    break
            if not adv:
                order.append(v)
                stack.pop()
    comp = {}
    cid = 0
    for s0 in reversed(order):
        if s0 in comp:
            continue
        st = [s0]
        comp[s0] = cid
        while st:
            v = st.pop()
            for w in radj[v]:
                if w not in comp:
                    comp[w] = cid
                    st.append(w)
        cid += 1
    sccs = {}
    for C in persist:
        sccs.setdefault(comp[C], []).append(C)
    sccs = [sorted(v) for v in sccs.values()]
    sccs.sort()
    # max quiet run from non-persistent reachable states
    maxrun = {C: None for C in persist}
    changed = True
    while changed:
        changed = False
        for C in nodes:
            if C in persist:
                continue
            vals = [maxrun[s] for (_, s) in succ[C] if s in maxrun and maxrun[s] is not None]
            cand = 1 + max(vals) if vals else 0
            if maxrun.get(C) != cand:
                maxrun[C] = cand
                changed = True
    # diameter within persist
    diam = 0
    unp = 0
    for s0 in persist:
        dist = {s0: 0}
        fr = [s0]
        while fr:
            v = fr.pop(0)
            for w in adj[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    fr.append(w)
        for t in persist:
            if t not in dist:
                unp += 1
            else:
                diam = max(diam, dist[t])
    return nodes, depth, persist, sccs, maxrun, diam, unp, adj


for h in range(1, 7):
    n = 4 ** h
    nodes, depth, persist, sccs, maxrun, diam, unp, adj = analyse_quiet(n)
    print("=" * 100)
    print("h=%d n=%d : quiet-input/quiet-output subgraph reachable from C_0=0 has %d states" % (h, n, len(nodes)))
    print("  persistent states: %d  -> %s" % (len(persist), persist))
    print("  depth of persistent states (min quiet rows from 0): %s" % {C: depth[C] for C in persist})
    print("  SCCs of persistent subgraph: %d" % len(sccs))
    for sc in sccs:
        print("     size %d : %s" % (len(sc), sc))
    if len(sccs) > 1:
        comp_of = {}
        for i, sc in enumerate(sccs):
            for C in sc:
                comp_of[C] = i
        edges = set()
        for C in persist:
            for s in adj[C]:
                if comp_of[s] != comp_of[C]:
                    edges.add((comp_of[C], comp_of[s]))
        oneway = sorted((a, b) for (a, b) in edges if (b, a) not in edges)
        print("     inter-component edges %s ; irreversible (no reverse): %s" % (sorted(edges), oneway))
    by_run = {}
    for C in nodes:
        if maxrun.get(C) is not None:
            by_run.setdefault(maxrun[C], []).append(C)
    print("  non-persistent reachable states: max quiet run -> states: %s" % {k: sorted(v) for k, v in sorted(by_run.items())})
    print("  persistent subgraph: unreachable ordered pairs %d of %d ; directed diameter %d" % (unp, len(persist) ** 2, diam))
    if 21 in nodes or 63 in nodes:
        print("  note: 21 in reachable quiet-input set: %s ; 63: %s" % (21 in nodes, 63 in nodes))

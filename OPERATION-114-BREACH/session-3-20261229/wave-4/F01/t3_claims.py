"""Task 3: test natural interpretations of the brief's listed (undefined) claims on the carry automaton
of multiplication by 4^h with unrestricted input digits {0,1,2}.   The full-input carry automaton of x(4^h)
has exactly 4^h states, so "the 256-state system" is read as the x256 = x(4^4) carry automaton.

Per state C of the quiet-output subgraph (transitions with output digit in {0,1}):
  persist(C)   : an infinite quiet-output path starts at C  (C can reach a cycle)
  maxrun(C)    : the longest quiet-output path starting at C (None if persist(C))
  depth(C)     : least number of quiet steps from C_0 = 0 to C (None if unreachable through quiet steps only)
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f01lib import reachable_carries

FULL = (0, 1, 2)


def quiet_succ(n, C):
    out = []
    for d in FULL:
        t = C + n * d
        if t % 3 != 2:
            out.append((d, t % 3, t // 3))
    return out


def analyse(n):
    states = list(range(0, n))
    succ = {C: [s[2] for s in quiet_succ(n, C)] for C in states}
    # persist = can reach a cycle: iteratively remove states with no successor (bottom-up)
    alive = set(states)
    while True:
        dead = {C for C in alive if not any(s in alive for s in succ[C])}
        if not dead:
            break
        alive -= dead
    persist = sorted(alive)
    # maximal quiet run from non-persistent states
    maxrun = {}
    for C in states:
        if C in persist:
            maxrun[C] = None
        else:
            # length = 1 + max over quiet successors that are... all successors of a non-persistent state are non-persistent? not necessarily
            pass
    changed = True
    while changed:
        changed = False
        for C in states:
            if C in persist:
                continue
            vals = [maxrun[s] for s in succ[C] if maxrun.get(s) is not None]
            cand = 1 + max(vals) if vals else 0
            if maxrun.get(C) != cand:
                maxrun[C] = cand
                changed = True
    # depth from 0 through quiet steps (BFS)
    depth = {0: 0}
    frontier = [0]
    while frontier:
        C = frontier.pop(0)
        for s in succ[C]:
            if s not in depth:
                depth[s] = depth[C] + 1
                frontier.append(s)
    # strongly connected components of the persistent subgraph (Kosaraju)
    nodes = persist
    adj = {C: [s for s in succ[C] if s in persist] for C in nodes}
    radj = {C: [] for C in nodes}
    for C in nodes:
        for s in adj[C]:
            radj[s].append(C)
    visited = set()
    order = []
    for s0 in nodes:
        if s0 in visited:
            continue
        stack = [(s0, iter(adj[s0]))]
        visited.add(s0)
        while stack:
            v, it = stack[-1]
            advanced = False
            for w in it:
                if w not in visited:
                    visited.add(w)
                    stack.append((w, iter(adj[w])))
                    advanced = True
                    break
            if not advanced:
                order.append(v)
                stack.pop()
    comp = {}
    cid = 0
    for s0 in reversed(order):
        if s0 in comp:
            continue
        stack = [s0]
        comp[s0] = cid
        while stack:
            v = stack.pop()
            for w in radj[v]:
                if w not in comp:
                    comp[w] = cid
                    stack.append(w)
        cid += 1
    sccs = {}
    for C in nodes:
        sccs.setdefault(comp[C], []).append(C)
    sccs = sorted(sccs.values())
    # cycles (minimal periodic orbits) among persistent states
    return states, persist, maxrun, depth, sccs, adj


for h in range(1, 5):
    n = 4 ** h
    states, persist, maxrun, depth, sccs, adj = analyse(n)
    print("=" * 100)
    print("h=%d  n=%d  states %d  (reachable from 0 through quiet-output steps: %d)" % (h, n, len(states), len(depth)))
    print(" persistent states (infinite quiet path exists): %d  -> %s" % (len(persist), persist if len(persist) <= 40 else str(persist[:40]) + "..."))
    print(" reachable-through-quiet-steps but NOT persistent: %d" % len([C for C in depth if C not in persist]))
    by_run = {}
    for C in states:
        if maxrun[C] is not None:
            by_run.setdefault(maxrun[C], []).append(C)
    print(" maxrun distribution (max quiet run length -> #states):", sorted((k, len(v)) for k, v in by_run.items()))
    for k in sorted(by_run):
        if len(by_run[k]) <= 12:
            print("    maxrun=%d : states %s" % (k, by_run[k]))
    print(" periodic components (SCCs of the persistent subgraph): %d" % len(sccs))
    for sc in sccs:
        print("    SCC size %d : %s" % (len(sc), sc if len(sc) <= 30 else str(sc[:30]) + "..."))
    if len(sccs) > 1:
        # one-way transitions between components
        comp_of = {}
        for i, sc in enumerate(sccs):
            for C in sc:
                comp_of[C] = i
        edges = set()
        for C in persist:
            for s in adj[C]:
                if comp_of[s] != comp_of[C]:
                    edges.add((comp_of[C], comp_of[s]))
        back = {(b, a) for (a, b) in edges}
        oneway = [(a, b) for (a, b) in sorted(edges) if (b, a) not in edges]
        print("    inter-component edges: %d ; irreversible (no reverse edge): %s" % (len(edges), oneway))
    # depth table
    dmax = max(depth.values())
    print(" depth (quiet steps from C_0=0) of reachable states: max depth %d ; states per depth:" % dmax,
          {k: len([1 for C in depth if depth[C] == k]) for k in range(0, dmax + 1)})
    # all-pairs shortest paths inside the persistent subgraph (directed)
    diam = 0
    unreachable = 0
    cnt = 0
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
            cnt += 1
            if t not in dist:
                unreachable += 1
            else:
                diam = max(diam, dist[t])
    print(" persistent subgraph: ordered pairs %d, unreachable pairs %d, directed diameter %d" % (cnt, unreachable, diam))

import time
t0 = time.time()
import numpy as np
def log(*a):
    print(" ".join(map(str, a)), flush=True)

def census(n, d):
    cur = {0: 1}
    for _ in range(d):
        nxt = {}
        for c, w in cur.items():
            for x in (0, 1):
                t = n*x + c
                if t % 3 <= 1:
                    nxt[t//3] = nxt.get(t//3, 0) + w
        cur = nxt
    return sum(cur.values())

# exact asymptotic rho: max Perron root over SCCs reachable from carry 0
def exact_rho(n):
    S = n + 1
    edges = {c: [t//3 for x in (0, 1) if (t := n*x + c) % 3 <= 1] for c in range(S)}
    seen = {0}; stack = [0]
    while stack:
        c = stack.pop()
        for t in edges[c]:
            if t not in seen:
                seen.add(t); stack.append(t)
    # Kosaraju SCC on 'seen'
    order = []; vis = set()
    def dfs1(u):
        st = [(u, iter(edges[u]))]
        vis.add(u)
        while st:
            node, it = st[-1]
            adv = False
            for v in it:
                if v in seen and v not in vis:
                    vis.add(v); st.append((v, iter(edges[v]))); adv = True; break
            if not adv:
                order.append(st.pop()[0])
    for s in sorted(seen):
        if s not in vis: dfs1(s)
    redg = {u: set() for u in seen}
    for u in seen:
        for v in edges[u]:
            redg[v].add(u)
    comp = {}; vis2 = set(); cnum = 0; comps = []
    for s in reversed(order):
        if s in vis2: continue
        st = [s]; vis2.add(s); C = []
        while st:
            u = st.pop(); C.append(u)
            for v in redg[u]:
                if v in seen and v not in vis2:
                    vis2.add(v); st.append(v)
        comps.append(C)
    best = 0.0
    for C in comps:
        if len(C) == 1:
            if C[0] in edges[C[0]]:
                best = max(best, 1.0)
            continue
        idx = {u: i for i, u in enumerate(C)}
        B = np.zeros((len(C), len(C)))
        for u in C:
            for v in edges[u]:
                if v in idx: B[idx[u], idx[v]] += 1
        best = max(best, float(max(abs(np.linalg.eigvals(B)))))
    return best

rho_claim = {4:1.6180, 7:1.6180, 10:1.6180, 13:1.4656, 16:1.3247, 19:1.4656, 22:1.3247,
             25:1.4656, 28:1.6180, 31:1.4971, 34:1.3247, 37:1.4656, 40:1.3803, 43:1.0076,
             46:1.1129, 49:1.0076, 73:1.6180, 82:1.6180, 85:1.4656, 91:1.4656}
log("EXACT Perron roots (max over reachable SCCs of carry graph):")
for n in sorted(rho_claim):
    r = exact_rho(n)
    log(f"  n={n}: exact rho={r:.4f}  claim={rho_claim[n]}  {'OK' if abs(r-rho_claim[n])<0.0005 else 'DIFFERS'}")

log("\nnear-thin convergence probe n=43,49 (census slopes over deepening windows):")
for n in (43, 49, 46):
    cs = [census(n, k) for k in (50, 100, 150, 200)]
    log(f"  n={n}: N_50,100,150,200 = {cs}, slopes (k=50-100, 100-150, 150-200): "
        f"{(cs[1]/cs[0])**0.02:.4f} {(cs[2]/cs[1])**0.02:.4f} {(cs[3]/cs[2])**0.02:.4f}")

# mini-socket 16: full-integer witness check for the 64 depth-13 partial witnesses
def clean_int(x):
    while x:
        if x % 3 > 1: return False
        x //= 3
    return True
m13 = 3**13
def clean_res(x, d):
    for _ in range(d):
        if x % 3 > 1: return False
        x //= 3
    return True
cands = [j for j in range(1, m13) if clean_res(j, 13) and clean_res(16*j % m13, 13)]
full = [j for j in cands if clean_int(16*j)]
log(f"\nMINI-SOCKET 16: {len(cands)} depth-13 partial witnesses; of these, FULLY-clean 16j:", full[:10], "count =", len(full))
# also any j in [1,3^16) with full clean j and full clean 16j (mini-socket brute to 3^16)
m16 = 3**16
cnt16 = 0; ex = None
for j in range(1, m16):
    if clean_int(j) and clean_int(16*j):
        cnt16 += 1
        if ex is None: ex = j
log("brute j<3^16 with j,16j BOTH fully clean integers: count =", cnt16, "example:", ex, "(S17 claims 0)")

log("\nTIME: %.1f s" % (time.time() - t0))

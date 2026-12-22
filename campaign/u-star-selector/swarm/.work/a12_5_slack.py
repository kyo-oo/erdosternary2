# A12 AUDIT PART 5 — (i) repaired slack-certificate check (child-green consumed),
# (ii) delay-record growth vs m-range, (iii) K_J reading (ii) via the c_inf cascade
# window, (iv) cycle persistence at larger W, (v) large-k word-scan bound.
import sys; sys.path.insert(0, '/home/z/my-project/swarm/.work')
from a12_lib import *
from itertools import product

def build(sig, k, r, W, s=None):
    if sig == 'S':
        if s is None: A = 1; cs = c_mod(60, k + W + 2)
        else: A = pow(4, P3[s], P3[W + 2]); cs = c_mod(s, k + W + 2)
    else:
        s = sig; A = pow(4, P3[s], P3[W + 2]); cs = c_mod(s, k + W + 2)
    z = (cs % P3[k + W]) // P3[k]; c0 = cs % P3[k]
    off = 4 * c0 // P3[k]; Z = (cs // P3[k]) % 3
    MW = P3[W]; M2 = P3[W + 1]
    amod = [(A * d) % M2 for d in range(3)]
    def pack(aC_w, cC, cD, pC, pD): return (((aC_w*4 + cC)*3 + cD)*4 + pC)*3 + pD
    init = pack(z % MW, 0, r, off, (Z + r) % 3)
    def succ(st):
        aC_w = st // 144; low = st % 144
        cC = low//36; cD = (low//12)%3; pC = (low//3)%4; pD = low%3
        cC2 = (cC + 4*cD)//3; pC2 = (pC + 4*pD)//3
        base = aC_w + amod[cD]
        out = []
        for eps in range(3):
            aC2 = ((base + eps*MW)//3) % MW
            t0 = aC2 % 3
            for d in range(3):
                out.append(pack(aC2, cC2, d, pC2, (t0+d)%3))
        return out
    def bad(st):   # parent vertex bad
        return not (st%3 == 2 and ((st//3)%4) in (0,3))
    def childgreen(st):
        low = st % 144; cC = low//36; cD = (low//12)%3
        return cD == 2 and cC in (0,3)
    return init, succ, bad, childgreen

print("== (i) REPAIRED slack certificate at W=8: after child-green, parent must fire ==")
print("    states = window x child pair x parent pair; bad-only = parent-bad AND")
print("    child-green-already-seen; check acyclicity + max slack (path length).")
def slack_check(sig, k, r, W, s=None):
    init, succ, bad, cg = build(sig,k,r,W,s)
    if not bad(init): return "GREEN_INIT", 0, 0
    # BFS with flag (0/1) over ALL states; collect post-green bad states
    from collections import deque
    seen = {init: 0}          # state -> max flag seen
    post = set()
    dq = deque([(init,0)])
    while dq:
        st, fl = dq.popleft()
        f2 = fl or (1 if cg(st) else 0)
        if bad(st) and f2: post.add(st)
        for w in succ(st):
            fw = seen.get(w, -1)
            nf = f2
            if fw < nf:
                seen[w] = nf
                dq.append((w, nf))
    if not post: return "NO_POST_GREEN", 0, 0
    # longest path / cycle detection in parent-bad subgraph reachable from post
    color = {}
    def dfs_limit():
        # iterative DFS with colors, restricted to bad states
        depth = {}
        best = 0
        for st0 in post:
            if color.get(st0,0): continue
            stack = [(st0, iter(succ(st0)))]
            color[st0] = 1; depth[st0] = 1
            while stack:
                v, it = stack[-1]
                adv = False
                for w in it:
                    if not bad(w): continue
                    c = color.get(w,0)
                    if c == 1:
                        return None   # cycle
                    if c == 0:
                        color[w] = 1; depth[w] = depth[v]+1
                        best = max(best, depth[w])
                        stack.append((w, iter(succ(w))))
                        adv = True
                        break
                if not adv:
                    color[v] = 2
                    stack.pop()
        return best
    res = dfs_limit()
    if res is None: return "CYCLE_POST_GREEN", len(post), -1
    return "SLACK_OK", len(post), res

CASES = [((1,1,1),None),((1,2,1),None),((1,4,1),None),((2,4,2),None),
         ((3,6,1),None),((3,2,2),None),(('S',4,1),4),(('S',4,1),None)]
for (ent,s) in CASES:
    sig,k,r = ent
    tag = f"({sig},k={k},r={r})" + (f"@s={s}" if (sig=='S' and s) else ("@s=inf" if sig=='S' else ""))
    v, npost, slack = slack_check(sig,k,r,8,s)
    print(f"  {tag}: {v}  post-green bad states={npost}  max slack={slack}")

print("\n== (iv) cycle persistence at W=14 (parent-bad region, entry (1,4,1)) ==")
for W in (8, 14):
    init, succ, bad, cg = build(1,4,1,W)
    color = {}; found = [False]; cnt=[0]
    stack=[(init, iter(succ(init)))] if bad(init) else []
    color[init]=1
    while stack and not found[0]:
        v,it = stack[-1]
        adv=False
        for w in it:
            if not bad(w): continue
            cnt[0]+=1
            c = color.get(w,0)
            if c==1: found[0]=True; adv=True; break
            if c==0:
                color[w]=1; stack.append((w, iter(succ(w)))); adv=True; break
        if not adv:
            color[v]=2; stack.pop()
    print(f"  W={W}: all-bad cycle reachable = {found[0]} (bad states seen before verdict: {cnt[0]})")

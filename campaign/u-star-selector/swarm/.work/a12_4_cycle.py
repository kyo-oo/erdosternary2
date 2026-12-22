# A12 AUDIT PART 4 — cycle anatomy: extract the all-bad cycle, test REALIZABILITY by
# exact periodic child streams (3-adic children), and measure delay-record growth.
import sys; sys.path.insert(0, '/home/z/my-project/swarm/.work')
from a12_lib import *
from collections import defaultdict

# ---- exact Omega stream for a given digit stream d[0..], entry (sig,k,r) ----
def exact_stream(sig, k, dseq, J, s=None):
    """returns list of parent vertices (pC,pD) rows 0..J driven by child trits dseq
    (dseq[0] must be r), using EXACT big-int aC = (z + A*(T mod 3^j))/3^j with T built
    from dseq. Also returns aC(j) values."""
    s_eff = {1:1,2:2,3:3}.get(sig, (s if s else 40))
    A = 4 ** P3[s_eff]
    cs = c_mod(s_eff, k + J + 4)
    z = (cs % P3[k + J + 3]) // P3[k]
    c0 = cs % P3[k]; off = 4 * c0 // P3[k]
    T = 0
    for j, d in enumerate(dseq):
        T += d * P3[j]
    verts = []
    pC, pD = off, ((cs // P3[k]) % 3 + dseq[0]) % 3
    for j in range(J + 1):
        # vertex j computed directly from X = z + A*T_j where T_j = T mod 3^{j+1}
        Tj = T % P3[j + 2]
        Xj = z + A * Tj
        pD = (Xj // P3[j]) % 3
        pC = (off + 4 * (Xj % P3[j])) // P3[j]
        verts.append((pC, pD))
    return verts

# ---- W-graph cycle extraction with labels ----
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
                out.append((pack(aC2, cC2, d, pC2, (t0+d)%3), d, eps))
        return out
    def bad(st):
        return not (st%3 == 2 and ((st//3)%4) in (0,3))
    return init, succ, bad

def extract_cycle(sig, k, r, W, s=None):
    init, succ, bad = build(sig, k, r, W, s)
    if not bad(init): return None
    parent = {}; order = []; idx = {init: 0}; onpath = [init]
    stack = [(init, 0)]
    while stack:
        v, i = stack[-1]
        ss = succ(v)
        advanced = False
        while i < len(ss):
            w, d, e = ss[i]; i += 1
            if not bad(w): continue
            if w in idx and w in onpath:
                # found cycle: reconstruct
                pos = onpath.index(w)
                cyc = onpath[pos:]
                return {"prepath": onpath[:pos], "cycle": cyc,
                        "cycle_len": len(cyc), "init": init}
            if w not in idx:
                idx[w] = len(order); order.append(w); onpath.append(w)
                stack[-1] = (v, i)
                stack.append((w, 0))
                advanced = True
                break
        if not advanced:
            onpath.pop(); stack.pop()
    return None

print("== 1. cycle anatomy at W=8 ==")
for (sig,k,r) in [(1,1,1),(1,2,1),(3,6,1),(2,4,2)]:
    c = extract_cycle(sig,k,r,8)
    print(f"  entry ({sig},k={k},r={r}): prepath len={len(c['prepath'])}, "
          f"cycle len={c['cycle_len']}, cycle states (pC,pD) = "
          f"{[ ((st//3)%4, st%3) for st in c['cycle'] ][:12]}")

print("\n== 2. REALIZABILITY: periodic child streams in the EXACT system ==")
print("   search short-period child trit streams d* (d0=r) whose exact parent stream")
print("   stays all-bad; report survivors per entry (J=400 exact rows).")
def periodic_search(sig, k, r, period_max=3, J=400, s=None):
    found = []
    import itertools
    for p in range(1, period_max + 1):
        for rest in itertools.product((0,1,2), repeat=p):
            d = [r] + list(rest)*400
            verts = exact_stream(sig, k, d[:J+3], J, s=s)
            if all(not (pD==2 and pC in (0,3)) for (pC,pD) in verts):
                found.append(tuple([r]+list(rest)))
                if len(found) >= 4: return found
    return found
for (sig,k,r) in [(1,1,1),(1,2,1),(1,3,2),(2,1,1),(3,3,1)]:
    f = periodic_search(sig,k,r)
    print(f"  entry ({sig},k={k},r={r}): all-bad periodic children (period<=3): "
          f"{f if f else 'NONE up to period 3'}")

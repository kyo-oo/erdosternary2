# A12 AUDIT PART 3 — the per-entry Omega-descent graphs: build, measure, cycle-check.
# Realization of I02's GSTOmegaDescentGraph: state = (parent pair, child pair, window class
# aC mod 3^W) with edges = the banked Omega equations (gst_omega_universal_equation /
# gstOmegaStep, ET2:6857-6900): the sound free-digit/free-top-trit over-approximation.
#   aC(j) = gstAffineMulCarry A z T j = (z + A*(T mod 3^j))/3^j     (ET2:6777)
#   pC(j+1) = (pC(j)+4*pD(j))/3 ; cC(j+1) = (cC(j)+4*cD(j))/3       (gstOmegaStep)
#   aC(j+1) = (aC(j)+A*cD(j))/3 ; pD(j+1) = (aC(j+1)+A*d)%3         (gstOmegaStep)
# Soundness: actual (d,eps) branch is always among the 9 successors (over-approx).
import sys; sys.path.insert(0, '/home/z/my-project/swarm/.work')
from a12_lib import *

def build_graph(sig, k, r, W, s=None):
    """returns (init_state, trans, n_window) for entry (sigma,k,r); sigma='S' uses
    s in {4, None->inf} (A = 4^(3^s) mod 3^(W+2); s=None => A==1, c_inf pin)."""
    if sig == 'S':
        if s is None:
            A = 1; cs = c_mod(60, k + W + 2)        # c_inf pin
        else:
            A = pow(4, P3[s], P3[W + 2]); cs = c_mod(s, k + W + 2)
    else:
        s = sig
        A = pow(4, P3[s], P3[W + 2]); cs = c_mod(s, k + W + 2)
    z = (cs % P3[k + W]) // P3[k]                   # c_s/3^k mod 3^W
    c0 = cs % P3[k]
    off = 4 * c0 // P3[k]
    Z = (cs // P3[k]) % 3
    aC0 = z % P3[W]
    # pack state: aC_w * 144 + cC*36 + cD*12 + pC*3 + pD  (cC,pC in 0..3; cD,pD in 0..2)
    def pack(aC_w, cC, cD, pC, pD):
        return (((aC_w * 4 + cC) * 3 + cD) * 4 + pC) * 3 + pD
    init = pack(aC0, 0, r, off, (Z + r) % 3)
    M2 = P3[W + 1]; MW = P3[W]
    # precompute amod[d] = A*d mod 3^(W+1)
    amod = [(A * d) % M2 for d in range(3)]
    def trans(st):
        aC_w = st // 144
        low = st % 144
        cC = low // 36; cD = (low // 12) % 3; pC = (low // 3) % 4; pD = low % 3
        cC2 = (cC + 4 * cD) // 3
        pC2 = (pC + 4 * pD) // 3
        out = []
        base = aC_w + amod[cD]
        for eps in range(3):
            num = base + eps * MW
            aC2 = (num // 3) % MW
            t0 = (aC2 % 3)
            for d in range(3):
                pD2 = (t0 + d) % 3
                out.append(pack(aC2, cC2, d, pC2, pD2))
        return out
    def bad(st):
        pD = st % 3; pC = (st // 3) % 4
        return not (pD == 2 and (pC == 0 or pC == 3))
    return init, trans, bad, P3[W]

def check(sig, k, r, W, s=None, verbose=True):
    init, trans, bad, nwin = build_graph(sig, k, r, W, s)
    if not bad(init):
        print(f"    init already GREEN (fires at row k) -- trivially closed")
        return "GREEN_INIT", 1, 0
    # iterative DFS with colors over the bad-only subgraph
    WHITE, GRAY, BLACK = 0, 1, 2
    color = {}
    stack = [(init, iter(trans(init)))]
    color[init] = GRAY
    nreach, maxpath = 1, 1
    pathlen = {init: 1}
    while stack:
        v, it = stack[-1]
        advanced = False
        for w in it:
            if not bad(w):
                continue
            nreach += 1
            c = color.get(w, WHITE)
            if c == GRAY:
                if verbose: print(f"    ALL-BAD CYCLE FOUND (hit gray state, W={W})")
                return "CYCLE", nreach, -1
            if c == WHITE:
                color[w] = GRAY
                pathlen[w] = pathlen[v] + 1
                maxpath = max(maxpath, pathlen[w])
                stack.append((w, iter(trans(w))))
                advanced = True
                break
        if not advanced:
            color[v] = BLACK
            stack.pop()
    return "WELLFOUNDED", nreach, maxpath

# ---- soundness spot-check: Omega-recurrence stream vs direct parent rows ----
def deterministic_check(sig, k, r, m, D=70, s=None):
    s_eff = {1:1,2:2,3:3}.get(sig, (s if s else 40))   # 'S' stabilized ~ s=40
    A = 4 ** P3[s_eff]
    cs = c_mod(s_eff, k + D + 4)
    z = (cs % P3[k + D + 3]) // P3[k]
    c0 = cs % P3[k]; off = 4 * c0 // P3[k]
    T = tail_mod(s_eff + k, m, D + 4)
    X = z + A * (T % P3[D + 3])
    b = 1 + P3[k] * m
    P = tail_mod(s_eff, b, k + D + 2)
    for j in range(D + 1):
        pDj = (X // P3[j]) % 3                    # parentDigit
        pCj = (off + 4 * (X % P3[j])) // P3[j]    # parentCarry (affine mul carry, seed off)
        dP = digit3(P, k + j); cP = carry4(P, k + j)
        if (pDj, pCj) != (dP, cP):
            print(f"    MISMATCH at j={j}: pred=({pDj},{pCj}) direct=({dP},{cP})")
            return False
    return True

print("== 0. soundness: Omega-recurrence stream vs direct parent rows ==")
for (sig,k,r,m) in [(1,2,1,169),(1,3,2,398),(3,6,1,550),('S',4,1,862)]:
    s = 4 if sig=='S' else sig
    print(f"  entry {(sig,k,r)} m={m}: stream==direct:", deterministic_check(sig,k,r,m,s=s))

print("\n== 1. per-entry Omega-descent graphs at W=8 (I02 claim: <= 12*12*3^8 = 944784 states) ==")
CASES = [((1,1,1),None),((1,2,1),None),((1,4,1),None),((2,4,2),None),((3,6,1),None),
         ((3,2,2),None),(('S',4,1),4),(('S',4,1),None),(('S',3,2),4),(('S',3,2),None)]
results = {}
for (ent, s) in CASES:
    sig,k,r = ent
    tag = f"({sig},k={k},r={r})" + (f"@s={s}" if (sig=='S' and s) else ("@s=inf" if sig=='S' else ""))
    print(f"  entry {tag}:")
    verdict, nreach, maxpath = check(sig,k,r,8,s)
    results[(ent,s)] = (verdict, nreach, maxpath)
    print(f"    W=8: {verdict}, reachable bad states={nreach}, max all-bad path={maxpath}")

print("\n== 2. W-scaling on one failing/succeeding entry (W=10,12) ==")
for (ent,s) in [((1,2,1),None),((1,4,1),None),((3,2,2),None)]:
    sig,k,r = ent
    for W in (10,12):
        verdict, nreach, maxpath = check(sig,k,r,W,s,verbose=False)
        print(f"  entry ({sig},k={k},r={r}) W={W}: {verdict} reach={nreach} maxpath={maxpath}")
        if verdict == "CYCLE": break

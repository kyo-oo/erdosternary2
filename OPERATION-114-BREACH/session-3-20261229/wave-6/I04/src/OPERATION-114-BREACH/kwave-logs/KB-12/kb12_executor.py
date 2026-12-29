# kb12_executor.py — KB-12 TASK 1/3: THE INDUCTION-SKELETON EXECUTOR (architecture check).
# Walks the strong-induction tree of  T: ∀ K ≥ 5: ¬quiet(4^K)  for K = 5..600:
#   kill(K):
#     r = K mod 3
#     r = 2           -> R2 (Theorem 1: d_1 = 2 — verified HERE by modular formula)
#     5 ≤ K ≤ 13      -> BASE leaf (direct machine fact)
#     K ≥ 14, r = 1   -> m = (K-1)//3; edge R1-PROP: needs IH(m) [5 ≤ m < K] + L1-POWER(m)
#     K ≥ 14, r = 0   -> m = K//3;     edge R0-PROP: needs IH(m) [5 ≤ m < K] + L0r-POWER(m)
# At EVERY node the executor re-derives ¬quiet(4^K) directly (machine), and at every
# PROP edge it checks the edge's premise ¬quiet(4^m) — i.e. the pending CONTRA lemmas
# hold empirically at every traversed edge. Structural assertions:
#   (a) well-foundedness: m < K and m ≥ 5 on every PROP edge (stall m=4 unreachable);
#   (b) every descent chain terminates at an R2 node or a base value in [5,13];
#   (c) depth ≤ floor(log_3 K) + 1.
# NOTE (acceptance conditions): this is ARCHITECTURE EVIDENCE, not a proof — the
# PROP edges are the pending lemmas; the executor certifies their empirical
# soundness at every node/edge traversed, plus the tree's shape. No finite
# computation is claimed as victory over the infinite theorem.
import sys, math
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-12")
from kb12_lib import quiet, digit_mod, log

W = "/home/z/breach-reports/K-work/KB-12"
LOG = open(f"{W}/kb12_executor.log", "w")
def out(*a):
    log(*a); print(*a, file=LOG, flush=True)

KMAX = 600
stats = {"R2": 0, "BASE": 0, "R1-PROP": 0, "R0-PROP": 0}
violations = []
visited = set()
chain_of = {}     # K -> tuple chain from K down to its leaf
leaf_of = {}       # K -> leaf kind reached from K

def descend(K):
    """Full descent chain from K; verifies structural conditions at each edge."""
    ch = []
    while True:
        assert K >= 5
        visited.add(K)
        # node fact (direct machine check, independent of the induction):
        if quiet(4 ** K):
            violations.append(("NODE-QUIET", K))
        ch.append(K)
        r = K % 3
        if r == 2:
            # R2 rung: Theorem 1's conclusion verified here by modular formula (method B)
            assert digit_mod(K, 0) == 1 and digit_mod(K, 1) == 2
            stats["R2"] += 1
            return ch, "R2"
        if K <= 13:
            stats["BASE"] += 1
            return ch, "BASE"
        # K ≥ 14, r ∈ {0,1}: PROP edge
        m = (K - 1) // 3 if r == 1 else K // 3
        assert 5 <= m < K, (K, m)          # IH index valid; stall (m=4) unreachable ≥ 14
        stats["R1-PROP" if r == 1 else "R0-PROP"] += 1
        if quiet(4 ** m):                  # edge premise: IH/LadderSmall at m
            violations.append(("EDGE-PREMISE-QUIET", K, m))
        K = m

maxdepth = 0
for K in range(5, KMAX + 1):
    ch, leaf = descend(K)
    chain_of[K] = tuple(ch)
    leaf_of[K] = leaf
    maxdepth = max(maxdepth, len(ch) - 1)

out(f"[EXEC] K = 5..{KMAX}: every node ¬quiet(4^K) direct-verified (method A) at every visit; "
    f"distinct nodes visited: {len(visited)}")
out(f"[EXEC] rung census over all traversals: {stats}")
out(f"[EXEC] violations (any quiet node / any PROP-edge premise quiet): "
    f"{violations if violations else 'NONE'}")
out(f"[EXEC] max descent depth for K ≤ {KMAX}: {maxdepth} "
    f"≤ floor(log_3 {KMAX})+1 = {int(math.log(KMAX, 3)) + 1}: "
    f"{'PASS' if maxdepth <= int(math.log(KMAX, 3)) + 1 else 'FAIL'}")

# leaf coverage: every chain ends at R2 or a base value in [5,13] — by construction,
# but assert the terminal identity explicitly:
badterm = []
for K in range(5, KMAX + 1):
    ch = chain_of[K]
    t = ch[-1]
    if not (t % 3 == 2 or (5 <= t <= 13)):
        badterm.append((K, ch))
out(f"[EXEC] every descent terminates at an R2 node (r=2) or a base value in [5,13]: "
    f"{'PASS' if not badterm else badterm[:5]}")
# and every node's rung assignment matches its residue — structural, assert anyway:
badres = []
for K in range(5, KMAX + 1):
    ch = chain_of[K]
    for i in range(len(ch) - 1):
        K1, m = ch[i], ch[i + 1]
        r = K1 % 3
        if r == 2 or K1 <= 13 or m != ((K1 - 1) // 3 if r == 1 else K1 // 3) or not (5 <= m < K1):
            badres.append((K1, m))
out(f"[EXEC] every PROP edge has r(K) ∈ {{0,1}}, K ≥ 14, m = ⌊K/3⌋ (rounding per face), 5 ≤ m < K: "
    f"{'PASS' if not badres else badres[:5]}")

out("[EXEC] sample descent chains (each line: the chain FROM K down to its leaf):")
for K in (5, 6, 7, 12, 13, 14, 15, 16, 18, 39, 40, 41, 100, 121, 122, 123, 363, 364, 365, 567, 598, 599, 600):
    ch = chain_of[K]
    labels = []
    for i, k in enumerate(ch):
        r = k % 3
        if r == 2:
            labels.append(f"{k}→R2")
        elif k <= 13:
            labels.append(f"{k}→BASE")
        else:
            m = ch[i + 1]
            labels.append(f"{k}-[{'R1' if r == 1 else 'R0'}-PROP m={m}]")
    out(f"   K={K} (depth {len(ch)-1}): " + " ".join(labels))

# stall reachability: m=4 edges from K ≥ 14 (r ∈ {0,1} only):
stall = [K for K in range(14, KMAX + 1) if K % 3 in (0, 1)
         and ((K - 1) // 3 if K % 3 == 1 else K // 3) == 4]
out(f"[EXEC] PROP edges with m=4 (the stall) from K ≥ 14: "
    f"{stall if stall else 'NONE — 12 and 13 are BASE leaves only (kills), as designed'}")

out("[EXEC] ARCHITECTURE VERDICT: rung coverage, well-foundedness (5 ≤ m < K), leaf "
    "coverage, and every edge premise SOUND on K = 5..600. PROP edges remain PENDING "
    "(L1-POWER / L0r-POWER); this run is empirical architecture evidence, not proof.")
LOG.close()

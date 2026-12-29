# ke07_t5.py — TASK 5: KB-12's induction-skeleton EXECUTOR, independently re-run.
# The skeleton descent: for K >= 5:
#   r = K mod 3 = 2         -> R2 rung (Theorem 1: 4^K = 7 mod 9, d_0=1, d_1=2);
#   5 <= K <= 13            -> BASE leaf (direct machine fact);
#   K >= 14, r = 1          -> R1-PROP edge to m = (K-1)//3;
#   K >= 14, r = 0          -> R0-PROP edge to m = K//3.
# Independent implementation (KE-07): memoized node-fact table computed with TWO
# digit extractors; census counted per traversal (KB-12 semantics); every PROP
# edge's premise ¬quiet(4^m) re-derived directly; structural asserts.
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-07")
from ke07_lib import log_open, tritsA, tritsB, quietA, quietB, powdig

out, LOGF = log_open("/home/z/breach-reports/K-work/KE-07/ke07_t5.log")


def node_quiet(K):
    """¬quiet(4^K) by two extractors + (for K≡2 mod 3) the 21_3 signature."""
    N = 4 ** K
    qa, qb = quietA(N), quietB(N)
    assert qa == qb
    if K % 3 == 2:
        # Theorem 1 receipt: two methods
        assert powdig(0, K) == 1 and powdig(1, K) == 2
        assert N % 9 == 7
    return qa


def run_executor(KMAX):
    stats = {"R2": 0, "BASE": 0, "R1-PROP": 0, "R0-PROP": 0}
    violations = []
    memo = {}
    maxdepth = 0
    chains = {}
    for K in range(5, KMAX + 1):
        chain = [K]
        k = K
        while True:
            if k not in memo:
                memo[k] = node_quiet(k)
            if memo[k]:  # quiet node => the skeleton's conclusion fails outright
                violations.append(("NODE-QUIET", k))
            r = k % 3
            if r == 2:
                stats["R2"] += 1
                break
            if k <= 13:
                stats["BASE"] += 1
                break
            m = (k - 1) // 3 if r == 1 else k // 3
            # structural well-formedness:
            if not (5 <= m < k):
                violations.append(("BAD-EDGE", k, m))
            # premise: IH/LadderSmall at m must hold (¬quiet(4^m)):
            if m not in memo:
                memo[m] = node_quiet(m)
            if memo[m]:
                violations.append(("PREMISE-QUIET", k, m))
            stats["R1-PROP" if r == 1 else "R0-PROP"] += 1
            chain.append(m)
            k = m
        chains[K] = chain
        maxdepth = max(maxdepth, len(chain) - 1)
    return stats, violations, maxdepth, chains, memo


for KMAX, expect in ((600, {"R2": 478, "BASE": 118, "R1-PROP": 407, "R0-PROP": 416}),):
    out(f"=== TASK 5: independent executor re-run, K = 5..{KMAX} (KB-12 audited range) ===")
    stats, violations, maxdepth, chains, memo = run_executor(KMAX)
    n_prop = stats["R1-PROP"] + stats["R0-PROP"]
    out(f"  rung census over traversals: {stats}  (KB-12 claims {expect}): "
        f"{'MATCH' if stats == expect else 'MISMATCH'}")
    out(f"  PROP descent edges: {n_prop} (KB-12 claims 823): "
        f"{'MATCH' if n_prop == 823 else 'MISMATCH'}")
    out(f"  violations (quiet node / bad edge / quiet premise): "
        f"{violations if violations else 'NONE'}")
    out(f"  distinct nodes visited: {len(memo)} (KB-12: 596); "
        f"max descent depth: {maxdepth} (KB-12: 4)")
    assert stats == expect and not violations and len(memo) == 596 and maxdepth == 4
    # sample chains cross-check vs KB-12's printed chains:
    for K, expect_chain in ((598, [598, 199, 66, 22, 7]),
                            (567, [567, 189, 63, 21, 7]),
                            (121, [121, 40, 13]),
                            (600, [600, 200]),
                            (15, [15, 5]),
                            (16, [16, 5])):
        ok = chains[K] == expect_chain
        out(f"  chain K={K}: {chains[K]} vs KB-12 {expect_chain}: "
            f"{'MATCH' if ok else 'MISMATCH'}")
        assert ok
    # leaf coverage + stall isolation:
    bad_leaf = [K for K in range(5, KMAX + 1)
                if not (chains[K][-1] % 3 == 2 or 5 <= chains[K][-1] <= 13)]
    stall = [K for K in range(14, KMAX + 1) if len(chains[K]) > 1 and chains[K][1] == 4]
    out(f"  every chain terminates at R2 or base [5,13]: "
        f"{'PASS' if not bad_leaf else bad_leaf[:5]}; "
        f"stall edges (m=4) from K>=14: {'NONE' if not stall else stall[:5]}")
    assert not bad_leaf and not stall

# ---- extension K = 5..3000 ----
KMAX = 3000
out(f"=== TASK 5 extension: K = 5..{KMAX} ===")
stats, violations, maxdepth, chains, memo = run_executor(KMAX)
n_prop = stats["R1-PROP"] + stats["R0-PROP"]
out(f"  rung census: {stats}; PROP edges {n_prop}; distinct nodes {len(memo)}; "
    f"max depth {maxdepth}; violations: {violations if violations else 'NONE'}")
assert not violations
out("TASK 5 VERDICT: executor re-run matches KB-12 exactly on K = 5..600 "
    "(census, 823 edges, depth, chains, zero misfires); extension to K = 3000 "
    "also zero misfires.")
LOGF.close()

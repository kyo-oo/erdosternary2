# kc06_t2_gt.py — KC-06 TASK 2: quiet-degree + F0-GT completeness at census depth.
#   (a) every non-quiet F0 member < 3^T factors as 3^a * c, c in {562, 7489, 61933}
#       (shift-product part EMPTY at this depth: clean thresholds far beyond 3^15,
#        collision sets empty — verified exhaustively here);
#   (b) descent analysis of every 3-free member: core / clean / collision;
#   (c) quiet members descend only to quiet cores; non-quiet only to non-quiet cores;
#   (d) receipts on the three non-quiet cores (spans, J, first clean descendants,
#       j = J-1 failures, banked 562*(3^19+1) = 653190945016, 562*(3^20+1) = 1959572833924).
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-06")
from kc06_lib import tri, tstr, quiet, span, first2, v3, strip3
from sympy import factorint

t0 = time.time()
WORK = "/home/z/breach-reports/K-work/KC-06"
LOG = open(f"{WORK}/kc06_t2_gt.log", "w")
def log(*a):
    print(*a, flush=True)
    print(*a, file=LOG, flush=True)

NQ_CORES = [562, 7489, 61933]

for T, ufile, mfile in ((13, "f0_unit13.txt", "f0_members13.txt"),
                        (15, "f0_unit15.txt", "f0_members15.txt")):
    P = 3 ** T
    U = [int(x) for x in open(f"{WORK}/{ufile}").read().split()]
    M = [int(x) for x in open(f"{WORK}/{mfile}").read().split()]
    Uset, Mset = set(U), set(M)

    log(f"\n================ DEPTH 3^{T}: |U| = {len(U)} 3-free, |M| = {len(M)} members")

    # ---- (a) non-quiet members = pure 3-ladders of the three non-quiet cores ----
    nq = [n for n in M if not quiet(n)]
    for n in nq:
        a = v3(n)
        c = strip3(n)
        assert c in NQ_CORES, f"GT VIOLATION < 3^{T}: non-quiet member {n} = 3^{a}*{c}, c not in core set"
    ladder_counts = {c: sum(1 for n in nq if strip3(n) == c) for c in NQ_CORES}
    log(f"(a) NON-QUIET members < 3^{T}: {len(nq)} = 3-ladders of non-quiet cores ONLY: "
        f"{ladder_counts} (562: a<=9, 7489: a<=6, 61933: a<=4 at 3^15); "
        f"shift-product part EMPTY (J(562)=19, J(7489)=26, J(61933)=32 >> log3 bound)")

    # collision-empty at depth: ALL products c * prod(3^{j_i}+1) < 3^T (>=1 factor) are NON-members
    coll_bad = 0
    for c in NQ_CORES:
        bound = (P - 1) // c
        prods = [1]
        i = 0
        while i < len(prods):
            d = prods[i]
            for j in range(1, 40):
                f = 3 ** j + 1
                if f > bound // d * 1 and d * f > bound:
                    break
                if d * f <= bound and d * f not in prods:
                    prods.append(d * f)
            i += 1
        # prods = all products of (3^j+1) factors (multisets collapse to distinct values) <= bound
        for d in prods[1:]:
            n = c * d
            if quiet(n * n * n):
                coll_bad += 1
                log(f"  COLLISION SURVIVOR: {c} * {d} = {n} IS a member (unclean product)")
    log(f"    collision sweep: every c*prod(3^j+1) < 3^{T} with >= 1 factor "
        f"(all multi-shift products enumerated) is a NON-member: "
        f"{'PASS (0 survivors)' if coll_bad == 0 else f'{coll_bad} SURVIVORS'}")

    # ---- (b) descent analysis ----
    def descents(u):
        out = []
        j = 1
        while 3 ** j + 1 <= u:
            d = 3 ** j + 1
            if u % d == 0:
                c = u // d
                if c in Uset:
                    out.append((j, c))
            j += 1
        return out

    CORES, CLEANRED, COLLONLY = [], [], []
    for u in U:
        ds = descents(u)
        if not ds:
            CORES.append(u)
        elif any(j >= span(c ** 3) + 1 for j, c in ds):
            CLEANRED.append((u, ds))
        else:
            COLLONLY.append((u, ds))
    log(f"(b) 3-free members: CORES {len(CORES)}, clean-reducible {len(CLEANRED)}, "
        f"collision-only {len(COLLONLY)}: {[u for u, _ in COLLONLY]}")

    # every member descends to a core (DFS over all paths); classify reachable cores
    def reachable_cores(u, seen=None):
        if seen is None:
            seen = set()
        ds = descents(u)
        if not ds:
            seen.add(u)
        for j, c in ds:
            if c not in seen:
                reachable_cores(c, seen)
        return seen

    quiet_ok = nonquiet_ok = 0
    for u in U:
        rc = reachable_cores(u)
        assert rc, u
        if quiet(u):
            assert all(quiet(c) for c in rc), f"quiet member {u} reaches non-quiet core {rc}"
            quiet_ok += 1
        else:
            assert rc <= set(NQ_CORES), f"non-quiet member {u} reaches {rc}"
            nonquiet_ok += 1
    log(f"(c) descents: {quiet_ok} quiet 3-free members reach ONLY quiet cores; "
        f"{nonquiet_ok} non-quiet reach ONLY {{{', '.join(map(str, NQ_CORES))}}} : PASS")

    qcores = sorted(c for c in CORES if quiet(c))
    nqcores = sorted(c for c in CORES if not quiet(c))
    log(f"    QUIET CORES < 3^{T} ({len(qcores)}): {qcores}")
    log(f"    NON-QUIET CORES < 3^{T} ({len(nqcores)}): {nqcores}")
    for u, ds in COLLONLY:
        for j, c in ds:
            log(f"    collision member {u} = {c}*(3^{j}+1), J({c}) = {span(c**3)+1} "
                f"(unclean by {span(c**3)+1-j})")

log(f"\n---- receipts on the three non-quiet cores (both depths share them) ----")
for c in NQ_CORES:
    X = c ** 3
    M_ = span(X)
    J = M_ + 1
    log(f"  c = {c} = {tstr(c)}_3: quiet(c) = {quiet(c)}, first2(c) = {first2(c)}, "
        f"3-free = {c % 3 != 0}, c^3 = {X} = ..._3 quiet = {quiet(X)}, "
        f"span(c^3) = {M_}, J = {J}; factorization: {factorint(c)}")
    # j = J-1 must fail with exactly one 2 at column 3(J-1)
    n1 = c * (3 ** (J - 1) + 1)
    assert not quiet(n1 ** 3)
    col = [i for i, d in enumerate(tri(n1 ** 3)) if d == 2]
    assert col == [3 * (J - 1)], (c, col)
    log(f"    j = J-1 = {J-1}: c*(3^{J-1}+1) = {n1} NOT a member; its 2s exactly at "
        f"column(s) {col} = [3*(J-1)] (threshold law receipt)")
    # first clean descendant IS a member
    n2 = c * (3 ** J + 1)
    assert quiet(n2 ** 3) and not quiet(n2)
    log(f"    j = J = {J}: c*(3^{J}+1) = {n2} IS a member (non-quiet, first clean descendant)")
assert 562 * (3 ** 19 + 1) == 653190945016 and 562 * (3 ** 20 + 1) == 1959572833924
assert quiet(653190945016 ** 3) and quiet(1959572833924 ** 3)
assert not quiet(653190945016) and not quiet(1959572833924)
log("  banked falsifiers re-verified: 562*(3^19+1) = 653190945016 and 562*(3^20+1) = "
    "1959572833924 are non-quiet F0 members (clean 562-forest, beyond census depth)")

# quiet cores factorizations
log("\nquiet core factorizations (< 3^13):")
for u in sorted(c for c in CORES if quiet(c)) if False else []:
    pass
U13 = [int(x) for x in open(f"{WORK}/f0_unit13.txt").read().split()]
Uset13 = set(U13)
def desc13(u):
    out = []
    j = 1
    while 3 ** j + 1 <= u:
        d = 3 ** j + 1
        if u % d == 0 and u // d in Uset13:
            out.append((j, u // d))
        j += 1
    return out
qcores13 = sorted(u for u in U13 if not desc13(u) and quiet(u))
for u in qcores13:
    log(f"  {u:>9} = {tstr(u)}_3 : {factorint(u)}")
log(f"\nT2 GT DONE [{time.time()-t0:.0f}s]")

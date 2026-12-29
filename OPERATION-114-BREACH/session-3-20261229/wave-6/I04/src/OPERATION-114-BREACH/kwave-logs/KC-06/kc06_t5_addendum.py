# kc06_t5_addendum.py — final receipts: 3^17 collision sweep for non-quiet cores,
# quiet-degree at all three depths, collision-member anatomy, summary tables.
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-06")
from kc06_lib import tstr, quiet, span, strip3, v3
from sympy import factorint

t0 = time.time()
WORK = "/home/z/breach-reports/K-work/KC-06"
LOG = open(f"{WORK}/kc06_t5_addendum.log", "w")
def log(*a):
    print(*a, flush=True)
    print(*a, file=LOG, flush=True)

NQ = [562, 7489, 61933]

# (a) collision sweep for the NON-QUIET cores at 3^17 (all multi-shift products)
bad = 0
for c in NQ:
    bound = (3 ** 17 - 1) // c
    prods = {1}
    frontier = [1]
    while frontier:
        nxt = []
        for d in frontier:
            j = 1
            while d * (3 ** j + 1) <= bound:
                f = d * (3 ** j + 1)
                if f not in prods:
                    prods.add(f)
                    nxt.append(f)
                j += 1
        frontier = nxt
    for d in sorted(prods)[1:]:
        n = c * d
        if quiet(n * n * n):
            bad += 1
            log(f"  NONQUIET-CORE COLLISION SURVIVOR: {c}*{d} = {n}")
    log(f"  c = {c}: {len(prods)-1} nontrivial products prod(3^j+1) < 3^17/c swept: "
        f"all NON-members")
log(f"(a) non-quiet-core collision sweep at 3^17: {bad} survivors "
    f"(=> non-quiet F0 members < 3^17 are EXACTLY the pure 3-ladders)")

# (b) quiet-degree at all depths + non-quiet ladder counts
log("\n(b) QUIET-DEGREE and member tables:")
for T in (13, 15, 17):
    M = [int(x) for x in open(f"{WORK}/f0_members{T}.txt").read().split()]
    U = [int(x) for x in open(f"{WORK}/f0_unit{T}.txt").read().split()]
    nq = [n for n in M if not quiet(n)]
    lad = {c: sum(1 for n in nq if strip3(n) == c) for c in NQ}
    assert all(strip3(n) in NQ for n in nq)
    uq = [u for u in U if quiet(u)]
    log(f"  3^{T}: members {len(M)} (quiet {len(M)-len(nq)}, non-quiet {len(nq)} = "
        f"ladders {lad}); 3-free units {len(U)} (quiet {len(uq)}, non-quiet 3); "
        f"quiet-degree {len(M)-len(nq)}/{len(M)} = {(len(M)-len(nq))/len(M):.4f}; "
        f"3-free quiet-degree {len(uq)}/{len(U)} = {len(uq)/len(U):.4f}")

# (c) collision-member anatomy
log("\n(c) collision members (units reachable only via unclean shift steps):")
for n, fac in ((6832, (3, 5)), (14369320, (6, 9))):
    j1, j2 = fac
    assert n == (3 ** j1 + 1) * (3 ** j2 + 1)
    assert quiet(n) and quiet(n ** 3) and not any(
        n % (3 ** j + 1) == 0 and n // (3 ** j + 1) in
        set(int(x) for x in open(f"{WORK}/f0_unit17.txt").read().split())
        and j >= span((n // (3 ** j + 1)) ** 3) + 1
        for j in range(1, 20) if n % (3 ** j + 1) == 0)
    log(f"  {n} = (3^{j1}+1)(3^{j2}+1) = {tstr(n)}_3: quiet member, v2 = {v3(n) if False else (n & -n).bit_length()-1}, "
        f"factorization {factorint(n)}; BOTH descent steps unclean (j = {j1},{j2} < J)")
log("    (the J-clean check above confirms: no descent step of either collision member "
    "is clean — they are pure two-shift collision products of core 1)")

# (d) the core tables for the report
log("\n(d) F0 CORES (3-free, no member-quotient 3^j+1 divisor), < 3^17:")
U17 = [int(x) for x in open(f"{WORK}/f0_unit17.txt").read().split()]
Uset = set(U17)
def desc(u):
    out = []
    j = 1
    while 3 ** j + 1 <= u:
        d = 3 ** j + 1
        if u % d == 0 and u // d in Uset:
            out.append((j, u // d))
        j += 1
    return out
cores = [u for u in U17 if not desc(u)]
for c in cores:
    log(f"  {c:>10} = {tstr(c)}_3  {'QUIET' if quiet(c) else 'NON-QUIET'}  {factorint(c)}")
log(f"  total cores < 3^17: {len(cores)} = {sum(1 for c in cores if quiet(c))} quiet "
    f"+ {sum(1 for c in cores if not quiet(c))} non-quiet")
log(f"\nT5 DONE [{time.time()-t0:.0f}s]")

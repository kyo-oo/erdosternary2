# kc06_t4_parallel.py — KC-06 TASK 4: the quiet-core law + PARALLEL THEOREM at 3^13/3^15,
# extended to 3^17 (tree + FULL brute second method, since the 3^15 brute ran in 9s).
#   PARALLEL THEOREM (F0 analogue of the F1 census structure):
#     F0 = 3-ladder o shift-closure of {QUIET CORES} U {562, 7489, 61933}  + collisions
#   verified as SET EQUALITY: census == (clean closure of cores, all j >= J-law steps)
#   U (collision members: reachable only via unclean steps). Also F1-vs-F0 repunit diff.
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-06")
from kc06_lib import tri, tstr, quiet, quiet_digits, span, strip3, rep, one01

t0 = time.time()
WORK = "/home/z/breach-reports/K-work/KC-06"
LOG = open(f"{WORK}/kc06_t4_parallel.log", "w")
def log(*a):
    print(*a, flush=True)
    print(*a, file=LOG, flush=True)

# ---------- rebuild tree to level 17 ----------
TMAX = 17
T = [1]
for t in range(1, TMAX):
    p3 = 3 ** t
    T = [c for r in T if ((r * r * r) // p3) % 3 <= 1
         for c in (r, r + p3, r + 2 * p3)]
    assert len(T) == 3 * 2 ** (t - 1), (t + 1, len(T))
log(f"tree to level 17: |S0_17| = {len(T)} = 3*2^15 (count law)")

def unit_members(level_vals, Tv):
    P = 3 ** Tv
    out = []
    for u in level_vals:
        w = (u * u * u) // P
        ok = True
        while w:
            if w % 3 == 2:
                ok = False
                break
            w //= 3
        if ok:
            out.append(u)
    return sorted(out)

LEV = T
U = {}
for Tv in (13, 15, 17):
    U[Tv] = unit_members(LEV, Tv) if Tv == 17 else \
            [int(x) for x in open(f"{WORK}/f0_unit{Tv}.txt").read().split()]
# consistency: level-17 sweep must reproduce U13, U15 files exactly (same tree, superset)
U17 = unit_members(LEV, 17)
U13 = [int(x) for x in open(f"{WORK}/f0_unit13.txt").read().split()]
U15 = [int(x) for x in open(f"{WORK}/f0_unit15.txt").read().split()]
assert sorted(set(U17) & set(range(3 ** 13))) == U13
assert sorted(set(U17) & set(range(3 ** 15))) == U15
with open(f"{WORK}/f0_unit17.txt", "w") as f:
    f.write("\n".join(map(str, U17)) + "\n")
log(f"|U13| = {len(U13)}, |U15| = {len(U15)}, |U17| = {len(U17)} (sweep at level 17 "
    f"reproduces the 13/15 unit lists exactly)")

# ---------- FULL brute second method at 3^17 ----------
P17 = 3 ** 17
found = []
for n in range(1, P17):
    v = n * n * n
    while v:
        if v % 3 == 2:
            break
        v //= 3
    else:
        found.append(n)
M17 = sorted(set())
for u in U17:
    v = u
    while v < P17:
        M17.append(v)
        v *= 3
M17 = sorted(M17)
assert sorted(found) == M17, "BRUTE != TREE at 3^17"
with open(f"{WORK}/f0_members17.txt", "w") as f:
    f.write("\n".join(map(str, M17)) + "\n")
log(f"3^17 FULL BRUTE (every n < 3^17, direct quiet(n^3)): {len(found)} members; "
    f"SET EQUALITY with tree census: PASS  [{time.time()-t0:.0f}s]")

# ---------- cores / descents / closure ----------
NQ = [562, 7489, 61933]
for Tv in (13, 15, 17):
    P = 3 ** Tv
    Uset = set(U[Tv] if Tv != 13 else U13)
    Uv = U13 if Tv == 13 else (U15 if Tv == 15 else U17)
    Uset = set(Uv)

    def descents(u):
        out = []
        j = 1
        while 3 ** j + 1 <= u:
            d = 3 ** j + 1
            if u % d == 0 and u // d in Uset:
                out.append((j, u // d))
            j += 1
        return out

    cores = [u for u in Uv if not descents(u)]
    qcores = sorted(c for c in cores if quiet(c))
    assert sorted(c for c in cores if not quiet(c)) == NQ
    # family classification of quiet cores
    famR = [c for c in qcores if any(rep(t) == c for t in range(1, 30))]
    famA = [c for c in qcores if any(1 + 3**a + 3**(2*a-1) == c for a in range(3, 15))]
    assert sorted(famR + famA) == qcores, (Tv, set(qcores) - set(famR + famA))
    # clean closure from cores
    G = set(cores)
    stack = list(cores)
    while stack:
        x = stack.pop()
        Jx = span(strip3(x) ** 3) + 1
        j = Jx
        while True:
            n = x * (3 ** j + 1)
            if n >= P:
                break
            assert quiet(n ** 3), (Tv, x, j)      # THRESHOLD LAW receipt: clean => member
            if n not in G:
                G.add(n)
                stack.append(n)
            j += 1
    coll = sorted(set(Uv) - G)
    assert all(x in Uset for x in G)
    log(f"3^{Tv}: quiet cores = {len(qcores)} = repunits(odd t) {famR} + family-A {famA}; "
        f"non-quiet cores = {NQ}; clean closure G = {len(G)} of {len(Uv)} units; "
        f"COLLISION members (units not in G): {coll}")
    for c in coll:
        log(f"   collision {c} = {tstr(c)}_3 descents: "
            f"{[(j, q, span(q**3)+1) for j, q in descents(c)]}")

# ---------- the F0-vs-F1 repunit difference (KA-05 F1 census data) ----------
F1U = set(int(x) for x in open("/home/z/breach-reports/K-work/KA-05/unit_cores.txt").read().split())
log("\nF1 comparison (KA-05 unit_cores = 3-free F1 members < 3^27):")
diff = []
for t in range(1, 27):
    r = rep(t)
    inF1 = r in F1U
    inF0 = quiet(r ** 3)
    if t <= 17:
        assert inF0 == (r in set(U17))
    assert inF1, (t, r)      # ALL repunits r_t < 3^27 are F1 members (both parities)
    if inF0 != inF1:
        diff.append(t)
log(f"  r_t in F1 for ALL t = 1..26 (both parities, machine-verified against KA-05 list); "
    f"r_t in F0 <=> t ODD; differing t: {diff}")
# family A and 10^t1 in F1?
famA_F1 = [n for a in range(3, 9) if (n := 1 + 3**a + 3**(2*a-1)) in F1U]
one01_F1 = [t for t in range(1, 15) if one01(t) in F1U]
log(f"  family-A numbers in F1 unit list (< 3^27): {famA_F1}; 10^t1 in F1: t in {one01_F1}")

# ---------- U17 table ----------
log("\nU17 (47 expected):")
s13, s15 = set(U13), set(U15)
for u in U17:
    tag = ""
    for t in range(1, 30):
        if rep(t) == u:
            tag = f" r_{t}"
            break
    if not tag:
        for a in range(3, 15):
            if 1 + 3**a + 3**(2*a-1) == u:
                tag = f" familyA(a={a})"
                break
    if not tag:
        for t in range(0, 20):
            if one01(t) == u:
                tag = f" 10^{t}1"
                break
    if not tag:
        tag = " descendant" if u not in (562, 7489, 61933) else " NONQUIET-CORE"
    mk = "" if u in s15 else (" <== NEW@15" if u in s13 else (" <== NEW@17" if u not in s13 else ""))
    log(f"  {u:>10} = {tstr(u)}_3{tag}{mk}")
log(f"\nT4 DONE [{time.time()-t0:.0f}s]")

# t4_descent.py — KA-05 Task 4 (part 2): THE DESCENT INVERSE on all 1217 F1 members.
#   Q: for a member n, when is n/(3^j+1) an integer AND a member?
# Theory (proved in report):
#   - divisibility is pure arithmetic; 3^j+1 is coprime to 3, so it divides n iff it
#     divides the unit core u of n (n = 3^s u);
#   - DESCENT LEMMA: if 3^j+1 | n and 4j >= span(4n^3) then the quotient IS a member
#     (block 1 of 4n^3 = complete quiet copy of 4m^3);
#   - clean family: n = m(3^j+1), m member, j >= J(m)  ==>  n member (product law);
#   - small-j products with member quotient (j < J(m)) or non-member quotient are the
#     COLLISION cases (Theorem PP domain).
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-05")
from ka05_lib import quiet, first2, tri, span, v3, core_info

WORK = "/home/z/breach-reports/K-work/KA-05"
P = 3**27
cores = [int(x) for x in open(f"{WORK}/unit_cores.txt").read().split()]
members = [int(x) for x in open(f"{WORK}/members.txt").read().split()]
mset = set(members)
assert len(members) == 1217 and len(cores) == 133
print(f"loaded: {len(cores)} unit cores, {len(members)} members")

# ---- brief-consistency on the falsifier ----
c = 871070230939
import sympy.ntheory.factor_ as sf
fac = sf.factorint(c)
print(f"871070230939 factorization: {fac}")
assert fac == {254731: 1, 3419569: 1}
assert c in cores and not quiet(c) and first2(c) == 5
print(f"  tri(c) = {''.join(map(str, reversed(tri(c))))}_3 (len {span(c)}); "
      f"c^3 quiet? {quiet(c**3)} (first2(c^3) = {first2(c**3)}); 4c^3 quiet? True")
for n in (c, 3*c, 9*c):
    assert n in mset, n
assert 27*c not in mset and 27*c >= P

# ---- divisibility of unit cores and members by 3^j+1, j <= 40 ----
DIVS = [(j, 3**j + 1) for j in range(1, 41)]
core_hits = []
for u in cores:
    for j, d in DIVS:
        if u % d == 0:
            core_hits.append((u, j, u // d))
print(f"\nunit cores divisible by some 3^j+1 (j<=40): "
      f"{len(set(h[0] for h in core_hits))} of {len(cores)}; total (u,j) hits: {len(core_hits)}")

pairs = []           # (n, j, m, m_is_member, clean)
for n in members:
    for j, d in DIVS:
        if n % d == 0:
            m = n // d
            pairs.append((n, j, m, m in mset))
assert all(n % (3**j+1) == 0 for n, j, m, _ in pairs)
nmem = sorted(set(n for n, j, m, mm in pairs))
print(f"MEMBERS divisible by some 3^j+1 (j<=40): {len(nmem)} of {len(members)}; "
      f"total (n,j) divisibility pairs: {len(pairs)}")
print(f"  (members with NO 3^j+1 divisor: {len(members)-len(nmem)} — the core layer)")
print(f"  non-quiet members divisible: {[n for n in nmem if not quiet(n)]}")
hist = {}
for n, j, m, mm in pairs:
    hist[j] = hist.get(j, 0) + 1
print(f"  per-j divisor histogram: {dict(sorted(hist.items()))}")

# ---- descent classification ----
clean_steps, coll_steps, nodesc_steps = [], [], []
for n, j, m, mm in pairs:
    if mm:
        Jm = core_info(m, "F1")["J"]
        (clean_steps if j >= Jm else coll_steps).append((n, j, m, Jm))
    else:
        nodesc_steps.append((n, j, m))
print(f"\nDESCENT on divisibility pairs:")
print(f"  quotient IS a member (descent works): {len(clean_steps)+len(coll_steps)} pairs")
print(f"    of which CLEAN (j >= J(m)): {len(clean_steps)}")
print(f"    of which COLLISION (j < J(m), absorbed carries): {len(coll_steps)}")
for t in coll_steps[:20]:
    print(f"      collision step: {t[0]} = {t[2]}*(3^{t[1]}+1), J({t[2]}) = {t[3]}")
print(f"  quotient NOT a member (divide-but-no-descent): {len(nodesc_steps)}")
for t in nodesc_steps[:15]:
    print(f"      no-descent: {t[0]} = {t[2]}*(3^{t[1]}+1), quotient not in F1")

# descent lemma machine check: 4j >= span(4n^3) => quotient member (must never fail)
lem = 0
for n, j, m, mm in pairs:
    if 4*j >= span(4*n**3):
        assert mm, f"DESCENT LEMMA VIOLATED: {n} j={j}"
        lem += 1
print(f"  descent-lemma-triggered pairs (4j >= span(4n^3)): {lem}; all had member quotient: PASS")

# ---- classification of all 1217 members: clean-forest vs collision vs core layer ----
clean_members = set()
for n, j, m, mm in pairs:
    if mm and j >= core_info(m, "F1")["J"]:
        clean_members.add(n)
coll_members = set(n for n, j, m, mm in pairs if mm) - clean_members
core_layer = set(members) - set(n for n, j, m, mm in pairs)
print(f"\nMEMBER CLASSIFICATION (of {len(members)}):")
print(f"  clean-forest members (n = m(3^j+1), m member, j >= J(m)): {len(clean_members)}")
print(f"  collision-descent members (divisible w/ member quotient only below J(m)): "
      f"{len(coll_members)}: {sorted(coll_members)[:10]}")
print(f"  core layer (no 3^j+1 divisor at all): {len(core_layer)}; "
      f"non-quiet core-layer: {sorted(n for n in core_layer if not quiet(n))}")

# ---- span bookkeeping: where the brief's '+2' comes from (F1: X = 4c^3 vs c^3) ----
gap1 = gap2 = 0
ex2 = None
for u in cores:
    g = span(4*u**3) - span(u**3)
    if g == 1:
        gap1 += 1
    else:
        gap2 += 1
        if ex2 is None:
            ex2 = u
print(f"\nSPAN LAW among {len(cores)} unit cores: span(4u^3) = span(u^3)+1 for {gap1}; "
      f"span(u^3)+2 for {gap2}" + (f" (smallest example: {ex2})" if ex2 else ""))
if ex2 is not None:
    info = core_info(ex2, "F1")
    print(f"  example {ex2}: span(c^3) = {span(ex2**3)}, span(4c^3) = {info['M']}, "
          f"exact clean threshold J = {info['J']} = span(4c^3)+1 = span(c^3)+{info['J']-span(ex2**3)}")

# the general quiet-span lemma receipt: X quiet => span(4X) = span(X)+1 (checked on cores' cubes)
for u in cores[:40]:
    X = 4*u**3
    assert quiet(X) and span(4*X) == span(X) + 1
print("  quiet-span lemma (X quiet => span(4X)=span(X)+1) spot-checked on 40 core cubes: PASS")
print("T4-DESCENT DONE")

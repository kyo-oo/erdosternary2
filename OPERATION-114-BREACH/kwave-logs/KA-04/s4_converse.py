# s4_converse.py — ROUTE 3: algebraic identity, clean descent, exact thresholds,
# amended-GT census checks, depth-2 nesting, power-of-2 (Catalan) side.
import sys
from sympy import factorint
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-04")
from ka04_lib import *

def supp_diam(X):
    s = [i for i, d in enumerate(digits(X)) if d]
    return (max(s) - min(s)) if s else 0

def shift_member(c, j, kappa):
    return c * (3**j + 1)

print("=" * 78)
print("KA-04 ROUTE 3 — CLEAN DESCENT BICONDITIONAL (the GT descent step)")
print("  CLAIM: for j >= D+2 (D = support diameter of kappa*c^3):")
print("         c*(3^j+1) in F_kappa  <=>  c in F_kappa   [copy-1 verbatim lemma]")
print("=" * 78)
battery = [
    (562, 1), (7489, 1), (61933, 1), (1959572833924, 1),
    (871070230939, 4),
    (4, 4), (13, 4), (40, 4), (364, 4),      # quiet F1 members
    (10, 1), (100, 1), (3280, 4), (2125768, 4),   # quiet members (all-ones/one-plus families)
    (5, 1), (7, 1), (11, 1), (14, 1), (2, 1), (6, 1), (281, 1), (563, 1),
    (7490, 1), (61934, 1), (871070230940, 4), (1000000, 1),
]
allok = True
for c, kap in battery:
    D = supp_diam(kap * c**3)
    base = quiet(kap * c**3)
    row = []
    for j in range(D + 2, D + 5):
        n = shift_member(c, j, kap)
        mem = quiet(kap * n**3)
        # copy-1 verbatim: digits of kappa*n^3 on [0, D] == digits of kappa*c^3
        dn, dc = digits(kap * n**3), digits(kap * c**3)
        verbatim = dn[:len(dc)] == dc
        # non-quietness inheritance: n non-quiet <=> c non-quiet (digit-disjoint supports)
        nq = quiet(n) == quiet(c)
        row.append((j, mem, verbatim, nq))
        if mem != base:
            allok = False
            print(f"  !! BICONDITIONAL FAIL c={c} j={j}: member={mem} base={base}")
        if not verbatim:
            allok = False
            print(f"  !! COPY-1 VERBATIM FAIL c={c} j={j}")
    print(f"c={c:13d} kappa={kap} D={D:3d} inF={base}: "
          + "  ".join(f"j={j}:{'MEM' if m else 'no'}" for j, m, v, nq in row))
print(f"BICONDITIONAL holds on battery ({len(battery)} bases x 3 shifts): {allok}")
print("  [F0/F1 mixed, members and non-members, quiet and non-quiet cores]")

print()
print("=" * 78)
print("EXACT CLEAN THRESHOLDS — refining brief's j >= M+2 to T = D+2")
print("=" * 78)
for c, kap, name in [(562, 1, "F0 core 562"), (7489, 1, "F0 core 7489"),
                     (61933, 1, "F0 core 61933"), (1959572833924, 1, "F0 core 1959..."),
                     (871070230939, 4, "F1 core 871...")]:
    D = supp_diam(kap * c**3)
    # test j = D+1 (should fail: collision), D+2, D+3 (should pass)
    res = []
    for j in [D + 1, D + 2, D + 3]:
        n = c * (3**j + 1)
        res.append((j, quiet(kap * n**3), quiet(n)))
    ok = (not res[0][1]) and res[1][1] and res[2][1] and (res[1][2] == quiet(c))
    print(f"{name}: D={D}, T=D+2={D+2}: j={D+1}: quiet={res[0][1]} | "
          f"j={D+2}: quiet={res[1][1]} nonquiet_n={res[1][2]} | j={D+3}: quiet={res[2][1]}"
          f"   [T exact: {ok}]")
    assert ok, "threshold law mismatch"

print()
print("=" * 78)
print("DEPTH-2 NESTING — 562*(3^19+1)*(3^j2+1), exact nested threshold")
print("=" * 78)
c1 = 562 * (3**19 + 1)
D2 = supp_diam(c1**3)
print(f"depth-1 member 653190945016: D_2 = {D2}, predicted nested threshold j2 = D_2+2 = {D2+2}")
for j2 in [D2 + 1, D2 + 2, D2 + 3]:
    n2 = c1 * (3**j2 + 1)
    q = quiet(n2**3)
    print(f"  j2={j2}: (562*(3^19+1)*(3^{j2}+1))^3 quiet: {q}")
assert not quiet((c1 * (3**(D2+1) + 1))**3)
assert quiet((c1 * (3**(D2+2) + 1))**3)
# second method: digit-block superposition of the 4 copies of c1^3 at 0, j2+1, 2j2+1, 3j2
j2 = D2 + 2
n2 = c1 * (3**j2 + 1)
dn2, dc1 = digits(n2**3), digits(c1**3)
blocks_ok = all(
    dn2[o + i] == dc1[i]
    for o in [0, j2 + 1, 2 * j2 + 1, 3 * j2]
    for i in range(len(dc1))
)
gaps_ok = all(d == 0 for d in dn2[len(dc1): j2 + 1])
print(f"  second method (digit-block superposition of 4 copies of c1^3): blocks_ok={blocks_ok} gaps_ok={gaps_ok}")
assert blocks_ok and gaps_ok

print()
print("=" * 78)
print("AMENDED GT AT CENSUS DEPTH — the falsifier dichotomy (machine re-verification)")
print("=" * 78)
# F0 non-quiet <= 3^26 (banked A-13/A-05): 4 primitives + 1 depth-1 forest member
F0cores = [562, 7489, 61933, 1959572833924, 653190945016]
for n in F0cores:
    assert quiet(n**3) and not quiet(n)
prim = [n for n in F0cores if not any(n % (3**j + 1) == 0 and quiet((n // (3**j + 1))**3)
                                      and not quiet(n // (3**j + 1)) for j in range(1, 40))]
print(f"F0 non-quiet cores: 5 total; PRIMITIVE (no clean shift factor): {[str(p) for p in prim]}")
print(f"  forest member: 653190945016 = 562*(3^19+1) [verified above]")
# F1 non-quiet <= 3^27: the primitive + its 3^a multiples (3c < 3^27 < 9c)
c = 871070230939
mult = [a for a in range(0, 4) if 3**a * c < 3**27]
print(f"F1 non-quiet members < 3^27: {[3**a * c for a in mult]} (a={mult}); primitive: {c}")
for a in mult:
    assert quiet(4 * (3**a * c)**3) and not quiet(3**a * c)
assert not any(c % (3**j + 1) == 0 for j in range(1, 80)), "F1 primitive has shift factor?!"
print(f"  871... divisible by 3^j+1 for j in [1,79]: NO (primitive confirmed; factors {factorint(c)})")

print()
print("=" * 78)
print("CATALAN SIDE (Theorem PP input): 3^j+1 is never a power of 2 for j >= 2")
print("=" * 78)
bad = []
for j in range(2, 121):
    f = factorint(3**j + 1)
    if all(p == 2 for p in f):
        bad.append(j)
print(f"j in [2,120] with 3^j+1 = 2^e: {bad}  (expect [])")
assert not bad
# smallest falsifier size law: from core c, first forest member at c*(3^{D+2}+1)
for c, kap in [(562, 1), (871070230939, 4)]:
    D = supp_diam(kap * c**3)
    first = c * (3**(D + 2) + 1)
    print(f"core {c}: first forest member at j=D+2={D+2}: size = {first:.3e} "
          f"(~3^{first and len(digits(first))}) vs core^4 ~ {c**4:.2e}")

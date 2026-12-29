# a13_r3.py — ROUTE 3: the x4 discriminator on the falsifier forest.
# (1) clean copy-through at depth 1 and 2 (2-support copies through the shift-product),
# (2) the F1-side falsifier scan (first level, clean AND dirty j),
# (3) dirty depth-2 F0-membership scan (conspiracy hunt),
# (4) the x4 misalignment demo on n = 562*(3^19+1).
import sys
sys.path.insert(0, "/home/z/breach-reports/A-13_work")
from a13_lib import digs, quiet, first2, supp2, span, adj_ones, tri

PRIMS = [562, 7489, 61933]
OFF = lambda j: [0, j+1, 2*j+1, 3*j]   # copy offsets of (3^j+1)^3

print("=== (1a) CLEAN depth-1: m = c*(3^j+1), j >= span(c^3)+2 ===")
# span(4c^3) = span(c^3)+1 (quiet cube, unit c): the 4-copies need one more column
# of gap. j >= M+3: pure copy-through. j = M+2 (exact F0 threshold): copies collide
# at the single shared column 3j with 1+1 = 2 (top digit of the 2j+1-copy = bottom
# digit of the 3j-copy = 1) -- the boundary-collision mechanism.
for c in PRIMS:
    M = span(c**3)
    s2c = supp2(4*c**3)
    # j = M+2: boundary collision at 3j
    j = M+2
    m = c*(3**j+1)
    assert quiet(m**3) and not quiet(m) and not quiet(4*m**3)
    pred = sorted(set([q for o in [0, j+1, 2*j+1] for q in [o+q for q in s2c]] +
                      [3*j + q for q in s2c] + [3*j]))
    assert supp2(4*m**3) == pred, (c, j, supp2(4*m**3), pred)
    print(f"c = {c}, j = {M+2} (=F0 threshold): 4m^3 HAS 2; supp2 = copies+boundary "
          f"collision at 3j = {3*j}  PASS")
    # j >= M+3: pure copy-through
    for j in range(M+3, M+3+8):
        m = c*(3**j+1)
        m3 = m**3
        assert quiet(m3), (c, j)
        assert not quiet(m)
        pred = sorted(o+q for o in OFF(j) for q in s2c)
        got = supp2(4*m3)
        assert got == pred, (c, j, got, pred)
        assert not quiet(4*m3)
    print(f"c = {c}: j in [{M+3}, {M+10}]: m^3 quiet, m not quiet, 4m^3 HAS 2, "
          f"supp2(4m^3) = offsets+{s2c}  -> 8/8 pure copy-through PASS")

print("\n=== (1b) CLEAN depth-2 copy-through ===")
for c, j1 in [(562, 19), (7489, 26), (61933, 32)]:
    m1 = c*(3**j1+1)
    M1 = span(m1**3)
    s2m1 = supp2(4*m1**3)
    # j2 = M1+2: boundary collision at 3*j2
    j2 = M1+2
    m2 = m1*(3**j2+1)
    assert quiet(m2**3) and not quiet(m2) and not quiet(4*m2**3)
    pred = sorted(set([o+q for o in [0, j2+1, 2*j2+1] for q in s2m1] +
                      [3*j2+q for q in s2m1] + [3*j2]))
    assert supp2(4*m2**3) == pred
    # j2 >= M1+3: pure copy-through
    for j2 in range(M1+3, M1+3+3):
        m2 = m1*(3**j2+1)
        assert quiet(m2**3) and not quiet(m2) and not quiet(4*m2**3)
        pred = sorted(o+q for o in OFF(j2) for q in s2m1)
        assert supp2(4*m2**3) == pred
    print(f"c = {c}: m1 = c(3^{j1}+1) (span m1^3 = {M1}), j2 = M1+2 boundary + "
          f"j2 in [{M1+3},{M1+5}]: 4/4 depth-2 PASS (m2 up to {len(tri(m2))} trits)")

print("\n=== (2) F1-side falsifier scan: is 4*(c*(3^j+1))^3 EVER quiet? ===")
hits = []
for c in PRIMS:
    M = span(c**3)
    for j in range(1, M+22):
        m = c*(3**j+1)
        if quiet(4*m**3):
            hits.append((c, j, m))
print(f"clean+dirty first-level scan, c in prims, j in [1, M+21]: "
      f"F1 falsifiers found: {hits if hits else 'NONE (x4 kills the whole first level)'}")

print("\n=== (3) dirty depth-2 F0-membership scan (conspiracy hunt) ===")
# m2 = c*(3^j1+1)*(3^j2+1) with j2 < span(m1^3)+2 (dirty) or j1 dirty:
# does m2^3 ever come back quiet (F0 membership via conspiracy)?
found = []
for c in PRIMS:
    M = span(c**3)
    jclean = M+2
    m1c = c*(3**jclean+1)
    M1 = span(m1c**3)
    # (3a) clean j1, dirty j2
    for j2 in range(1, M1+1):
        m2 = m1c*(3**j2+1)
        if quiet(m2**3):
            found.append(('clean-dirty', c, jclean, j2, m2))
    # (3b) dirty j1, any j2 up to span+2
    for j1 in range(1, jclean):
        m1 = c*(3**j1+1)
        Ms = span(m1**3)
        for j2 in range(1, Ms+3):
            m2 = m1*(3**j2+1)
            if quiet(m2**3):
                found.append(('dirty-any', c, j1, j2, m2))
print(f"dirty depth-2 F0 conspiracies: {found if found else 'NONE'}")
if found:
    for kind, c, j1, j2, m2 in found:
        print(f"  {kind}: c={c} j1={j1} j2={j2} m={m2}: 4m^3 quiet? {quiet(4*m2**3)}; "
              f"m quiet? {quiet(m2)}; m^3 adjacent-1s: {adj_ones(m2**3)[:5]}")

print("\n=== (4) the x4 mechanism demo: n = 562*(3^19+1) ===")
c, j = 562, 19
n = c*(3**j+1)
n3 = n**3
print(f"n = {n}")
print(f"n^3 = {len(tri(n3))} trits, quiet: {quiet(n3)}")
print(f"  copy offsets of 562^3 in n^3: {OFF(j)}, supp(562^3) = "
      f"{[q for q,t in enumerate(digs(c**3)) if t==1]}")
print(f"  n^3 support = union of offset+supp(562^3) -> verified: "
      f"{sorted(set(o+q for o in OFF(j) for q,t in enumerate(digs(c**3)) if t==1)) == [q for q,t in enumerate(digs(n3)) if t==1]}")
print(f"4n^3 quiet? {quiet(4*n3)}   supp2(4n^3) = {supp2(4*n3)}")
print(f"  predicted (pure copies) = offsets {OFF(j)} + supp2(4*562^3) {supp2(4*c**3)}: "
      f"{sorted(o+q for o in OFF(j) for q in supp2(4*c**3))}")
print(f"  boundary collision at 3j = {3*j}: span(4*562^3) = {span(4*c**3)} = span(562^3)+1;")
print(f"  at j = M+2 the 2j+1-copy and 3j-copy share column 3j: 1+1 = 2 (FORCED: top and")
print(f"  bottom digits of 4*(unit quiet cube)^... are both 1). x4 always overflows each")
print(f"  copy by one column -> the F0-clean gap is exactly consumed at j = M+2.")
print(f"  LEMMA Q view: n^3 is quiet; its adjacent-1 pairs sit INSIDE each 562^3 copy "
      f"at (pair-1,pair)+offset;")
print(f"  x4 = n^3 + 3*n^3 sums each copy with its own shift-by-1: internal adjacent-1")
print(f"  pairs collide (1+1=2) -> 2s at every offset+adjacent-1-pair column. Carry-free.")

# a13_q1.py — ROUTE 1 + LEMMA Q + the x+3x law (A-13).
# Validates: (i) LEMMA Q (quiet-x carry-free law), (ii) the carry automaton for 4x,
# (iii) route-1 base: 4*c^3 has a 2 for c in {562, 7489, 61933} + mechanism,
# (iv) primitives are not doubled copies, (v) the general x+3x census,
# (vi) the case-(b) cube sweep {n: n^3 has 2 & 4n^3 quiet} with structure classification.
import sys
sys.path.insert(0, "/home/z/breach-reports/A-13_work")
from a13_lib import digs, tdigit, quiet, first2, supp2, span, adj_ones, tri, lemmaQ_sum, automaton_quiet4

PY = "/home/z/.venv/bin/python3"

print("=== PART 1: LEMMA Q validation (all quiet x < 10^6) ===")
# For quiet x: 4x quiet <=> no adjacent 1s; AND the addition x+3x is carry-free
# (4x equals the digitwise sum d_q + d_{q-1}).
bad = 0
nq = 0
for x in range(10**6):
    if quiet(x):
        nq += 1
        if quiet(4*x) != (adj_ones(x) == []):
            bad += 1
        elif 4*x != lemmaQ_sum(x):
            bad += 10
print(f"quiet x < 10^6: {nq}, failures: {bad}  (LEMMA Q {'PASS' if bad == 0 else 'FAIL'})")

print("\n=== PART 2: carry automaton validation (ALL x < 10^6) ===")
bad = 0
for x in range(10**6):
    if automaton_quiet4(x) != quiet(4*x):
        bad += 1
        if bad < 5:
            print("MISMATCH at", x)
print(f"all x < 10^6: automaton == literal, failures: {bad}  ({'PASS' if bad == 0 else 'FAIL'})")

print("\n=== PART 3: ROUTE 1 base — the three F0 primitives under x4 ===")
for c in [562, 7489, 61933]:
    c3 = c**3
    assert quiet(c3), c
    A = adj_ones(c3)
    x4 = 4*c3
    f2 = first2(x4)
    s2 = supp2(x4)
    assert not quiet(x4)
    assert 4*c3 == lemmaQ_sum(c3)          # carry-free: mechanism is pure adjacent-1 collision
    assert s2 == A, (s2, A)                # 2s of 4c^3 sit exactly at adjacent-1 pairs of c^3
    assert f2 == A[0]
    print(f"c = {c}: c^3 = {c3} = {tri(c3)}_3  (span {span(c3)})")
    print(f"   adjacent-1 pairs of c^3 at columns {A}")
    print(f"   4c^3 = {x4} = {tri(x4)}_3  -> HAS 2; first 2 at column {f2}; supp2 = {s2}")
    # non-doubling check: no shift-product factorization c = c'*(3^j+1), j >= 1
    dbl = [j for j in range(1, span(c)+1) if c % (3**j + 1) == 0]
    print(f"   doubled-copy factors 3^j+1 | c (j>=1): {dbl if dbl else 'NONE — primitive confirmed'}")
    # first 2 of c itself (the non-quiet seed) for the record
    print(f"   first 2 of c at column {first2(c)}; c = {tri(c)}_3")

print("\n=== PART 4: the x+3x census — {x < 10^6: x has a 2, 4x quiet} ===")
cnt = 0
first30 = []
v2hist = {}
for x in range(1, 10**6):
    if not quiet(x) and quiet(4*x):
        cnt += 1
        if len(first30) < 30:
            first30.append(x)
        v = 0
        y = x
        while y % 2 == 0:
            v += 1
            y //= 2
        v2hist[v] = v2hist.get(v, 0) + 1
print(f"count: {cnt}   (the general-x law 'x has 2 => 4x has 2' is {'TRUE' if cnt == 0 else 'FALSE — the (b)-gap is real'})")
print(f"first 30: {first30}")
print(f"v2 histogram: {dict(sorted(v2hist.items()))}")
# Corollary check: in every member, the first 2 of x is immediately preceded by a 1
badc = 0
for x in first30 + [x for x in range(10**5, 10**6) if not quiet(x) and quiet(4*x)][:200]:
    d = digs(x)
    q = first2(x)
    if d[q-1] != 1:
        badc += 1
print(f"first-2-preceded-by-1 corollary violations: {badc}")

print("\n=== PART 5: case-(b) cube sweep — {n < 10^6: n^3 has a 2, 4n^3 quiet} ===")
def forest_shape(m):
    """Is m = 3^a * prod(3^{j_i}+1) with j_i >= 2 (a 'clean OP-forest unit', 3-free part)?"""
    while m % 3 == 0:
        m //= 3
    if m == 1:
        return True, []
    js = []
    j = 2
    while m > 1 and j <= 40:
        f = 3**j + 1
        if m % f == 0:
            m //= f
            js.append(j)
            j = 2  # allow repeats? (3^j+1)^2 | m possible in principle; restart scan
        else:
            j += 1
    return m == 1, js

members = []
for n in range(1, 10**6):
    n3 = n**3
    if (not quiet(n3)) and quiet(4*n3):
        members.append(n)
print(f"count: {len(members)}")
print(f"first 40: {members[:40]}")
badq = [n for n in members if not quiet(n)]
print(f"non-quiet among them (would-be L1 violators): {badq if badq else 'NONE'}")
shp_bad = [n for n in members if not (n % 4 == 0 and forest_shape(n // 4)[0])]
print(f"members NOT of the form 4*3^a*prod(3^j+1): {shp_bad if shp_bad else 'NONE — all are 4*forest'}")
# show the forest shapes of the first few
for n in members[:12]:
    ok, js = forest_shape(n // 4) if n % 4 == 0 else (False, [])
    print(f"   n = {n} = 4*{n//4}: quiet(n)={quiet(n)}, forest shape of n/4: ok={ok}, shifts={js}")

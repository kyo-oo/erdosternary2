# s1_members.py — ROUTE 1: first-2 window machine on ALL known non-quiet members.
# Members: F0 (kappa=1): 562, 7489, 61933, 1959572833924, 653190945016 (=562*(3^19+1))
#           F1 (kappa=4): 871070230939
# For each: membership, non-quietness, factorization, first2, seed constraint a_{p+1},
# full carry tree, absorption program, classification inherited vs primitive.
import sys
from sympy import factorint
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-04")
from ka04_lib import *

MEMBERS = [
    (562, 1), (7489, 1), (61933, 1), (1959572833924, 1), (653190945016, 1),
    (871070230939, 4),
]

print("=" * 78)
print("KA-04 ROUTE 1 — first-2 window machine on all known non-quiet members")
print("=" * 78)

# ---- sanity: factorizations & membership (verified twice: quiet vs quiet2) ----
for n, kap in MEMBERS:
    q_ok = quiet(kap * n**3) and quiet2(kap * n**3)
    nq = (not quiet(n)) and (not quiet2(n))
    print(f"n={n} kappa={kap}: in F{0 if kap==1 else 1}: {q_ok}  non-quiet: {nq}")
    print(f"   factors: {factorint(n)}")
    p = first2(n)
    assert first2_str(n) == p, "second-method first2 mismatch"
    print(f"   span(n)={span(n)} first2(n)={p} n mod 3 = {n % 3}  v3={0 if n%3 else 'strip'}")

print()
for n, kap in MEMBERS:
    p = first2(n)
    n0, w, A, B, C, D = window_parts(n, kap, p)
    assert window_check(n, kap, p), "binomial identity FAILED"
    aP1 = digit(A, p + 1)
    print("=" * 78)
    print(f"n = {n}  (kappa={kap})  p = first2 = {p}")
    print(f"  n0 = {n0} = {tri_str(n0)}_3  (quiet: {quiet(n0)})   w = {w}  (w mod 3 = {w%3})")
    print(f"  A = kappa*n0^3 = {A}   a_(p+1) = d_{p+1}(A) = {aP1}   [seed constraint: must be in {{1,2}}]")
    print(f"  seeds: B%3={B%3} (col {p+1}), C%3={C%3} (col {2*p+1}), D%3={D%3} (col {3*p})")
    out, car, aD = carry_tree(n, kap, p)
    dn3 = digits(kap * n**3)
    assert out[:len(dn3)] == dn3 and all(d == 0 for d in out[len(dn3):]), "carry tree digits != direct digits"
    assert all(d <= 1 for d in out), "SUM NOT QUIET"
    nz = [(i, c) for i, c in enumerate(car) if c != 0]
    # carry vector semantics: car[i] = carry OUT of column i (into column i+1)
    inj = [i for i, c in nz]
    print(f"  carry vector nonzero at columns (carry-out of col i): {[(i,c) for i,c in nz][:14]}")
    print(f"  #columns with carry != 0: {len(nz)}   max carry: {max(c for _,c in nz) if nz else 0}")
    # the seed columns and where the injected carry from col p+1 dies:
    after = [i for i, c in nz if i >= p + 1]
    print(f"  carry columns >= p+1: {after[:20]}{'...' if len(after)>20 else ''}")
    # window digits at the seed columns:
    print(f"  d_(p+1)(cube) = {out[p+1]}, carry out of p+1 = {car[p+1]}  [theorem: ALWAYS 1]")
    assert car[p + 1] == 1, "carry-injection theorem FAILED"
    # the four-block copy structure check: is kappa*n^3 a sum of 4 shifted copies of kappa*c^3?
    print(f"  cube digits [0..{min(3*p+3, len(out)-1)}]: {out[:3*p+4]}")

print()
print("=" * 78)
print("INHERITANCE TEST — the shift-product member vs its core (the doubling in action)")
print("=" * 78)
c, j = 562, 19
n = c * (3**j + 1)
assert n == 653190945016
kap = 1
c3 = kap * c**3
supp = [i for i, d in enumerate(digits(c3)) if d]
Dsup = max(supp) - min(supp)
print(f"core c = {c}: c^3 = {c3}, support diameter D = {Dsup}, max supp = {max(supp)}, span = {span(c3)}")
print(f"clean threshold claim (KA-02): j >= D+2 = {Dsup+2}; actual family member j = {j}")
n3 = kap * n**3
offs = [0, j + 1, 2 * j + 1, 3 * j]
print(f"n = c*(3^{j}+1) = {n}: n^3 span = {span(n3)}; predicted 4-copy span = {3*j + span(c3)}")
# verify digit identity: digits of n^3 at [0,D] equal digits of c^3, zeros above until j+1
dn3, dc3 = digits(n3), digits(c3)
ok1 = all(dn3[i] == dc3[i] for i in range(len(dc3)))
ok2 = all(d == 0 for d in dn3[len(dc3): j + 1])
print(f"copy-1 identity (n^3 digits [0,{len(dc3)-1}] == c^3 digits): {ok1}")
print(f"gap zeros (n^3 digits [{len(dc3)},{j}] == 0): {ok2}")
# copy 2: digits at [j+1, j+1+len(dc3)) == digits of c^3
ok3 = all(dn3[j + 1 + i] == dc3[i] for i in range(len(dc3)))
print(f"copy-2 identity (n^3 digits [{j+1},{j+len(dc3)}] == c^3 digits): {ok3}")
ok4 = all(dn3[2*j+1+i] == dc3[i] for i in range(len(dc3)))
ok5 = all(dn3[3*j+i] == dc3[i] for i in range(len(dc3)))
print(f"copy-3 identity: {ok4}   copy-4 identity: {ok5}")
# window program inheritance: compare window decompositions of n and c on columns [p+1, j+1)
pc, pn = first2(c), first2(n)
print(f"first2(c) = {pc} = first2(n) = {pn}: {pc == pn}")
n0c, wc, Ac, Bc, Cc, Dc = window_parts(c, kap, pc)
n0n, wn, An, Bn, Cn, Dn = window_parts(n, kap, pn)
print(f"prefix n0: c and n share n0 = {n0c}: {n0c == n0n}")
dAc, dAn = digits(Ac), digits(An)
print(f"A_c == A_n (same quiet prefix cube): {Ac == An}")
wmatch = all(digit(Bc, i) == digit(Bn, i) for i in range(j - pn))
print(f"B digits agree on [0, {j-pn}) (i.e. cube cols < {j+1}): {wmatch}")
# the actual inherited window digits: cube digits of n on [p+1, j+1) == cube digits of c on [p+1, j+1)
inh = all(dn3[i] == digits(c3)[i] for i in range(pn + 1, min(j + 1, len(dc3))))
print(f"n^3 digits on [p+1, j+1) == c^3 digits (verbatim absorption inheritance): {inh}")

print()
print("=" * 78)
print("PRIMITIVE SPECIMEN — 871070230939 (F1): the fresh absorption program")
print("=" * 78)
n, kap = 871070230939, 4
p = first2(n)
out, car, aD = carry_tree(n, kap, p)
n3 = kap * n**3
print(f"p = {p}, span(n) = {span(n)}, span(4n^3) = {span(n3)}")
supp = [i for i, d in enumerate(digits(n3)) if d]
print(f"support of 4n^3: min={min(supp)} max={max(supp)} diameter D={max(supp)-min(supp)} count={len(supp)}")
print(f"first2(n) = {p}; digits of n: {tri_str(n)}")
nz = [(i, c) for i, c in enumerate(car) if c]
print(f"carry-out vector (col: carry): {nz}")
print(f"cube digits: {out[:80]}")
# where does the injected carry chain from p+1 terminate?
seq = []
c0 = car[p + 1]
i = p + 1
while i < len(car) and car[i] != 0:
    seq.append(i)
    i += 1
print(f"carry chain starting at col p+1={p+1}: columns {seq} -> carry 0 at col {i}")
# distance from seed columns 2p+1, 3p:
print(f"seed columns: p+1={p+1}, 2p+1={2*p+1}, 3p={3*p}")
# is 4n^3 a shifted-copy sum of any smaller F1 member's cube? (primitive test)
found = []
for j in range(1, span(n3)):
    f = 3**j + 1
    if n % f == 0:
        found.append((j, n // f))
print(f"shift factors 3^j+1 dividing n: {found}  (empty => primitive at depth 1)")
print()
print("RECEIPTS: all assertions above are asserts in-code; any failure would have raised.")

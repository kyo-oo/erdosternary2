# t3_multishift.py — KA-05 Task 3: MULTI-SHIFT PRODUCTS.
#   n = c * prod(3^{j_i}+1):  n^3 = X * prod (3^{j_i}+1)^3
#     = X * sum over all 4^k offset-tuples (s_i in {0, j_i+1, 2j_i+1, 3j_i}) of 3^{sum s_i}.
#   NESTED GAP LAW (exact): j_1 >= M+1 and j_{i+1} >= M + 3*(j_1+...+j_i) + 1
#     ==> all 4^k offset-sums pairwise >= M-separated ==> 4^k disjoint copies of X ==> quiet.
#   Equivalently (critical-shift form): j_{i+1} >= J(level-i product), and
#     J(c*prod_{i<=k} (3^{j_i}+1)) = J(c) + 3*sum j_i  (clean steps only).
#   BOUNDARY (exact): j_{i+1} = M + 3*(j_1+...+j_i): unique overlapping pair, one column,
#     pre-carry digit 1 + a_0(X): fails (first2 = 3*j_{i+1}) iff a_0(X) = 1 (iff 3 !| c).
import sys
from itertools import product as iproduct
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-05")
from ka05_lib import (tri, from_tri, quiet, span, first2, offsets4,
                      carry_sim, superpose, core_info)

def offs_sums(js):
    return sorted(set(sum(cmb) for cmb in iproduct(*[offsets4(j) for j in js])))

def multishift(c, fam, js):
    X = c**3 if fam == "F0" else 4 * c**3
    M = span(X)
    Y = X
    for j in js:
        Y = Y * (3**j + 1)**3
    return X, M, Y

def check_clean(c, fam, js):
    """Nested law satisfied: assert quiet + exact 4^k-block superposition + span."""
    X, M, Y = multishift(c, fam, js)
    sums = offs_sums(js)
    assert len(sums) == 4**len(js), "offset-sums collided"
    gaps = [sums[i+1] - sums[i] for i in range(len(sums)-1)]
    assert min(gaps) >= M, "blocks not M-separated"
    assert quiet(Y), f"{fam} {c} {js}: expected quiet"
    exp = [0] * (3*sum(js) + M)
    for s in sums:
        for i, t in enumerate(tri(X)):
            if t:
                assert exp[s+i] == 0
                exp[s+i] = t
    assert tri(Y) == exp, "digit vector != superposition of 4^k copies"
    assert len(exp) == 3*sum(js) + M == span(Y)
    # second method: carry recurrence over all 4^k offsets
    ys, q = carry_sim(X, sums)
    assert from_tri(ys) == Y and q
    return Y, sums, min(gaps)

def check_boundary(c, fam, js):
    """Last shift at boundary j_k = M + 3*sum(previous): expect failure at 3*j_k
    iff a_0(X) = 1 (member cores with 3 !| c: always)."""
    X, M, Y = multishift(c, fam, js)
    jk = js[-1]
    assert jk == M + 3*sum(js[:-1]), "not a boundary configuration"
    a0 = tri(X)[0]
    if a0 == 1:
        assert not quiet(Y) and first2(Y) == 3*jk, (c, fam, js, first2(Y))
        return False, first2(Y)
    else:
        assert quiet(Y)
        return True, -1

print("T3 RECEIPTS")
# ---- (562, two shifts) to 300+ trits ----
c = 562
M = span(c**3)
j1 = 19   # = J(562) exactly
print(f"562: M = span(562^3) = {M}; level-1 shift j1 = {j1} = J(562); "
      f"level-2 exact threshold j2 = 3*{j1}+{M}+1 = {3*j1+M+1}")
Y, sums, mg = check_clean(c, "F0", [j1, 3*j1+M+1])
n2 = c * (3**j1 + 1) * (3**(3*j1+M+1) + 1)
assert n2**3 == Y
print(f"  (562, j1={j1}, j2={3*j1+M+1}): n^3 QUIET; {len(sums)} = 4^2 blocks; "
      f"min gap {mg} >= M = {M}; span(n^3) = {span(Y)} trits (>=200 required: OK); "
      f"n not quiet (first2(n) = {first2(n2)})")
for j2 in (3*j1+M+2, 3*j1+M+3):
    check_clean(c, "F0", [j1, j2])
print(f"  j2 = {3*j1+M+2}, {3*j1+M+3}: also quiet (guarantee)")
q, f2 = check_boundary(c, "F0", [j1, 3*j1+M])
print(f"  BOUNDARY j2 = 3*{j1}+{M} = {3*j1+M}: NOT quiet, first2 at column {f2} = 3*j2 "
      f"(single-collision prediction: 3*j_2 = {3*(3*j1+M)})")
# different level-1 shift
j1b = 25
check_clean(c, "F0", [j1b, 3*j1b+M+1])
q, f2 = check_boundary(c, "F0", [j1b, 3*j1b+M])
print(f"  (562, j1={j1b}): j2 = {3*j1b+M+1} quiet; boundary j2 = {3*j1b+M} fails at {f2} = 3*j2")

# ---- (562, three shifts): 64 blocks ----
js = [19, 3*19+M+1, 3*(19+3*19+M+1)+M+1]
Y3, sums3, mg3 = check_clean(c, "F0", js)
print(f"  (562, {js}): n^3 QUIET; {len(sums3)} = 4^3 blocks; min gap {mg3}; "
      f"span = {span(Y3)} trits")
j3b = js[-1] - 1
q, f2 = check_boundary(c, "F0", [19, 3*19+M+1, j3b])
print(f"  BOUNDARY j3 = {j3b}: NOT quiet, first2 at {f2} = 3*j3 = {3*j3b}")

# ---- F1 falsifier, two shifts ----
c1 = 871070230939
M1 = span(4*c1**3)
a = c1 * (3**78 + 1)
Yf, sumsf, mgf = check_clean(c1, "F1", [78, 3*78+M1+1])
print(f"  (871070230939 F1, [78, {3*78+M1+1}]): 4n^3 QUIET; {len(sumsf)} blocks; "
      f"min gap {mgf} >= M1 = {M1}; span = {span(Yf)} trits")
q, f2 = check_boundary(c1, "F1", [78, 3*78+M1])
print(f"  BOUNDARY j2 = {3*78+M1}: NOT quiet, first2 at {f2} = 3*j2 = {3*(3*78+M1)}")

# ---- tiny fully-explicit example (for the report) ----
Yt, st, _ = check_clean(1, "F0", [2, 8])
print(f"  (1 F0, [2,8]): 10*(3^8+1) = {1*(3**2+1)*(3**8+1)}: n^3 = 1000*(3^8+1)^3 quiet; "
      f"span = {span(Yt)}")
q, f2 = check_boundary(1, "F0", [2, 7])
print(f"  BOUNDARY (1 F0, [2,7]): NOT quiet, first2 at {f2} = 3*7 = 21")

# ---- random-X master stress for the nested law (arbitrary quiet X) ----
import random
rng = random.Random(11405)
n_ok = 0
for _ in range(1500):
    Mx = rng.choice([2, 4, 7, 11])
    digs = [0]*(Mx-1) + [1]
    for i in range(Mx-1):
        digs[i] = rng.choice([0, 1])
    X = from_tri(digs)
    j1 = Mx + 1 + rng.randrange(0, 4)
    js = [j1]
    for _ in range(3):
        js.append(3*sum(js) + Mx + 1 + rng.randrange(0, 3))
    Y = X
    for j in js:
        Y = Y * (3**j + 1)**3
    assert quiet(Y)
    sums = offs_sums(js)
    assert len(sums) == 4**len(js)
    assert min(sums[i+1]-sums[i] for i in range(len(sums)-1)) >= Mx
    n_ok += 1
print(f"  NESTED-LAW STRESS: {n_ok} random quiet X (span 2..11) x 4 nested shifts: "
      f"all quiet with 4^k distinct M-separated sums. PASS")
print("T3: ALL PASS")

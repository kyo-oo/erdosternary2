# t2_product.py — KA-05 Task 2: the PRODUCT LAW and the EXACT threshold.
#
# For an F-member c with defining quiet cube X (X = c^3 for F0, X = 4c^3 for F1), span M:
#   (c*(3^j+1))^3 = X * (3^j+1)^3 = X + 3^(j+1)X + 3^(2j+1)X + 3^(3j)X
#   = four copies of trits(X) at offsets 0, j+1, 2j+1, 3j.
#
# LAW (proved in report sec.3, machine-asserted here):
#   (i)   j >= M+1  ==> blocks pairwise disjoint ==> NO carries ==> quiet (span 3j+M).
#   (ii)  j = M     ==> blocks 3,4 overlap in exactly ONE column, 3M, pre-carry digit
#                       a_{M-1}+a_0 = 1+a_0: quiet  <=>  a_0 = 0  ( <=> 3 | c );
#                       if a_0 = 1 the trit 2 sits at column 3M exactly.
#   (iii) j <= M-1  ==> overlapping regime: full carry recurrence governs; no uniform law.
#   CRITICAL SHIFT: J(c) = span(X_0)+1 where X_0 = defining cube of c/3^v3(c):
#       all j >= J(c) are members; j = J(c)-1 ALWAYS fails for member cores
#       (stripped cores are = 1 mod 3, hence a_0(X_0)=1), failing column 3*(M0+s).
#   ADDITIVITY: for j >= J(c): J(c*(3^j+1)) = 3j + J(c).
#
# Scans: EVERY j in 1..M+10 for all 5 brief F0 non-quiet cores, the F1 falsifier,
# plus toy cores (incl. 3-divisible ones exercising the strip recursion).
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-05")
from ka05_lib import (tri, from_tri, quiet, span, first2, v3, offsets4,
                      carry_sim, carry_trace, core_info)

F0_CORES = [1, 3, 9, 27, 10, 562, 7489, 61933, 653190945016, 1959572833924]
F1_CORES = [1, 4, 28, 82, 8752, 871070230939]

def scan_core(c, fam, extra=10):
    info = core_info(c, fam)
    X, M, J = info["X"], info["M"], info["J"]
    assert quiet(X), f"precondition violated: {fam}-core {c} has non-quiet defining cube"
    assert info["a0"] == 1, f"member core {c} stripped {info['c0']} not == 1 mod 3?"
    assert info["c0"] % 3 == 1
    n_pairs = 0
    qset = {}
    for j in range(1, M + extra + 1):
        Y = X * (3**j + 1)**3
        q = quiet(Y)
        f2 = -1 if q else first2(Y)
        ys, qsim = carry_sim(X, offsets4(j))          # digit-level second method
        assert from_tri(ys) == Y, (c, fam, j)         # EXACT digit reconstruction
        assert qsim == q, (c, fam, j)                  # quietness agreement
        qset[j] = (q, f2)
        n_pairs += 1
    # (i) guarantee
    for j in range(J, M + extra + 1):
        assert qset[j][0], f"LAW(i) violated: {fam} {c} j={j} (J={J})"
    # (ii/iii) boundary: j = J-1 always fails at column 3*(M0+s)
    assert not qset[J-1][0] and qset[J-1][1] == info["bcol"], \
        f"boundary violated: {fam} {c} j={J-1}: {qset[J-1]} expected fail@{info['bcol']}"
    # disjointness structure receipt at a clean j: exact superposition
    jj = M + extra
    ds = tri(X * (3**jj + 1)**3)
    exp = [0] * (3*jj + M)
    for o in offsets4(jj):
        for i, t in enumerate(tri(X)):
            if t:
                exp[o + i] = t
    assert ds == exp and len(ds) == 3*jj + M
    quiet_js = sorted(j for j in qset if qset[j][0])
    below = [j for j in quiet_js if j < J]
    return info, qset, quiet_js, below, n_pairs

total_pairs = 0
print("T2 RECEIPTS — per-core scans (j = 1 .. M+10 each)")
print(f"{'fam':3} {'c':>15} {'v3':>2} {'M0':>3} {'M=span':>6} {'J=M0+1':>6} {'bcol':>5}"
      f" {'#j':>4} {'#quiet':>6} {'quietj<J (collisions)':>28}")
for fam, cores in (("F0", F0_CORES), ("F1", F1_CORES)):
    for c in cores:
        info, qset, quiet_js, below, npairs = scan_core(c, fam)
        total_pairs += npairs
        print(f"{fam:3} {c:>15} {info['s']:>2} {info['M0']:>3} {info['M']:>6} {info['J']:>6}"
              f" {info['bcol']:>5} {len(qset):>4} {len(quiet_js):>6} {str(below):>28}")
        assert all(qset[j][0] for j in quiet_js)

print(f"\n  total (core,j) pairs scanned with exact carry-sim reconstruction: {total_pairs}")

# ---- ADDITIVITY receipts: J(c*(3^j+1)) = 3j + J(c) for j >= J(c) ----
print("\nADDITIVITY J(c*(3^j+1)) = 3j + J(c) for clean steps j >= J(c):")
add_checks = [
    ("F0", 1, 2), ("F0", 10, 8), ("F0", 562, 19), ("F0", 562, 20), ("F0", 562, 25),
    ("F1", 1, 3), ("F1", 1, 4), ("F1", 4, 7), ("F1", 28, 12),
    ("F1", 871070230939, 78),
]
for fam, c, j in add_checks:
    Jc = core_info(c, fam)["J"]
    assert j >= Jc, (c, j, Jc)
    child = c * (3**j + 1)
    Ji = core_info(child, fam)
    assert quiet(Ji["X"])
    assert Ji["J"] == 3*j + Jc, (c, j, Jc, Ji["J"])
    print(f"  {fam} {c} --j={j}--> {child}: J {Jc} -> {Ji['J']} == 3*{j}+{Jc}  OK")
# collision child: 4 = 1*(3^1+1) at j=1 < J_F1(1)=3: NOT clean; J(4)=7 != 3*1+3
assert core_info(4, "F1")["J"] == 7 and core_info(1, "F1")["J"] == 3
print("  collision child F1: 4 = 1*(3^1+1), j=1 < J(1)=3: J(4)=7 != 3*1+3 (non-additive, as expected)")

# ---- brief-consistency receipts ----
print("\nBRIEF-CONSISTENCY:")
n1 = 562 * (3**19 + 1); n2 = 562 * (3**20 + 1)
assert n1 == 653190945016 and n2 == 1959572833924
assert quiet(n1**3) and quiet(n2**3)          # the two brief F0 members
assert not quiet(562 * (3**18 + 1) ** 3)       # j = M = 18 fails (3 !| 562)
i562 = core_info(562, "F0")
print(f"  562: M = span(562^3) = {i562['M']}; j = M+1 = {i562['M']+1} IS a member "
      f"(= brief's 653190945016); j = M = {i562['M']} FAILS "
      f"(first2 at column {i562['bcol']} = 3M) => brief's 'j >= M+2' is conservative by 1 for F0.")
F1c = 871070230939
iF = core_info(F1c, "F1")
print(f"  871070230939: span(c^3) = {span(F1c**3)}, span(4c^3) = {iF['M']}, J = {iF['J']}; "
      f"brief's 'clean family j >= 78' == span(4c^3)+1 = {iF['M']+1} == span(c^3)+2 = {span(F1c**3)+2}.")
assert iF["J"] == 78 == span(F1c**3) + 2 == span(4*F1c**3) + 1

# ---- overlap-regime carry traces (receipts for sec.3 of the report) ----
print("\nOVERLAP-REGIME CARRY TRACES (columns with d_t>=2 or carry):")
for (fam, c, j, note) in (("F0", 562, 18, "j = M = 18: single collision at 3M = 54"),
                          ("F0", 562, 17, "j = M-1: multi-collision chain"),
                          ("F1", 1, 1, "X=4, j=1: carry ABSORPTION (256 = 100111_3 quiet)")):
    X = c**3 if fam == "F0" else 4*c**3
    rows = carry_trace(X, offsets4(j))
    Y = X * (3**j + 1)**3
    print(f"  {fam} c={c} j={j} ({note}): Y quiet? {quiet(Y)}; "
          f"interesting columns (t,d_t,k_in,y_t,k_out): {rows[:8]}")

# random-X master-theorem stress (theorem holds for ANY quiet X, not just cubes):
import random
rng = random.Random(9705)
n_rand = 0; n_fail_at_boundary_a0 = 0; n_ok_at_boundary = 0
for trial in range(4000):
    M = rng.choice([2, 5, 9, 14, 20])
    digs = [0]*(M-1) + [1]
    for i in range(M-1):
        digs[i] = rng.choice([0, 1])
    X = from_tri(digs)
    j = M + 1 + rng.randrange(0, 5)
    assert quiet(X * (3**j + 1)**3)          # (i) for arbitrary quiet X
    n_rand += 1
    # boundary j = M: quiet <=> a_0 = 0; failure column exactly 3M
    Y = X * (3**M + 1)**3
    if digs[0] == 0:
        assert quiet(Y); n_ok_at_boundary += 1
    else:
        assert not quiet(Y) and first2(Y) == 3*M; n_fail_at_boundary_a0 += 1
print(f"\nMASTER-THEOREM STRESS on arbitrary quiet X: {n_rand} random X "
      f"(spans 2..20): j>=M+1 all quiet; boundary j=M: {n_ok_at_boundary} quiet (a0=0), "
      f"{n_fail_at_boundary_a0} fail with first2 = 3M exactly (a0=1). ALL PASS")
print("T2: ALL PASS")

# kg04_t2_tree.py — TASK 2 (deep part): the ground-necessity experiment fired at the FULL
# survivor trees S_sigma_22 (sigma=1: 4r^3 quiet mod 3^22; sigma=0: r^3 quiet mod 3^22),
# |S| = 3*2^20 = 3,145,728 each.  For EVERY survivor r with first2(r)=p <= t-2:
#   (B-check)   a_{p+1} = d_{p+1}(mult*n0^3) in {1,2}        [necessity of signature (B)]
#   (exact law) d_{p+1}(mult*r^3) == (a_{p+1} + 2) mod 3      [zero carry into p+1]
#   (low digits) d_i(mult*r^3) == d_i(A) for i <= p           [Lemma 1]
#   (containment) does A have 2s ABOVE the window (2p+1, t-1]? [KC-04 (D) containment test]
#                 does A have 2s INSIDE [p+2, 2p]?             [task's refined (D) test]
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-04")
from kg04_lib import first2, tdig, quiet

T = 22
t0 = time.time()

def grow(mult, tmax):
    S = [1]
    for t in range(1, tmax):
        p3 = 3 ** t
        new = []
        ap = new.append
        for r in S:
            v = mult * r * r * r
            if (v // p3) % 3 <= 1:
                ap(r); ap(r + p3); ap(r + 2 * p3)
        S = new
    return S

for mult, name in ((4, "S1 (F1 face, 4r^3)"), (1, "S0 (F0 face, r^3)")):
    S = grow(mult, T)
    law = len(S)
    print(f"=== tree {name}: |S_{T}| = {law} (law 3*2^20 = {3*2**20}) ===")
    assert law == 3 * 2 ** (T - 2)
    nq = 0          # non-quiet survivors (first2 defined) with p <= T-2
    quiet_slice = 0
    skipped = 0
    viol_B = viol_law = viol_low = 0
    max2_gt_window = 0      # survivors with an A-2 in (2p+1, T-1]  (containment violation)
    max2_in_window = 0      # survivors with an A-2 in [p+2, 2p]   (window absorption)
    max2_none = 0           # survivors with A fully quiet
    a_p1_hist = {0: 0, 1: 0, 2: 0}
    examples = []
    for r in S:
        p = first2(r)
        if p is None or p >= T - 1:
            quiet_slice += 1
            continue
        nq += 1
        n0 = r % 3 ** p
        A = mult * n0 ** 3
        cube = mult * r ** 3
        a_p1 = tdig(A, p + 1)
        a_p1_hist[a_p1] += 1
        if a_p1 == 0:
            viol_B += 1
        if tdig(cube, p + 1) != (a_p1 + 2) % 3:
            viol_law += 1
        if any(tdig(cube, i) != tdig(A, i) for i in range(p + 1)):
            viol_low += 1
        # A's 2s by zone (only columns <= T-1 are forced-absorbed in r's cube)
        a2 = [x for x in range(min(3 * p + 2, T)) if tdig(A, x) == 2]
        hi = [x for x in a2 if x > 2 * p + 1]
        win = [x for x in a2 if p + 2 <= x <= 2 * p]
        if not a2:
            max2_none += 1
        if hi:
            max2_gt_window += 1
            if len(examples) < 5:
                examples.append((r, p, hi))
        if win:
            max2_in_window += 1
    print(f"non-quiet survivors with p <= {T-2}: {nq}; quiet/late-2 slice: {quiet_slice}")
    print(f"  a_p1 distribution: {{0: {a_p1_hist[0]}, 1: {a_p1_hist[1]}, 2: {a_p1_hist[2]}}}"
          f"   -> (B) violations (a_p1 = 0 among ALIVE): {viol_B}")
    print(f"  exact seed-law violations d_(p+1)(cube)=(a_p1+2)%3: {viol_law}")
    print(f"  low-digit equality violations (Lemma 1): {viol_low}")
    print(f"  A fully quiet: {max2_none}; A-2s inside window [p+2,2p] (absorbed): {max2_in_window};"
          f" A-2s ABOVE window (2p+1,{T-1}] (absorbed, containment VIOLATED): {max2_gt_window}")
    for r, p, hi in examples:
        print(f"     containment-violation survivor: r={r} (mod 3^{T}) p={p} A-2s at {hi}")
    assert viol_B == 0 and viol_law == 0 and viol_low == 0
    print(f"  elapsed {time.time()-t0:.0f}s")

print("ALL CHECKS: PASS")

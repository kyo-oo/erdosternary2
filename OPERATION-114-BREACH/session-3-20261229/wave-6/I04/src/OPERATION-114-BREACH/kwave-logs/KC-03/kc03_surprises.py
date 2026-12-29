# KC-03 Task 2/5 surprises + section-5 self-counterexample search:
#  (a) extended sweep j = M+6 .. M+15 (quiet-cube law continues?)
#  (b) seam law at j = T-2 = M-1: forced 2 at column 2j+1 = 2M-1 (derived: block2/block3
#      overlap; top(c^3)=1 meets units(c^3)=1). Also block3/block4 seam at 3M-3, 3M-2.
#  (c) two-shift small products: ALL pairs 0 <= j1 <= j2 <= M: any quiet cube? (depth-2
#      collision enumeration — expect NONE)
#  (d) three-shift small products: all triples j1<=j2<=j3 <= M (bounded): any quiet cube?
#  (e) carry-run length of the seed absorption (window-machine signature datum)
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-03')
from kc03_lib import *
from itertools import combinations_with_replacement

def carry_run(c, mult=1):
    """Columns touched by the carry chain ignited at p+1 (seed 2 + a_{p+1})."""
    tgt = mult * c ** 3
    p = first2(c)
    n0 = c % (3 ** p); w = c // (3 ** p)
    ad = digits_agree(mult * n0 ** 3)
    bd = digits_agree(mult * n0 ** 2 * w)          # B's digits start at column p+1
    cd = digits_agree(mult * n0 * w ** 2)          # C's digits start at column 2p+1
    dd = digits_agree(mult * w ** 3)              # D's digits start at column 3p
    tds = digits_agree(tgt)
    i, carry, touched = p + 1, 0, 0
    while i < span(tgt) + 1:
        a = ad[i] if i < len(ad) else 0
        b = bd[i - (p + 1)] if 0 <= i - (p + 1) < len(bd) else 0
        t3 = cd[i - (2 * p + 1)] if 0 <= i - (2 * p + 1) < len(cd) else 0
        t4 = dd[i - 3 * p] if 0 <= i - 3 * p < len(dd) else 0
        s = a + b + t3 + t4 + carry
        assert s % 3 == tds[i], f"carry model mismatch col {i} core {c}"
        carry = s // 3
        if carry == 0:
            break
        touched += 1
        i += 1
    return p, touched, i  # carry dies after column i (touched columns p+1..i)

for c in [7489, 61933]:
    c3 = c ** 3
    M = span(c3); T = M + 1
    print("=" * 78)
    print(f"SURPRISE HUNT for c = {c}  (M = {M}, T = {T})")
    print("=" * 78)
    # (a) extended sweep
    extra = [j for j in range(M + 6, M + 16) if quiet((c * (3 ** j + 1)) ** 3)]
    print(f"(a) j = M+6..M+15 quiet-cube set: {extra}  "
          f"(all of them: {'YES — law continues' if extra == list(range(M+6, M+16)) else 'NO?!'})")
    # (b) seam law at j = M-1
    j = M - 1
    nd = digits_agree((c * (3 ** j + 1)) ** 3)
    twos = [i for i, d in enumerate(nd) if d == 2]
    d1 = digits_agree(c3)[1] if M > 1 else None
    dM2 = digits_agree(c3)[M - 2]
    print(f"(b) j = T-2 = {j}: 2-positions = {twos}; derived seams: forced 2 at 2j+1 = {2*j+1} "
          f"(block2/block3), possible 2s at 3j = {3*j} (needs d_(M-2)={dM2} == 1) and "
          f"3j+1 = {3*j+1} (needs d_1 = {d1} == 1)")
    print(f"    forced seam at 2j+1 present: {2*j+1 in twos}   "
          f"extra 2s beyond seams: {[t for t in twos if t not in (2*j+1, 3*j, 3*j+1)]}")
    # (e) carry run
    p, touched, dies = carry_run(c)
    print(f"(e) seed carry chain: p = {p}, carry alive through columns p+1..{dies} "
          f"(run length {dies - p} columns past seed), dies at column {dies + 1}")
    # (c) two-shift small products
    hits2 = []
    for j1, j2 in combinations_with_replacement(range(0, M + 1), 2):
        n = c * (3 ** j1 + 1) * (3 ** j2 + 1)
        if quiet(n ** 3):
            hits2.append((j1, j2))
    print(f"(c) two-shift small products (0<=j1<=j2<={M}): {(M+1)*(M+2)//2} pairs, "
          f"quiet-cube hits: {hits2 if hits2 else 'NONE (no depth-2 small-shift collisions)'}")
    # (d) three-shift small products (cap j <= M)
    hits3 = []
    cnt = 0
    for j1, j2, j3 in combinations_with_replacement(range(0, M + 1), 3):
        cnt += 1
        n = c * (3 ** j1 + 1) * (3 ** j2 + 1) * (3 ** j3 + 1)
        if quiet(n ** 3):
            hits3.append((j1, j2, j3))
    print(f"(d) three-shift small products (j <= {M}): {cnt} triples, quiet-cube hits: "
          f"{hits3 if hits3 else 'NONE (no depth-3 small-shift collisions)'}")
    # power-of-2 sanity over ALL products swept in (c): odd part always >= c
    ok_p2 = True
    for j1, j2 in combinations_with_replacement(range(0, M + 1), 2):
        n = c * (3 ** j1 + 1) * (3 ** j2 + 1)
        m = n
        while m % 2 == 0:
            m //= 2
        if m % c != 0 or m == 1:
            ok_p2 = False
    print(f"(f) all two-shift products: odd part divisible by odd prime c = {c}: {ok_p2} "
          f"(trivial: c | n, c odd)")
    print()

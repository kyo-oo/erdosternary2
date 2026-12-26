# KC-03 Task 1: core anatomy — factor, ternary digits, first2, span, cube span M,
# cube quiet (twice), threshold T=M+1, four-copy law at j=T-1 (exactly one 2 at col 3M).
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-03')
from kc03_lib import *

CORES = [7489, 61933]
REF = 562  # KC-02's core, for the comparison table (facts re-derived, brief cross-check)

def anatomy(c, tag):
    print("=" * 78)
    print(f"CORE c = {c}  [{tag}]")
    print("=" * 78)
    f = factor_twice(c)
    print(f"factorization (sympy + independent trial division, AGREE): {c} = " +
          " * ".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in sorted(f.items())))
    prime = is_prime_twice(c)
    print(f"prime (two methods): {prime}")
    v2 = 0; m = c
    while m % 2 == 0: v2 += 1; m //= 2
    print(f"v2(c) = {v2}, v3(c) = {0 if c % 3 else '>=1'}  (3-free: {c % 3 != 0})")
    print(f"c mod 3 = {c % 3}   c mod 9 = {c % 9}")
    ds = digits_agree(c)
    p2 = first2(c)
    print(f"ternary (big-endian): {str3(c)}")
    print(f"span(c) = {len(ds)}, first2(c) = {p2}  (digit 2 at column {p2}), #2s = {count2s(c)}")
    assert ds[p2] == 2 and all(d <= 1 for i, d in enumerate(ds) if i < p2)
    print(f"non-quiet (is an F0 falsifier base): {not quiet(c)}")
    # cube
    c2 = c * c
    c3 = c2 * c
    c3b = c ** 3
    assert c3 == c3b, "cube computed two ways disagree"
    print(f"c^3 = {c3}  (computed as (c*c)*c and pow(c,3): AGREE)")
    print(f"c^3 quiet (BOTH digit extractors): {quiet(c3)}")
    M = span(c3)
    print(f"M = span(c^3) = {M}   => threshold T = M+1 = {M+1}")
    cd = digits_agree(c3)
    print(f"c^3 ternary (big-endian, {M} trits): {str3(c3)}")
    print(f"c^3 digit stats: ones={cd.count(1)}, zeros={cd.count(0)}, twos={cd.count(2)}")
    print(f"c^3 units digit = {cd[0]}, top digit = {cd[-1]}")
    # four-copy law at j = M = T-1: exactly one 2 at column 3M
    j = M
    n = c * (3 ** j + 1)
    n3 = n ** 3
    n3_alt = c3 * (3 ** j + 1) ** 3
    assert n3 == n3_alt, "j=T-1 cube two ways disagree"
    nd = digits_agree(n3)
    twos = [i for i, d in enumerate(nd) if d == 2]
    print(f"\nfour-copy law at j = T-1 = M = {j}:")
    print(f"  n = c*(3^{j}+1) = {n}")
    print(f"  n^3 quiet? {quiet(n3)}   #2s in n^3 = {len(twos)}   2-positions = {twos}")
    print(f"  EXPECTED: exactly one 2 at column 3M = {3*M}: {'VERIFIED' if twos == [3*M] else 'FAIL'}")
    # structural identity of the sum (algebraic four-copy decomposition)
    lhs = c3 + 3 * c3 * 3 ** M + 3 * c3 * 3 ** (2 * M) + c3 * 3 ** (3 * M)
    print(f"  n^3 == c^3 + 3c^3*3^M + 3c^3*3^(2M) + c^3*3^(3M): {lhs == n3}")
    # block identities at clean j = M+1 = T
    j = M + 1
    n = c * (3 ** j + 1)
    ident, b1, b2, b3, b4 = blockcopy_check(n, c3, j, M)
    print(f"\nfour-copy BLOCK identities at clean j = T = {j}:")
    print(f"  n^3 == c^3*(3^j+1)^3            : {ident}")
    print(f"  block1 [0,M-1]   = c^3 digits   : {b1}")
    print(f"  block2 [j+1,j+M] = c^3 digits   : {b2}")
    print(f"  block3 [2j+1,2j+M] = c^3 digits: {b3}")
    print(f"  block4 [3j,3j+M-1] = c^3 digits : {b4}")
    print(f"  n^3 quiet: {quiet(n**3)}  span(n^3) = {span(n**3)} (M1 = 4(M+1)-1 = {4*(M+1)-1})")
    ok = (ident and b1 and b2 and b3 and b4 and quiet(n ** 3) and twos == [3 * M])
    print(f"  ALL TASK-1 CHECKS: {'PASS' if ok else 'FAIL'}")
    return dict(c=c, f=f, prime=prime, M=M, T=M + 1, p2=p2, s=len(ds))

res = {}
for c in CORES:
    res[c] = anatomy(c, "KC-03 target")
print()
anatomy(REF, "KC-02 reference, cross-check vs brief M=18 T=19")

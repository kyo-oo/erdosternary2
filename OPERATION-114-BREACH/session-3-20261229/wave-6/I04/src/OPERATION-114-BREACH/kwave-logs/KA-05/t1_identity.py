# t1_identity.py — KA-05 Task 1: the base identity and its carry-freeness.
#   (3^j+1)^3 = 3^(3j) + 3^(2j+1) + 3^(j+1) + 1
# Machine verification j = 1..100, TWO methods:
#   (a) big-integer equality of both sides (direct expansion);
#   (b) digit-vector: trits of (3^j+1)^3 are exactly the indicator of {0, j+1, 2j+1, 3j}
#       (single trit 1 at each of the four positions, 0 elsewhere) for j >= 2,
#       plus reconstruction from those positions.
# j = 1 is the unique degenerate shift: 2j+1 = 3j = 3 (offsets collide -> 64 = 2101_3).
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-05")
from ka05_lib import tri, from_tri, offsets4, span

n_identity = 0
n_clean = 0
n_degenerate = 0
for j in range(1, 101):
    lhs = (3**j + 1)**3
    rhs = 3**(3*j) + 3**(2*j+1) + 3**(j+1) + 1
    assert lhs == rhs, (j, lhs, rhs)              # method (a): direct expansion
    n_identity += 1
    offs = offsets4(j)
    ds = tri(lhs)                                 # method (b): digit vector
    if j >= 2:
        assert span(lhs) == 3*j + 1
        expect = [0] * (3*j + 1)
        for o in offs:
            expect[o] = 1                          # single trit 1 at each offset
        assert ds == expect, (j, ds, expect)       # exact digit match
        assert from_tri(expect) == lhs              # reconstruction from blocks
        assert 0 < j+1 < 2*j+1 < 3*j                # positions strictly ordered iff j>=2
        n_clean += 1
    else:
        assert lhs == 64 and ds == [1, 0, 1, 2]     # 64 = 2*27+9+1 = 2101_3
        assert offsets4(1) == (0, 2, 3, 3)           # 2j+1 = 3j = 3: offset collision
        n_degenerate += 1

print(f"T1 RECEIPTS")
print(f"  identity (3^j+1)^3 = 3^(3j)+3^(2j+1)+3^(j+1)+1 checked for j=1..100 : {n_identity}/100 PASS")
print(f"  four single-trit blocks at {('{0,j+1,2j+1,3j}')} (span 3j+1, no carries) : {n_clean}/99 PASS (j>=2)")
print(f"  degenerate shift j=1 (2j+1=3j=3, block coefficient 2 at column 3): {n_degenerate}/1 documented (64=2101_3)")
# Second-method spot re-derivation via binomial expansion in integers:
for j in (1, 2, 17, 100):
    x = 3**j
    assert (1 + x)**3 == 1 + 3*x + 3*x*x + x*x*x == 1 + 3**(j+1) + 3**(2*j+1) + 3**(3*j)
print("  binomial re-expansion (1+x)^3 with x=3^j spot-checked at j in {1,2,17,100}: PASS")
print("T1: ALL PASS")

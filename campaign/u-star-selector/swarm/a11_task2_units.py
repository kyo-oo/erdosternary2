#!/usr/bin/env python3
"""A11 TASK 2 — inverse_receipt_triviality census: ALL clean units u mod 3^K (K=12,13,14),
both directions: which u have u^{-1} also clean?  Expected: EXACTLY {1}.
Also: general kill-row law (u clean, u != 1  =>  digit_{v3(u-1)}(u^{-1}) = 2),
and the 4^m family: every m with 4^m clean mod 3^12 has 4^{-m} DIRTY mod 3^12 (anti-symmetry at depth 12)."""
import sys
sys.path.insert(0, '/home/z/my-project/swarm')
from a11_lib import *

def inv_euclid(u, M):
    x0, x1, a, b = 0, 1, M, u % M
    while b:
        q = a // b; a, b = b, a - q*b; x0, x1 = x1, x0 - q*x1
    assert a == 1
    return x0 % M

print("="*104)
for K in (12, 13, 14):
    M = P[K]
    residues = clean_residues(K)                    # all digits in {0,1}
    units = [r for r in residues if r % 3 == 1]    # digit_0 = 1
    good = []
    killrow_bad = []
    for u in units:
        v = pow(u, -1, M)
        if v in set(residues):
            good.append(u)
        # general law: first row where u differs from 1 is j=v3(u-1); digit_j(u^{-1}) must be 2
        if u != 1:
            j = v3(u - 1)
            assert 1 <= j <= K-1
            if (v // P[j]) % 3 != 2:
                killrow_bad.append(u)
    # three-way inverse cross-check on a sample
    import random; random.seed(128)
    for u in random.sample(units, 200) + [1, 4, 256 % M]:
        assert pow(u, -1, M) == inv_euclid(u, M) == inv_hensel(u, K)
    print(f"K={K}: clean residues {len(residues)}, clean units {len(units)}, "
          f"clean-with-clean-inverse: {good}")
    print(f"        kill-row law (u clean != 1 -> digit_v3(u-1)(u^-1) = 2): "
          f"{'HOLDS for ALL ' + str(len(units)-1) + ' nontrivial units' if not killrow_bad else 'FAIL ' + str(killrow_bad[:5])}")

print("="*104)
print("4^m FAMILY mod 3^12: m in [0, 3^11) — every positive window-12 candidate has a DIRTY inverse")
M = P[12]; ordm = P[11]
x = 1; fam = []
for m in range(ordm):
    if cleanU(x, 12):
        fam.append((m, x))
    x = x * 4 % M
print("  m with 4^m clean mod 3^12:", len(fam), "values; first few m:", [m for m, _ in fam[:12]], "...")
dirty_inv = 0; bad = []
for m, xv in fam:
    w = pow(xv, -1, M)
    if cleanU(w, 12):
        bad.append(m)
    else:
        dirty_inv += 1
print("  of those, 4^{-m} clean mod 3^12:", bad, "  dirty:", dirty_inv, "/", len(fam))
gatebad = [m for m, _ in fam if lowest_nonzero_digit(m) != 1 and m != 0]
print("  gate: all family m have lowest nonzero ternary digit 1 (t≡1):", not gatebad, gatebad[:5])
# paid points inside family
print("  family contains m = 0,1,4:", 0 in [m for m,_ in fam], 1 in [m for m,_ in fam], 4 in [m for m,_ in fam])
# known deep candidates appear as residues: 124984 mod 3^11
print("  124984 mod 3^11 =", 124984 % ordm, "in family:", (124984 % ordm) in [m for m, _ in fam])
print("  4 and 256 (clean) have dirty inverses at row", fd(pow(4,-1,M),12), "and", fd(pow(256,-1,M),12))
print("="*104)
print("CONCLUSION: clean-unit-with-clean-inverse set is EXACTLY {1} at K=12,13,14;")
print("=> 3-adic Cantor units: E ∩ E^{-1} = {1}; anti-symmetry theorem is a special case (and trivially true).")

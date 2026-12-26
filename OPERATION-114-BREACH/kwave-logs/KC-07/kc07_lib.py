# KC-07 lib: global collision x power-of-2 table
# Definitions (frozen per K-WAVE brief):
#   quiet(X) := all ternary digits of X in {0,1}
#   F0 := {n>=1 : n^3 quiet};  F1 := {n>=1 : 4n^3 quiet}
#   shift factor for j: 3^j+1;  product n = c * prod(3^{j_i}+1)

POW3 = [3**k for k in range(0, 400)]

def digitsA(X):
    """Method A: ternary digits, little-endian, via divmod chain. Empty list for X=0."""
    ds = []
    while X:
        X, r = divmod(X, 3)
        ds.append(r)
    return ds

def reconstruct(ds):
    v = 0
    for p in range(len(ds)-1, -1, -1):
        v = v*3 + ds[p]
    return v

def quietA(X):
    return all(d <= 1 for d in digitsA(X))

def quietA_ds(ds):
    return all(d <= 1 for d in ds)

def span(X):
    return len(digitsA(X))

def first2(X):
    """position of first (lowest) ternary digit 2, or -1"""
    for p, d in enumerate(digitsA(X)):
        if d == 2:
            return p
    return -1

def count2(X):
    return sum(1 for d in digitsA(X) if d == 2)

def is_pow2_bitand(n):
    return n >= 1 and (n & (n - 1)) == 0

def is_pow2_divide(n):
    """second method: divide out all factors of 2"""
    if n < 1:
        return False
    m = n
    while m % 2 == 0:
        m //= 2
    return m == 1

def v2(n):
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v

def digitsB_cube(n, L, face4=False):
    """Method B (independent): digits 0..L-1 of n^3 (face4=False) or 4*n^3 (face4=True),
    each digit p recomputed from scratch: ((n mod 3^(p+1))^3 [*4]) mod 3^(p+1), digit p.
    Fresh modular arithmetic per position; no shared sequential state with method A."""
    ds = []
    for p in range(L):
        m = POW3[p+1]
        r = n % m
        v = r*r*r % m
        if face4:
            v = (4*v) % m
        ds.append((v // POW3[p]) % 3)
    return ds

def digitsB_plain(X, L):
    """Method B for a plain number X (used for the 4^m ladder): digit p of X via X mod 3^(p+1)."""
    return [((X % POW3[p+1]) // POW3[p]) % 3 for p in range(L)]

def F0_member(n):
    return quietA(n*n*n)

def F1_member(n):
    return quietA(4*n*n*n)

# ---------------- cores (the KC-07 charter list: 39 values) ----------------
def core_list():
    cores = []
    # non-quiet cores (machine-verified, KA-02/06/07)
    cores.append(("C562", 562, "NQ"))
    cores.append(("C7489", 7489, "NQ"))
    cores.append(("C61933", 61933, "NQ"))
    cores.append(("C871", 871070230939, "NQ"))
    # quiet family 1^t (ternary repunit, t ones): (3^t-1)/2, t=1..20
    for t in range(1, 21):
        cores.append((f"R{t}", (3**t - 1)//2, "R"))
    # quiet family 10^t1 (ternary 1,0^t,1): 3^(t+1)+1, t=2..15
    for t in range(2, 16):
        cores.append((f"Z{t}", 3**(t+1) + 1, "Z"))
    # quiet singleton 2
    cores.append(("T2", 2, "T"))
    return cores

def multiset_list(maxsize=3, jmax=5):
    """all multisets of {1..jmax} of size 0..maxsize, as sorted tuples"""
    from itertools import combinations_with_replacement
    ms = [()]
    for r in range(1, maxsize+1):
        ms.extend(combinations_with_replacement(range(1, jmax+1), r))
    return ms

def shift_factor(j):
    return 3**j + 1

def offset_multiset(shifts):
    """copy-offset multiset of c^3 inside n^3: n^3 = c^3 * prod (3^j+1)^3 and
    (3^j+1)^3 = 3^(3j) + 3^(2j+1) + 3^(j+1) + 1 (four copies at 0, j+1, 2j+1, 3j).
    Returns dict offset -> multiplicity (all subset-pairwise sums)."""
    poly = {0: 1}
    for j in shifts:
        new = {}
        for o, m in poly.items():
            for off in (0, j+1, 2*j+1, 3*j):
                new[o+off] = new.get(o+off, 0) + m
        poly = new
    return poly

def offset_multiset_n(shifts):
    """copy-offset multiset of c inside n = c*prod(3^j+1) (each factor = 3^j + 1:
    copies at 0 and j)."""
    poly = {0: 1}
    for j in shifts:
        new = {}
        for o, m in poly.items():
            for off in (0, j):
                new[o+off] = new.get(o+off, 0) + m
        poly = new
    return poly

def structurally_clean(offsets_dict, block_span):
    """offsets_dict blocks of length block_span placed at given offsets are
    pairwise digit-disjoint (=> sums stay quiet iff blocks quiet)."""
    ks = sorted(offsets_dict)
    if any(m >= 2 for m in offsets_dict.values()):
        return False
    for a, b in zip(ks, ks[1:]):
        if b - a < block_span:
            return False
    return True

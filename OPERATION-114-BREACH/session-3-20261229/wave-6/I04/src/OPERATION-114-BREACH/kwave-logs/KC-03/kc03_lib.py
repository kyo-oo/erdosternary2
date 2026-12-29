# KC-03 shared library — F0 core forest anatomy (7489, 61933; 562 comparison)
# Two INDEPENDENT ternary digit extractors (verify-twice law).
import sympy

def digits3_divmod(X):
    """Method 1: little-endian ternary digits via divmod loop. X >= 0."""
    if X == 0:
        return []
    ds = []
    while X:
        X, r = divmod(X, 3)
        ds.append(r)
    return ds

def digits3_pow(X):
    """Method 2: little-endian ternary digits via subtract-powers (no divmod chain)."""
    if X == 0:
        return []
    # find top power
    t, p = 0, 1
    while p * 3 <= X:
        p *= 3; t += 1
    ds = []
    for i in range(t, -1, -1):
        p = 3 ** i
        d = X // p
        ds.append(d)
        X -= d * p
    ds.reverse()
    while ds and ds[-1] == 0:
        ds.pop()
    return ds

def digits_agree(X):
    a, b = digits3_divmod(X), digits3_pow(X)
    assert a == b, f"DIGIT MISMATCH for {X}"
    return a

def quiet(X):
    """All ternary digits in {0,1} — checked by BOTH extractors."""
    return all(d <= 1 for d in digits3_divmod(X)) and all(d <= 1 for d in digits3_pow(X))

def span(X):
    return len(digits_agree(X))

def first2(X):
    """Lowest ternary column holding digit 2; -1 if none."""
    for i, d in enumerate(digits_agree(X)):
        if d == 2:
            return i
    return -1

def count2s(X):
    return sum(1 for d in digits_agree(X) if d == 2)

def str3(X):
    """Big-endian ternary string (MSB first)."""
    return ''.join(str(d) for d in reversed(digits_agree(X))) if X else "0"

def factor_twice(n):
    """sympy.factorint + independent trial division; assert equal."""
    f1 = sympy.factorint(n)
    # trial division (independent)
    f2 = {}
    m, d = n, 2
    while d * d <= m:
        while m % d == 0:
            f2[d] = f2.get(d, 0) + 1
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        f2[m] = f2.get(m, 0) + 1
    assert f1 == f2, f"FACTOR MISMATCH {n}: {f1} vs {f2}"
    prod = 1
    for p, e in f1.items():
        prod *= p ** e
    assert prod == n
    return f1  # both methods agree

def is_prime_twice(n):
    f = factor_twice(n)
    return list(f.keys()) == [n] and f[n] == 1

def blockcopy_check(n, c_cube, j, M):
    """Four-copy law exact block identities for n = c*(3^j+1), c_cube = c^3, M = span(c^3).
    n^3 = c^3 * (3^j+1)^3 = c^3 + 3*c^3*3^j + 3*c^3*3^(2j) + c^3*3^(3j):
    c^3's digits at block offsets 0, j+1, 2j+1, 3j (blocks 2,3 = 3c^3 = c^3 shifted 1).
    CLEAN case only (j >= M+1: blocks disjoint). Block widths are exactly M trits;
    at j = M+1 blocks 3 and 4 are ADJACENT (gap j-M-1 = 0), so windows must be M-wide.
    Returns (identity, b1, b2, b3, b4)."""
    n_cube = n ** 3
    # identity: n^3 == c^3 * (3^j+1)^3, computed independently of block extraction
    ident = (n_cube == c_cube * (3 ** j + 1) ** 3)
    b1 = (n_cube % (3 ** (j + 1))) == (c_cube % (3 ** (j + 1)))              # block1 at [0,M-1] + gap zeros up to col j
    b2 = ((n_cube // (3 ** (j + 1))) % (3 ** M)) == (c_cube % (3 ** M))      # block2: c^3 digits at [j+1, j+M]
    b3 = ((n_cube // (3 ** (2 * j + 1))) % (3 ** M)) == (c_cube % (3 ** M))  # block3: c^3 digits at [2j+1, 2j+M]
    b4 = (n_cube // (3 ** (3 * j))) == c_cube and n_cube < 3 ** (3 * j + M)  # block4 = top block, ends at 3j+M-1
    return ident, b1, b2, b3, b4

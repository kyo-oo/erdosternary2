# KA-09 lib: ternary digits, quietness, 1-runs, Bridge-B machinery
# Exact big-int only. No floating point in any load-bearing claim.

def ternary_digits(X):
    """Little-endian ternary digits of X (empty list for X=0)."""
    if X == 0:
        return []
    ds = []
    while X:
        ds.append(X % 3)
        X //= 3
    return ds

def from_digits(ds):
    return sum(d * 3**i for i, d in enumerate(ds))

def quiet(X):
    """All ternary digits of X in {0,1}."""
    if X == 0:
        return True
    while X:
        if X % 3 > 1:
            return False
        X //= 3
    return True

def first2(X):
    """Position (0 = units) of first ternary digit 2; None if quiet."""
    p = 0
    while X:
        if X % 3 == 2:
            return p
        X //= 3
        p += 1
    return None

def one_runs(X):
    """Maximal runs of digit 1 in X's ternary expansion.
    Returns list of (start_position, length), positions little-endian."""
    ds = ternary_digits(X)
    return one_runs_digits(ds)

def one_runs_digits(ds):
    runs = []
    k = 0
    L = len(ds)
    while k < L:
        if ds[k] == 1:
            j = k
            while j < L and ds[j] == 1:
                j += 1
            runs.append((k, j - k))
            k = j
        else:
            k += 1
    return runs

def all_even(runs):
    return all(l % 2 == 0 for (_, l) in runs)

def isolated(X):
    """All maximal 1-runs have length exactly 1."""
    return all(l == 1 for (_, l) in one_runs(X))

def digit_pow4(K, p):
    """d_p(4^K) via modular pow (brief section 5 weapon) - second method."""
    return pow(4, K, 3**(p+1)) // 3**p % 3

def digit_runs_all(ds):
    """All maximal constant-digit runs of nonzero digits: list of (start, length, digit)."""
    runs = []
    k = 0
    L = len(ds)
    while k < L:
        if ds[k] != 0:
            d = ds[k]
            j = k
            while j < L and ds[j] == d:
                j += 1
            runs.append((k, j - k, d))
            k = j
        else:
            k += 1
    return runs

def H_map(X):
    """Run-halving map: for X whose ALL maximal nonzero runs have even length,
    X/4 = sum over runs of d * 3^(e+2j), j=0..l/2-1."""
    ds = ternary_digits(X)
    out = 0
    for (e, l, d) in digit_runs_all(ds):
        assert l % 2 == 0, "H_map: odd run"
        for j in range(l // 2):
            out += d * 3**(e + 2*j)
    return out

def alt_sum(ds):
    """Sum (-1)^k eps_k over ternary digits (X mod 4 == alt mod 4)."""
    return sum((1 if k % 2 == 0 else -1) * ds[k] for k in range(len(ds)))

# Fibonacci for the closed-form count checks
def fib(n):
    a, b = 1, 1  # F_1, F_2
    for _ in range(n - 1):
        a, b = b, a + b
    return a

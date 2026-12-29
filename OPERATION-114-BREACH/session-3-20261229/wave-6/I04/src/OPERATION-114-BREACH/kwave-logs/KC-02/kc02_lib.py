"""KC-02 shared library — 562-family anatomy tools. Exact big-int arithmetic only.

Conventions (frozen per brief / KA-07): little-endian ternary digits d_0, d_1, ...;
span(X) = number of digits s (3^(s-1) <= X < 3^s); top(X) = s-1;
first2(X) = position of first (lowest) digit 2; quiet(X) = no digit 2.
"""
from collections import Counter


def digits3(x):
    ds = []
    while x:
        ds.append(x % 3)
        x //= 3
    return ds


def from_digits3(ds):
    v, p = 0, 1
    for d in ds:
        v += d * p
        p *= 3
    return v


def to_str3(x):
    return ''.join(str(d) for d in reversed(digits3(x)))


def quiet_m1(x):
    """Method A: divmod loop."""
    if x == 0:
        return True
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def quiet_m2(x):
    """Method B: powers-of-3 descending table."""
    if x == 0:
        return True
    t = 1
    while t * 3 <= x:
        t *= 3
    while t:
        if (x // t) % 3 == 2:
            return False
        t //= 3
    return True


def quiet(x):
    a, b = quiet_m1(x), quiet_m2(x)
    assert a == b, ('quiet methods disagree', x)
    return a


def first2(x):
    i = 0
    while x:
        if x % 3 == 2:
            return i
        x //= 3
        i += 1
    return None


def twos(x):
    return [i for i, d in enumerate(digits3(x)) if d == 2]


def span(x):
    assert x > 0
    s = len(digits3(x))
    assert 3 ** (s - 1) <= x < 3 ** s, ('span check failed', x)  # second method
    return s


def supp(x):
    """1-positions (support) of x's ternary expansion."""
    return [i for i, d in enumerate(digits3(x)) if d == 1]


def v2(x):
    v = 0
    while x % 2 == 0:
        x //= 2
        v += 1
    return v


def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3
        v += 1
    return v


SIGMA = lambda j: (0, j + 1, 2 * j + 1, 3 * j)


def cube_fourblock(c, j):
    """SECOND METHOD for verdicts: (c*(3^j+1))^3 = c^3 * (3^j+1)^3
       = sum over sigma in {0, j+1, 2j+1, 3j} of c^3 * 3^sigma  (exact identity).
    Column-add the exponent multiplicity map with carries; return digit list (LE).
    Valid for EVERY j (quiet or not): the identity is an integer equality."""
    P = supp(c ** 3)
    assert quiet(c ** 3), 'core cube must be quiet for the four-block model'
    cnt = Counter()
    for sigma in SIGMA(j):
        for p in P:
            cnt[sigma + p] += 1
    hi = max(cnt)
    ds, g = [], 0
    for i in range(hi + 2):
        t = cnt.get(i, 0) + g
        ds.append(t % 3)
        g = t // 3
    assert g == 0
    while ds and ds[-1] == 0:
        ds.pop()
    return ds


def mult_count(c, j):
    """Exponent multiplicity map (collision profile) of the four blocks."""
    P = supp(c ** 3)
    cnt = Counter()
    for sigma in SIGMA(j):
        for p in P:
            cnt[sigma + p] += 1
    return cnt


def verdict_twomethods(c, j):
    """Return (n, inF0, ds_direct, ds_blocks). Asserts the two methods agree."""
    n = c * (3 ** j + 1)
    cube = n ** 3
    ds_direct = digits3(cube)
    ds_blocks = cube_fourblock(c, j)
    assert ds_direct == ds_blocks, ('four-block reconstruction mismatch', c, j)
    q = quiet(cube)
    q2 = all(d <= 1 for d in ds_blocks)
    assert q == q2
    # identity check: (3^j+1)^3 = 3^{3j}+3^{2j+1}+3^{j+1}+1
    assert (3 ** j + 1) ** 3 == 3 ** (3 * j) + 3 ** (2 * j + 1) + 3 ** (j + 1) + 1
    return n, q, ds_direct


def gen_multisets(bound_parts, max_total):
    """All multisets (sorted tuples, non-decreasing) of integers in [1, bound_parts]
    with sum <= max_total. Standard partition enumeration."""
    out = []

    def rec(start, remaining, acc):
        out.append(tuple(acc))
        for j in range(start, remaining + 1):
            acc.append(j)
            rec(j, remaining - j, acc)
            acc.pop()

    rec(1, max_total, [])
    return out

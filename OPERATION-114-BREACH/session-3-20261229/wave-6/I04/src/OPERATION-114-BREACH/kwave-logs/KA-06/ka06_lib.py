# KA-06 COLLISION THEORY — shared library (double-verified primitives)
# Every quiet() call runs TWO independent digit-extraction methods and asserts agreement.
import sys
from math import prod

QUIET_CALLS = 0      # tally of quiet() invocations (double-checked)
QUIET_AGREE = 0       # tally of A/B agreements
RECURRENCE_CHECKS = 0 # tally of carry-recurrence vs direct-digit comparisons

def ter_digits_A(X):
    """Little-endian ternary digits, method A: divmod-by-3 loop."""
    if X == 0:
        return []
    ds = []
    x = X
    while x:
        x, d = divmod(x, 3)
        ds.append(d)
    return ds

def ter_digits_B(X):
    """Little-endian ternary digits, method B: powers-table subtraction
    (independent code path: big-int // and % against precomputed powers)."""
    if X == 0:
        return []
    ps = [1]
    while ps[-1] * 3 <= X:
        ps.append(ps[-1] * 3)
    ds = []
    r = X
    for p in reversed(ps):        # ps[-1] = 3^(L-1), ... , 1
        ds.append(r // p)
        r %= p
    ds.reverse()                  # little-endian
    return ds

def quiet(X):
    """X quiet iff all ternary digits in {0,1}. Verified by methods A and B."""
    global QUIET_CALLS, QUIET_AGREE
    QUIET_CALLS += 1
    qa = all(d <= 1 for d in ter_digits_A(X))
    qb = all(d <= 1 for d in ter_digits_B(X))
    if qa != qb:
        raise AssertionError(f"METHOD DISAGREEMENT quiet({X}): A={qa} B={qb}")
    QUIET_AGREE += 1
    return qa

def span(X):
    """span = number of ternary digits of X >= 1 (position of top nonzero digit + 1)."""
    assert X >= 1
    da = ter_digits_A(X)
    db = ter_digits_B(X)
    if da != db:
        raise AssertionError(f"METHOD DISAGREEMENT digits({X})")
    if da[-1] == 0:
        raise AssertionError("span: top digit zero")
    return len(da)

def first2(X):
    """position of first (lowest) ternary digit 2, or -1 if quiet."""
    for i, d in enumerate(ter_digits_A(X)):
        if d == 2:
            return i
    return -1

def v2(X):
    return (X & -X).bit_length() - 1

def is_pow2(X):
    return X >= 1 and (X & (X - 1)) == 0

# ---- the collision carry-recurrence (4-number column addition) ----
def collision_digits(a, j):
    """a = little-endian digit list of the quiet cube q (digits in {0,1});
    returns little-endian digits of q*(3^j+1)^3 via the carry recurrence:
      offsets o = (0, j+1, 2j+1, 3j);  s_i = sum_k a_{i-o_k};
      gamma_0 = 0; t_i = s_i + gamma_i; d_i = t_i mod 3; gamma_{i+1} = t_i // 3.
    """
    M = len(a)
    assert all(d in (0, 1) for d in a)
    offs = (0, j + 1, 2 * j + 1, 3 * j)
    def A(i):
        return a[i] if 0 <= i < M else 0
    L = 3 * j + M
    ds = []
    g = 0
    for i in range(L):
        s = A(i - offs[0]) + A(i - offs[1]) + A(i - offs[2]) + A(i - offs[3])
        t = s + g
        ds.append(t % 3)
        g = t // 3
    while g:
        ds.append(g % 3)
        g //= 3
    return ds

def recurrence_quiet_check(q, j, direct_quiet):
    """Verify: digits of q*(3^j+1)^3 from the recurrence == direct digits of
    the big-int product; and the quiet verdicts agree. Returns (ok, maxcarry)."""
    global RECURRENCE_CHECKS
    a = ter_digits_A(q)
    M = len(a)
    L = 3 * j + M
    # max column multiplicity + max carry observed (for the report)
    offs = (0, j + 1, 2 * j + 1, 3 * j)
    def A(i):
        return a[i] if 0 <= i < M else 0
    g = 0
    maxs = 0
    maxg = 0
    dead2 = []   # columns where t_i in {2,5} if not quiet
    ds = []
    for i in range(L):
        s = A(i - offs[0]) + A(i - offs[1]) + A(i - offs[2]) + A(i - offs[3])
        t = s + g
        maxs = max(maxs, s)
        ds.append(t % 3)
        g = t // 3
        maxg = max(maxg, g)
        if t in (2, 5):
            dead2.append(i)
    while g:
        ds.append(g % 3)
        g //= 3
    prod_val = q * (3**j + 1) ** 3
    dd = ter_digits_A(prod_val)
    RECURRENCE_CHECKS += 1
    if ds != dd:
        raise AssertionError(f"RECURRENCE MISMATCH q*3^{j} structure")
    rec_quiet = all(d <= 1 for d in ds)
    if rec_quiet != direct_quiet:
        raise AssertionError("RECURRENCE/DIRECT quiet disagreement")
    return True, maxs, maxg, dead2

def feps(c, eps):
    """the relevant quiet cube: eps=0 -> c^3 ; eps=1 -> 4c^3"""
    return c**3 if eps == 0 else 4 * c**3

def member(c, eps, j):
    """is c*(3^j+1) an F_eps member? (cube quiet: n^3 for eps=0, 4n^3 for eps=1)"""
    n = c * (3**j + 1)
    Q = feps(n, eps)
    return quiet(Q)

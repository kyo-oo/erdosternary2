"""KA-08 shared helpers: Bridge B (ternary division-by-4 law) verification library.

Conventions (frozen for this seat):
  - ternary digits little-endian: d_p(X) = (X // 3^p) % 3, p = 0 is units.
  - quiet(X) : all ternary digits of X in {0,1}.
  - a 'mask' m over N positions encodes the quiet number X = sum_{i in m} 3^i
    (bit i of m <-> digit position i). Every quiet X < 3^N has such a mask.
  - 1-runs: maximal blocks of consecutive 1s in the digit string; for a mask,
    maximal blocks of consecutive set bits. runs reported as (start, length).
"""
import time

POW3 = [3 ** i for i in range(0, 96)]


def quiet(X):
    while X:
        if X % 3 == 2:
            return False
        X //= 3
    return True


def first2(X):
    """position of first (lowest) ternary digit 2; -1 if none."""
    p = 0
    while X:
        if X % 3 == 2:
            return p
        X //= 3
        p += 1
    return -1


def tern(X):
    """little-endian ternary digit list of X (empty list for X == 0)."""
    d = []
    while X:
        d.append(X % 3)
        X //= 3
    return d


def mask_to_X(m):
    X = 0
    while m:
        b = (m & -m).bit_length() - 1
        X += POW3[b]
        m &= m - 1
    return X


def runs_of_mask(m):
    """maximal 1-runs of mask m as list of (start, length), ascending start.
    Starts are ABSOLUTE digit positions (offset-accumulating scan)."""
    out = []
    off = 0
    while m:
        p = (m & -m).bit_length() - 1
        t = m >> p
        L = (t ^ (t + 1)).bit_length() - 1
        out.append((off + p, L))
        off += p + L
        m >>= (p + L)
    return out


def runs_even(m):
    """True iff every maximal 1-run of the mask has even length."""
    while m:
        p = (m & -m).bit_length() - 1
        t = m >> p
        L = (t ^ (t + 1)).bit_length() - 1
        if L & 1:
            return False
        m >>= (p + L)
    return True


def first_odd_run_end(m):
    """end position (absolute digit position) of the lowest maximal odd
    1-run of mask m; -1 if none."""
    off = 0
    while m:
        p = (m & -m).bit_length() - 1
        t = m >> p
        L = (t ^ (t + 1)).bit_length() - 1
        if L & 1:
            return off + p + L - 1
        off += p + L
        m >>= (p + L)
    return -1


def isolated_mask(m):
    """True iff no two adjacent set bits (ternary: no two adjacent 1s)."""
    return (m & (m << 1)) == 0


def isolated_digits(dlist):
    """little-endian digit list (digits in {0,1}): no two adjacent 1s."""
    for i in range(len(dlist) - 1):
        if dlist[i] and dlist[i + 1]:
            return False
    return True


# ---------------- division automaton (method 3) ----------------
# Recurrence of X = 4Y = 3Y + Y, digitwise with carries:
#     y_p + y_{p-1} + c_p = x_p + 3 c_{p+1},   y_p in {0,1,2}, c_p in {0,1}
# Given (x_p, t = y_{p-1}+c_p) the pair (y_p, c_{p+1}) is UNIQUELY determined
# when it exists; existence is total for t in {0,1,2,3}, x_p in {0,1,2}.

def build_div4_table():
    """table[(x,t)] = (y, c'); asserts uniqueness of every solution."""
    T = {}
    for x in (0, 1, 2):
        for yprev in (0, 1, 2):
            for c in (0, 1):
                t = yprev + c
                sols = [(yp, cp)
                        for yp in (0, 1, 2)
                        for cp in (0, 1)
                        if yp + t == x + 3 * cp]
                if len(sols) > 1:
                    raise AssertionError(f"non-deterministic row (x={x},t={t}): {sols}")
                if sols:
                    T[(x, t)] = sols[0]
    # totality for the reachable state space
    for x in (0, 1, 2):
        for t in (0, 1, 2, 3):
            assert (x, t) in T, f"missing row (x={x},t={t})"
    return T


DIV4_TABLE = build_div4_table()


def ydigits_automaton(xdigits, extra=3):
    """Run the division automaton on X's little-endian digit list.
    Returns (ydigits, terminated).  terminated=True iff the state absorbs to
    (y,c)=(0,0) with all-zero output forever (i.e. X divisible by 4, Y finite).
    ydigits has len(xdigits)+extra entries (trailing zeros if terminated)."""
    T = DIV4_TABLE
    yprev, c = 0, 0
    ys = []
    n = len(xdigits) + extra
    for p in range(n):
        x = xdigits[p] if p < len(xdigits) else 0
        y, c = T[(x, yprev + c)]
        ys.append(y)
        yprev = y
    terminated = all(v == 0 for v in ys[len(xdigits):]) and c == 0
    # verify absorption: from position len(xdigits) on, state must be (0,0)
    return ys, terminated


def tile_ok(m, j, span):
    """Decision procedure for: exists S subset of positions with
    supp(m) = S DISJOINT-UNION (S+j)  (i.e. X's 1s tile as 1 0^{j-1} 1 blocks).
    Greedy from the lowest position: the lowest uncovered 1 is forced into S."""
    S = 0
    for p in range(span + j + 1):
        xp = (m >> p) & 1
        cov = ((S >> p) & 1) or ((S >> (p - j)) & 1 if p >= j else 0)
        if xp:
            if not cov:
                # p must be in S; then p+j must be a 1 of X
                if not ((m >> (p + j)) & 1):
                    return False, None
                S |= (1 << p)
        else:
            if cov:
                return False, None
    return True, S


def no_two_at_distance(m, j):
    """True iff no two set bits of m are exactly j apart."""
    return (m & (m >> j)) == 0

"""KD-06 shared weapons — descent/stall laws (Seat KD-06, Operation 114).
Pure big-int Python, no floating point in load-bearing claims.
Conventions: ternary digits little-endian (position 0 = units).
Quiet(X) := all ternary digits of X in {0,1}.
"""
import sys


def terr(X):
    """Little-endian ternary digits of X (empty list for X = 0)."""
    ds = []
    while X:
        X, r = divmod(X, 3)
        ds.append(r)
    return ds


def from_terr(ds):
    v = 0
    for k in range(len(ds) - 1, -1, -1):
        v = 3 * v + ds[k]
    return v


def quiet(X):
    while X:
        X, r = divmod(X, 3)
        if r == 2:
            return False
    return True


def runs_of_digits(ds):
    """Maximal 1-runs of a digit list: [(length, start)], little-endian."""
    out = []
    i, n = 0, len(ds)
    while i < n:
        if ds[i] == 1:
            j = i
            while j < n and ds[j] == 1:
                j += 1
            out.append((j - i, i))
            i = j
        else:
            i += 1
    return out


def isolated(X):
    return all(L == 1 for L, e in runs_of_digits(terr(X)))


def all_even(X):
    return all(L % 2 == 0 for L, e in runs_of_digits(terr(X)))


def first2(X):
    k = 0
    while X:
        X, r = divmod(X, 3)
        if r == 2:
            return k
        k += 1
    return None


def fib(n):
    a, b = 1, 1  # F_1, F_2
    for _ in range(n - 1):
        a, b = b, a + b
    return a


# ---------------------------------------------------------------------------
# THE 4-MULTIPLICATION AUTOMATON (complete forward law, arbitrary Y).
# 4Y = Y + 3Y.  Column k: sigma = d_k + d_{k-1} + kappa_k  (d_{-1} = 0,
# kappa_0 = 0); digit = sigma % 3; kappa_{k+1} = sigma // 3 in {0,1}.
# 4Y quiet  <=>  sigma % 3 != 2 for every column (sigma in [0,5]).
# State before reading digit k: (d_{k-1}, kappa_k).  Reading d:
#   sigma = d + p + kappa; REJECT if sigma % 3 == 2; else state (d, sigma//3).
# Terminal (one appended 0 digit handles column t; higher columns automatic):
#   reject iff p + kappa == 2.
# ---------------------------------------------------------------------------
A4_STATES = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)]
A4_INDEX = {s: i for i, s in enumerate(A4_STATES)}


def auto4_accept(ds):
    """ds = little-endian digits of Y.  True iff 4Y is quiet."""
    p, k = 0, 0
    n = len(ds)
    for idx in range(n + 1):
        d = ds[idx] if idx < n else 0
        s = d + p + k
        if s % 3 == 2:
            return False
        p, k = d, s // 3
    return True


def auto4_count(t):
    """#Y in [0, 3^t) with 4Y quiet, via 6-state transfer DP."""
    vec = [0] * 6
    vec[A4_INDEX[(0, 0)]] = 1
    for _ in range(t):
        nv = [0] * 6
        for si, (p, k) in enumerate(A4_STATES):
            c = vec[si]
            if not c:
                continue
            for d in range(3):
                s = d + p + k
                if s % 3 == 2:
                    continue
                nv[A4_INDEX[(d, s // 3)]] += c
        vec = nv
    tot = 0
    for si, (p, k) in enumerate(A4_STATES):
        if p + k != 2:          # survives the single terminal appended 0
            tot += vec[si]
    return tot


def auto4_enumerate(t):
    """Sorted list of all Y in [0, 3^t) with 4Y quiet (automaton method)."""
    p3 = [3 ** k for k in range(t)]
    out = []
    stack = [(0, 0, 0)]  # pos, Y, state index
    while stack:
        pos, Y, si = stack.pop()
        if pos == t:
            p, k = A4_STATES[si]
            if p + k != 2:
                out.append(Y)
            continue
        p, k = A4_STATES[si]
        for d in (2, 1, 0):
            s = d + p + k
            if s % 3 == 2:
                continue
            stack.append((pos + 1, Y + d * p3[pos], A4_INDEX[(d, s // 3)]))
    out.sort()
    return out


# ---------------------------------------------------------------------------
# THE 16-MULTIPLICATION LAW, composed automaton: 16Y = 4*(4Y).
# Inner automaton = the 4-machine on Y (emits digits of W = 4Y on the fly);
# outer automaton = the 4-machine reading W's digit stream.
# ---------------------------------------------------------------------------
def auto16_accept(ds):
    """ds = little-endian digits of Y.  True iff 16Y is quiet."""
    p, k = 0, 0      # inner state (produces digits of W = 4Y)
    po, ko = 0, 0    # outer state (reads digits of W)
    n = len(ds)
    for idx in range(n + 2):          # n digits + two appended zeros
        d = ds[idx] if idx < n else 0
        s = d + p + k
        if s % 3 == 2:
            return False
        p, k = d, s // 3
        x = s % 3                     # digit x_idx of W = 4Y
        so = x + po + ko
        if so % 3 == 2:
            return False
        po, ko = x, so // 3
    if (po + ko) % 3 == 2:            # outer terminal (its appended 0)
        return False
    return True


def auto16_count(t):
    """#Y in [0, 3^t) with 16Y quiet, via 36-state composed transfer DP."""
    start = (A4_INDEX[(0, 0)], A4_INDEX[(0, 0)])
    vec = {start: 1}
    for _ in range(t):
        nv = {}
        for (ii, oi), c in vec.items():
            p, k = A4_STATES[ii]
            po, ko = A4_STATES[oi]
            for d in range(3):
                s = d + p + k
                if s % 3 == 2:
                    continue
                x = s % 3
                so = x + po + ko
                if so % 3 == 2:
                    continue
                key = (A4_INDEX[(d, s // 3)], A4_INDEX[(x, so // 3)])
                nv[key] = nv.get(key, 0) + c
        vec = nv
    tot = 0
    for (ii, oi), c in vec.items():
        p, k = A4_STATES[ii]
        po, ko = A4_STATES[oi]
        ok = True
        for _ in range(2):            # inner appends two zeros (emits x_n, x_{n+1})
            s = 0 + p + k
            if s % 3 == 2:
                ok = False
                break
            x = s % 3
            p, k = 0, s // 3
            so = x + po + ko
            if so % 3 == 2:
                ok = False
                break
            po, ko = x, so // 3
        if ok and (po + ko) % 3 != 2:
            tot += c
    return tot


# ---------------------------------------------------------------------------
# Enumerations
# ---------------------------------------------------------------------------
def collect_quiet_pairs(h):
    """Sorted [(value, top)] of all quiet numbers with span <= h (0 has top=-1)."""
    p3 = [3 ** k for k in range(h)]
    out = []
    stack = [(0, 0, -1)]
    while stack:
        pos, Y, top = stack.pop()
        if pos == h:
            out.append((Y, top))
            continue
        stack.append((pos + 1, Y, top))
        stack.append((pos + 1, Y + p3[pos], pos))
    out.sort()
    return out


def collect_isolated_pairs(h):
    """Sorted [(value, top)] of quiet isolated numbers span <= h (no-adjacent-1s
    strings).  Count incl. 0 = F_{h+2}."""
    p3 = [3 ** k for k in range(h)]
    out = []
    stack = [(0, 0, -1, 0)]  # pos, Z, top, prev digit
    while stack:
        pos, Z, top, prev = stack.pop()
        if pos == h:
            out.append((Z, top))
            continue
        stack.append((pos + 1, Z, top, 0))
        if prev == 0:
            stack.append((pos + 1, Z + p3[pos], pos, 1))
    out.sort()
    return out

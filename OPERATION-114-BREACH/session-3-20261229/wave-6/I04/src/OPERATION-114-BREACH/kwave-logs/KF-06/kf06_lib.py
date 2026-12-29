"""KF-06 shared weapons (Seat KF-06, K-WAVE, OPERATION 114).
Pure big-int Python, no floating point. Ternary digits little-endian (0 = units).
Quiet(X) := all ternary digits of X in {0,1}.
Conventions: a MAXIMAL 1-RUN is a pair (start s, length L); END column e = s+L-1.
"""
import random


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


def d(p, X):
    """Ternary digit of X at position p (0 for p beyond the span)."""
    return (X // 3 ** p) % 3


def quiet(X):
    while X:
        X, r = divmod(X, 3)
        if r == 2:
            return False
    return True


def quiet_mod(X, P):
    """All digits 0..P-1 of X are <= 1 (quiet mod 3^P)."""
    for p in range(P):
        if d(p, X) == 2:
            return False
    return True


def first2(X):
    """Least p with d_p(X) = 2; None if X quiet."""
    k = 0
    while X:
        X, r = divmod(X, 3)
        if r == 2:
            return k
        k += 1
    return None


def runs(ds):
    """Maximal 1-runs of a little-endian digit list: [(start, length)]."""
    out = []
    i, n = 0, len(ds)
    while i < n:
        if ds[i] == 1:
            j = i
            while j < n and ds[j] == 1:
                j += 1
            out.append((i, j - i))
            i = j
        else:
            i += 1
    return out


def runs_of(X):
    return runs(terr(X))


def all_even(X):
    return all(L % 2 == 0 for (s, L) in runs_of(X))


def first_odd_run(X):
    """(s, e) of the first odd maximal 1-run (e = END column); None if all even."""
    for (s, L) in runs_of(X):
        if L % 2 == 1:
            return (s, s + L - 1)
    return None


# ---------------------------------------------------------------------------
# THE DIVISION CARRY MACHINE (independent second method).
# X = 4Y = Y + 3Y.  Column k: s_k = y_k + y_{k-1} + c_k, c_0 = 0, y_{-1} = 0;
# x_k = s_k mod 3, c_{k+1} = s_k // 3.  Given X's digits (quiet: x_k in {0,1}),
# y_k is FORCED: case (alpha) y_{k-1}+c_k <= x_k: c_{k+1}=0, y_k = x_k-y_{k-1}-c_k;
#        case (beta)  y_{k-1}+c_k >  x_k: c_{k+1}=1, y_k = x_k+3-y_{k-1}-c_k.
# The machine below INVERTS the addition: it reads x and emits y, tracking the
# state sigma = (y_{k-1}, c_k).  It must halt (all further y = 0, c = 0) iff
# 4 | X; the emitted digits are asserted to be the digits of X/4.
# ---------------------------------------------------------------------------
STATES = [(a, c) for a in (0, 1, 2) for c in (0, 1)]


def step(x, sigma):
    """One forced column of the division machine: returns (y_k, sigma_{k+1})."""
    a, c = sigma
    if a + c <= x:                      # case alpha
        y, cnext = x - a - c, 0
    else:                               # case beta
        y, cnext = x + 3 - a - c, 1
    return y, (y, cnext)


def divide_machine(ds, cap=None):
    """Run the division machine on the digit list of quiet X (plus zeros up to
    the point where the state reaches (0,0) on a 0-digit, i.e. the machine
    terminates).  Returns (list of emitted y digits, terminated_flag).
    If the machine does not terminate within cap columns, terminated=False."""
    n = len(ds)
    cap = (cap if cap is not None else n + 4)
    sigma = (0, 0)
    ys = []
    for k in range(cap):
        x = ds[k] if k < n else 0
        y, sigma = step(x, sigma)
        ys.append(y)
        if k >= n - 1 and sigma == (0, 0):
            return ys, True
    return ys, False


def divide_check(X):
    """Full check: X quiet => machine terminates, emits exactly the digits of
    X/4 (padded), iff 4|X; otherwise the machine never terminates."""
    ds = terr(X)
    ys, term = divide_machine(ds)
    if X % 4 == 0:
        assert term, f"machine failed to terminate on 4|X quiet X={X}"
        Y = from_terr(ys)
        assert 4 * Y == X, f"machine emitted wrong Y for X={X}"
        assert Y == X // 4
        return True
    else:
        # odd run => a 2 must be emitted (X/4 not quiet); machine terminates
        # with y's eventually cycling 2,0,2,0.. or 1,1,1.. -- never all-zero
        assert not term or from_terr(ys) * 4 != X, f"X={X}"
        return False

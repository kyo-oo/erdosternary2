# ============================================================================
# KC-08 INDEPENDENT CERTIFICATION LIBRARY (seat KC-08, K-WAVE, OPERATION 114)
# Written from scratch for this seat. No other seat's code was read or imported.
# All arithmetic: exact Python big-int. No floating point anywhere.
# Two structurally different digit-extraction algorithms are provided for every
# quietness/counting primitive (base-3 divmod loop vs base-9 chunk extraction)
# and they are asserted to agree on every value computed in this certification.
# ============================================================================

def trits_le(X):
    """Little-endian ternary digit list of X >= 1 (position i = coefficient of 3^i).
    [] for X == 0."""
    if X <= 0:
        return []
    ds = []
    while X:
        X, d = divmod(X, 3)
        ds.append(d)
    return ds

def trits_str(X):
    """Most-significant-first ternary string (no prefix)."""
    if X <= 0:
        return "0"
    return "".join(str(d) for d in reversed(trits_le(X)))

def quiet_A(X):
    """Method A: base-3 divmod loop. True iff no ternary digit of X equals 2."""
    if X < 0:
        raise ValueError("X must be >= 0")
    while X:
        X, d = divmod(X, 3)
        if d == 2:
            return False
    return True

# Method B works base-9: a base-9 digit o in 0..8 encodes the ternary PAIR
# (o//3, o%3) (low trit = o%3). Both ternary digits <= 1  <=>  o in {0,1,3,4}.
_QUIET9 = (True, True, False, True, True, False, False, False, False)

def quiet_B(X):
    """Method B (structurally independent of A): base-9 chunk extraction."""
    if X < 0:
        raise ValueError("X must be >= 0")
    while X:
        X, o = divmod(X, 9)
        if not _QUIET9[o]:
            return False
    return True

def count2s_A(X):
    """Number of ternary digits equal to 2 (base-3 loop)."""
    c = 0
    while X:
        X, d = divmod(X, 3)
        if d == 2:
            c += 1
    return c

def count2s_B(X):
    """Number of ternary 2s, base-9 chunk method (independent of A).
    pair (o//3, o%3): o=2 -> (0,2); o=5 -> (1,2); o=6 -> (2,0); o=7 -> (2,1);
    o=8 -> (2,2)."""
    c = 0
    while X:
        X, o = divmod(X, 9)
        if o == 8:
            c += 2
        elif o in (2, 5, 6, 7):
            c += 1
    return c

def first2(X):
    """Least-significant position holding a ternary 2; -1 if none."""
    p = 0
    while X:
        X, d = divmod(X, 3)
        if d == 2:
            return p
        p += 1
    return -1

def span(X):
    """Number of ternary digits of X >= 1 (0 for X <= 0)."""
    if X <= 0:
        return 0
    n = 0
    p = 1
    while p <= X:
        p *= 3
        n += 1
    return n

def v2(X):
    """2-adic valuation of X != 0."""
    if X == 0:
        raise ValueError("v2(0) undefined")
    return (X & -X).bit_length() - 1

def selftest():
    """Known-value sanity checks (negative controls for the tools themselves)."""
    known_quiet = [0, 1, 3, 4, 9, 10, 12, 13, 27, 81, 91, 256, 2187]
    known_not   = [2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 64, 100]
    for X in known_quiet:
        assert quiet_A(X) and quiet_B(X), X
    for X in known_not:
        assert not quiet_A(X) and not quiet_B(X), X
    agree = 0
    for X in range(0, 5000):
        assert quiet_A(X) == quiet_B(X), X
        assert count2s_A(X) == count2s_B(X), X
        agree += 1
    assert trits_str(256) == "100111"
    assert trits_str(64) == "2101"
    assert first2(64) == 3 and first2(4) == -1
    assert span(4) == 2 and span(3) == 2 and span(9) == 3 and span(256) == 6 and span(1) == 1
    assert v2(8) == 3 and v2(12) == 2 and v2(1) == 0
    # string round-trips (including the three ladder strings and the falsifier)
    for s in ["1", "11", "2101", "100111", "1011120101000101",
              "11200021111001111", "10002021101101022112201011"]:
        v = 0
        for ch in s:
            v = 3 * v + int(ch)
        assert trits_str(v) == s
    print("kc08_lib selftest: ALL OK")
    print(f"  quiet A==B and count2s A==B on all X in 0..4999 ({agree} values); "
          "known-value controls; ternary round-trips")

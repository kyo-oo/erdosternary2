"""KB-02 WINDOW MACHINE — shared library.
Little-endian ternary digits; first2; quiet; the p-decomposition; the four-stream
column-by-column addition simulator with exact reconstruction check.

Machine identity (proved in report, verified here):
  n = n0 + 3^p*w  (first2(n)=p, n0 = n mod 3^p quiet, w = 2 mod 3, w >= 2)
  f*n^3 = A + B*3^(p+1) + C*3^(2p+1) + D*3^(3p)
      A = f*n0^3, B = f*n0^2*w, C = f*n0*w^2, D = f*w^3,   f in {1,4}
"""
import random


def digits3(x):
    ds = []
    while x:
        ds.append(x % 3)
        x //= 3
    return ds


def from_digits3(ds):
    v = 0
    p3 = 1
    for d in ds:
        v += d * p3
        p3 *= 3
    return v


def first2(x):
    """position of first ternary digit 2 (little-endian), None if fully quiet."""
    i = 0
    while x:
        if x % 3 == 2:
            return i
        x //= 3
        i += 1
    return None


def quiet(x):
    return first2(x) is None


def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3
        v += 1
    return v


def decompose(n):
    """n with first2(n)=p finite: n = n0 + 3^p*w, n0 quiet, w>=2, w==2 mod 3."""
    p = first2(n)
    assert p is not None, "n fully quiet - no window"
    n0 = n % (3 ** p)
    w = (n - n0) // (3 ** p)
    assert w % 3 == 2 and n == n0 + 3 ** p * w
    return p, n0, w


def streams(n, f=4):
    p, n0, w = decompose(n)
    A = f * n0 ** 3
    B = f * n0 * n0 * w
    C = f * n0 * w * w
    D = f * w ** 3
    return p, n0, w, A, B, C, D


def simulate(n, f=4):
    """Column-by-column addition of the four streams A, B*3^(p+1), C*3^(2p+1), D*3^(3p).
    Returns dict with digits (LE), carries, per-column records; asserts exact
    reconstruction of f*n^3 AND equality with the direct ternary digit string."""
    p, n0, w, A, B, C, D = streams(n, f)
    da, db, dc, dd = digits3(A), digits3(B), digits3(C), digits3(D)
    N = f * n ** 3
    dN = digits3(N)
    ncols = len(dN) + 1

    def dig(ds, j):
        return ds[j] if j < len(ds) else 0

    out, carries, recs = [], [0], []
    for i in range(ncols):
        parts = [dig(da, i)]
        if i >= p + 1:
            parts.append(dig(db, i - (p + 1)))
        if i >= 2 * p + 1:
            parts.append(dig(dc, i - (2 * p + 1)))
        if i >= 3 * p:
            parts.append(dig(dd, i - 3 * p))
        t = sum(parts) + carries[-1]
        out.append(t % 3)
        carries.append(t // 3)
        recs.append({'col': i, 'parts': parts, 'kin': carries[-2],
                     't': t, 'd': t % 3, 'kout': t // 3})
    # verification 1: reconstructs f*n^3 exactly
    assert from_digits3(out) == N
    # verification 2: matches direct digit extraction
    assert out[:len(dN)] == dN and all(x == 0 for x in out[len(dN):])
    return {'p': p, 'n0': n0, 'w': w, 'A': A, 'B': B, 'C': C, 'D': D,
            'digits': out, 'carries': carries, 'recs': recs, 'N': N}


def window_rows(n, f=4, lo=None, hi=None):
    """Labeled records for columns lo..hi (default p+1 .. 2p+2)."""
    sim = simulate(n, f)
    p = sim['p']
    da, db, dc, dd = (digits3(sim[k]) for k in ('A', 'B', 'C', 'D'))
    lo = p + 1 if lo is None else lo
    hi = min(2 * p + 2, len(sim['recs']) - 1) if hi is None else hi
    rows = []
    for i in range(lo, hi + 1):
        r = sim['recs'][i]
        lab = {'a%d' % i: da[i] if i < len(da) else 0}
        if i >= p + 1:
            j = i - (p + 1)
            lab['b%d' % j] = db[j] if j < len(db) else 0
        if i >= 2 * p + 1:
            j = i - (2 * p + 1)
            lab['c%d' % j] = dc[j] if j < len(dc) else 0
        if i >= 3 * p:
            j = i - 3 * p
            lab['d%d' % j] = dd[j] if j < len(dd) else 0
        assert sum(lab.values()) + r['kin'] == r['t']
        rows.append((i, lab, r['kin'], r['t'], r['d'], r['kout']))
    return sim, rows


def death_column(sim, cap=None):
    """first column where output digit = 2, or None."""
    ds = sim['digits']
    hi = len(ds) - 1 if cap is None else min(cap, len(ds) - 1)
    for i in range(hi + 1):
        if ds[i] == 2:
            return i
    return None


if __name__ == '__main__':
    rng = random.Random(114514)
    ok = 0
    for _ in range(2000):
        n = rng.randrange(2, 10 ** 60)
        if quiet(n):
            continue
        for f in (1, 4):
            sim = simulate(n, f)
            for i, r in enumerate(sim['recs']):
                t = sum(r['parts']) + r['kin']
                assert r['t'] == t and r['d'] == t % 3 and r['kout'] == t // 3
            ok += 1
    print('wm.py self-test: %d exact 4-stream simulations (expansion+addition+direct-digit match) PASS' % ok)
    # spot oracle: n=562, f=1 (hand-derived in report derivation)
    sim = simulate(562, 1)
    assert sim['p'] == 2 and sim['n0'] == 4 and sim['w'] == 62
    assert digits3(sim['A']) == [1, 0, 1, 2]          # 64 = 2101_3
    assert digits3(sim['B'])[:7] == [2, 0, 2, 0, 0, 1, 1]  # 992
    assert quiet(562 ** 3)
    print('wm.py oracle: 562 F0 window decomposition matches hand derivation PASS')

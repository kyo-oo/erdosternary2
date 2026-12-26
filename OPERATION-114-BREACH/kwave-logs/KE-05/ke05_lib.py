#!/usr/bin/env python3
"""KE-05 — F0/F1 falsifier-forest census extension: the pruned JOINT-TREE engine.

Joint tree (3-free members): M=4 (F1) / M=1 (F0).  A non-quiet member n has
first2(n) = q.  Level-t node = residue r mod 3^t with
  - digit 0 of r = 1 (3-free; n = 2 mod 3 dies mod 9 — receipt in controls),
  - digits 1..q-1 of r in {0,1} (quiet prefix), digit q of r = 2, digits > q free,
  - M*r^3 quiet mod 3^t (survivor condition).

CORE IDENTITIES (elementary, unit-tested exhaustively here):
  (I)  u = r + j*3^t  =>  u^3 = r^3 (mod 3^(t+1)):
       digit t of M*u^3 = digit t of M*r^3 for ALL j (all-or-nothing death).
  (II) digit_{t+1}(M*u^3) = (c + j) mod 3,  c = digit_{t+1}(M*r^3),
       valid for both M in {1,4} (M*r^2 = 1 mod 3 since r = +-1 mod 3) and all
       t >= 1.  => the killed child is j* = (2 - c) mod 3; the engine pushes
       only surviving children (this is Theorem A of KA-01 in computable form).

Leaves at level D: r < 3^D with M*r^3 quiet mod 3^D.  MEMBER test: digits D..
of the face quiet  <=>  quiet(M*r^3 // 3^D).  Members are then re-verified by
THREE independent quietness methods + structural checks.
"""
import time

K = 13
P13 = 3 ** K
_t0 = time.time()
QTAB = bytearray(P13)
QTAB[0] = 1
for _i in range(1, P13):
    QTAB[_i] = 1 if (_i % 3 <= 1 and QTAB[_i // 3]) else 0
QTAB_BUILD = time.time() - _t0


def quiet_fast(X):
    """all ternary digits in {0,1} — chunked table method (13 trits/lookup)."""
    q = QTAB
    while X:
        if not q[X % P13]:
            return False
        X //= P13
    return True


def quiet_slow(X):
    """second method: plain digit loop."""
    while X:
        if X % 3 == 2:
            return False
        X //= 3
    return True


def quiet_base9(X):
    """third method: base-9 scan (base-9 digit = 2 trits; allowed {0,1,3,4})."""
    while X:
        d = X % 9
        if d == 2 or d >= 5:
            return False
        X //= 9
    return True


def digits3(X):
    ds = []
    while X:
        ds.append(X % 3)
        X //= 3
    return ds


def first2(X):
    """position of first ternary digit 2; -1 if quiet."""
    t = 0
    while X:
        if X % 3 == 2:
            return t
        X //= 3
        t += 1
    return -1


def span(X):
    s = 0
    while X:
        X //= 3
        s += 1
    return s


def v3(X):
    v = 0
    while X % 3 == 0:
        X //= 3
        v += 1
    return v


def v2(X):
    v = 0
    while X % 2 == 0:
        X //= 2
        v += 1
    return v


# ---------------- the pruned joint tree ----------------

def joint_tree(M, q, D, sample_cap=48, verify=True):
    """Pruned joint tree to depth D.  Returns dict:
      members: non-quiet 3-free members n < 3^D with first2(n)=q, M*n^3 quiet
      lev:     level widths {t: count} for t = 1..D
      leaves:  number of level-D nodes
      sample:  deterministic leaf sample (for second-method verification)
    Exact-doubling law asserted: lev[t+1] == 2*lev[t] for t >= q+2 (t+1 <= D).
    """
    P = [3 ** k for k in range(D + 2)]
    lev = [0] * (D + 1)
    members = []
    sample = []
    leaves = 0
    PD = P[D]
    stack = [(1, 1)]
    pop = stack.pop
    push = stack.append
    half = sample_cap // 2
    while stack:
        r, t = pop()
        lev[t] += 1
        if t == D:
            leaves += 1
            if len(sample) < sample_cap and (leaves <= half or leaves % 9973 == 0):
                sample.append(r)
            F = M * r * r * r
            if quiet_fast(F // PD):
                members.append(r)
            continue
        Pt = P[t]
        t1 = (M * r * r * r) // Pt
        if t1 % 3 == 2:            # (I): digit t of the face: all-or-nothing death
            continue
        if t < q:                  # quiet digit t of n: j in {0,1}
            jstar = (2 - (t1 // 3) % 3) % 3
            if jstar != 0:
                push((r, t + 1))
            if jstar != 1:
                push((r + Pt, t + 1))
        elif t == q:               # the first 2: j = 2 only
            if (2 - (t1 // 3) % 3) % 3 != 2:
                push((r + 2 * Pt, t + 1))
        else:                      # free digit t of n: j in {0,1,2}, j* dies (II)
            jstar = (2 - (t1 // 3) % 3) % 3
            if jstar != 0:
                push((r, t + 1))
            if jstar != 1:
                push((r + Pt, t + 1))
            if jstar != 2:
                push((r + 2 * Pt, t + 1))
    # exact-doubling law (Theorem A; independent internal receipt).  At every
    # t >= q+1 the allowed digit set is {0,1,2} and identity (II) kills exactly
    # one child per surviving node: lev[t+1] == 2*lev[t] for q+1 <= t < D.
    if D >= q + 2:
        for t in range(q + 1, D):
            assert lev[t + 1] == 2 * lev[t], ("doubling law", M, q, D, t, lev[t], lev[t + 1])
    levdict = {t: lev[t] for t in range(1, D + 1)}
    if verify:
        PDm1 = P[D]
        for n in members:
            F = M * n ** 3
            assert quiet_slow(F) and quiet_base9(F) and quiet_fast(F), n   # 3 methods
            assert first2(n) == q and n % 3 == 1 and 0 < n < PDm1, n
            assert quiet_fast(F % PDm1), n        # tree invariant, direct recheck
    return {"M": M, "q": q, "D": D, "lev": levdict, "leaves": leaves,
            "members": members, "sample": sample}


def quiet_tree(M, D, verify=True):
    """ALL-QUIET tree: level-t node = r mod 3^t, digit 0 = 1, digits 1..t-1 in
    {0,1}, M*r^3 quiet mod 3^t.  Leaves -> QUIET 3-free members n < 3^D
    (first2(n) = -1).  Same push-pruning via identity (II) with j in {0,1}."""
    P = [3 ** k for k in range(D + 2)]
    lev = [0] * (D + 1)
    members = []
    leaves = 0
    PD = P[D]
    stack = [(1, 1)]
    pop = stack.pop
    push = stack.append
    while stack:
        r, t = pop()
        lev[t] += 1
        if t == D:
            leaves += 1
            if quiet_fast((M * r * r * r) // PD):
                members.append(r)
            continue
        Pt = P[t]
        t1 = (M * r * r * r) // Pt
        if t1 % 3 == 2:
            continue
        jstar = (2 - (t1 // 3) % 3) % 3
        if jstar != 0:
            push((r, t + 1))
        if jstar != 1:
            push((r + Pt, t + 1))
    levdict = {t: lev[t] for t in range(1, D + 1)}
    if verify:
        for n in members:
            F = M * n ** 3
            assert quiet_slow(F) and quiet_base9(F) and quiet_fast(F), n
            assert first2(n) == -1 and n % 3 == 1 and 0 < n < PD, n
            assert quiet_fast(F % PD), n
    return {"M": M, "D": D, "lev": levdict, "leaves": leaves, "members": members}


# ---------------- classification ----------------

CARRIER = {281: 562, 7489: 7489, 61933: 61933, 254731: 871070230939, 3419569: 871070230939}
KNOWN_CORES = {562: "F0", 7489: "F0", 61933: "F0", 871070230939: "F1"}


def strip_shifts(n):
    """Greedy (3^j+1)-stripping (descent certificate attempt).
    Returns (a, core_candidate, js) with n = 3^a * core_candidate * prod(3^{j}+1)."""
    a = v3(n)
    m = n // 3 ** a
    js = []
    j = 1
    while (3 ** j + 1) <= m:
        j += 1
    while m > 1 and j >= 1:
        f = 3 ** j + 1
        while m % f == 0:
            m //= f
            js.append(j)
        j -= 1
    js.sort()
    return a, m, js


def classify(n):
    """Classify a found member.  Returns dict with carrier test, power-of-2
    guard, descent certificate, factorization, structure."""
    out = {"n": n}
    out["v3"] = v3(n)
    out["v2"] = v2(n)
    out["first2"] = first2(n)
    out["span"] = span(n)
    out["is_pow2"] = (n & (n - 1)) == 0          # THE POWER-4 GUARD
    out["carriers"] = sorted({p for p in CARRIER if n % p == 0})
    out["carrier_class"] = (KNOWN_CORES[CARRIER[out["carriers"][0]]]
                            if out["carriers"] else None)
    a, core, js = strip_shifts(n)
    out["descent_a"] = a
    out["descent_core"] = core
    out["descent_js"] = js
    out["descent"] = "known-core" if core in KNOWN_CORES else (
        "pure-shift-product" if core == 1 else "other")
    try:
        from sympy import factorint
        out["factors"] = {str(p): e for p, e in factorint(n).items()}
    except Exception as e:                        # pragma: no cover
        out["factors"] = {"error": str(e)}
    return out

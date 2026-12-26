#!/usr/bin/env python3
"""
KA-12 — ADVERSARIAL CENSUS: non-quiet falsifier hunt (F0/F1) via the JOINT tree.

Joint tree (3-free members):  n with v3(n)=0, M*n^3 quiet (M=4: F1, M=1: F0),
digits 0..q-1 of n in {0,1}, digit q of n = 2  (i.e. first2(n) = q).

Levels: level-t node = residue r mod 3^t with M*r^3 quiet mod 3^t and the digit
conditions on r through digit t-1.  Transition t -> t+1 fixes digit t of n:
  t < q  : j in {0,1}   (quiet digit)
  t == q : j = 2        (the first 2)
  t > q  : j in {0,1,2} (no constraint beyond first2)
Survivor: digit t of M*u^3 must be <= 1 for children u = r + j*3^t.
CORE IDENTITY (elementary):  u = r + j*3^t  =>  u^3 = r^3 + 3*r^2*j*3^t + ... 
=> u^3 ≡ r^3 (mod 3^(t+1)), so digit t of M*u^3 = digit t of M*r^3 for ALL j
(all-or-nothing).  Node is a leaf iff digit t of M*r^3 == 2.
"""
import time

# ---------------- ternary utilities ----------------

def digits3(X):
    """little-endian ternary digits"""
    ds = []
    while X:
        ds.append(X % 3)
        X //= 3
    return ds

def quiet_slow(X):
    """all ternary digits in {0,1} — reference method (digit loop)"""
    while X:
        if X % 3 == 2:
            return False
        X //= 3
    return True

def first2(X):
    """position of first ternary digit 2; -1 if quiet"""
    t = 0
    while X:
        if X % 3 == 2:
            return t
        X //= 3
        t += 1
    return -1

def span(X):
    """length of ternary expansion (top position + 1); span(0)=0"""
    s = 0
    while X:
        X //= 3
        s += 1
    return s

def v2(X):
    v = 0
    while X % 2 == 0:
        X //= 2
        v += 1
    return v

def v3(X):
    v = 0
    while X % 3 == 0:
        X //= 3
        v += 1
    return v

# fast quiet check: chunk table base 3^13
K = 13
P13 = 3 ** K
_t0 = time.time()
QTAB = bytearray(P13)
QTAB[0] = 1
for _i in range(1, P13):
    QTAB[_i] = 1 if (_i % 3 <= 1 and QTAB[_i // 3]) else 0
QTAB_BUILD = time.time() - _t0

def quiet_fast(X):
    """all ternary digits in {0,1} — chunked table method"""
    q = QTAB
    while X:
        if not q[X % P13]:
            return False
        X //= P13
    return True

def quiet_mod(X, t):
    """digits 0..t-1 of X all in {0,1}"""
    return quiet_fast(X % (3 ** t))

# ---------------- the joint tree ----------------

def joint_tree(M, q, D, want_levels=True, node_cap=None, collect_leaves=False):
    """3-free joint tree to depth D, memory-safe DFS.  Returns (members,
    level_visit_counts, leaf_info).  members = n < 3^D, n%3==1, first2(n)=q,
    M*n^3 quiet (FULL check, second-method verified).
    Levels: node at level t fixes digits 0..t-1; survivor: M*r^3 quiet mod 3^t;
    digits of r: 0..q-1 quiet, digit q = 2, beyond q: free.
    leaf_info = count of level-D nodes (or the list itself if collect_leaves)."""
    P = [3 ** k for k in range(D + 1)]
    lev = [0] * (D + 1)
    members = []
    leaflist = [] if collect_leaves else None
    # allowed digit sets per transition t -> t+1 (fixes digit t of n):
    # t<q: {0,1}; t==q: {2}; t>q: {0,1,2}
    stack = [(1, 1)]
    pop = stack.pop
    push = stack.append
    while stack:
        r, t = pop()
        lev[t] += 1
        if t == D:
            if collect_leaves:
                leaflist.append(r)
            if quiet_fast(M * r * r * r):
                members.append(r)
            continue
        Pt = P[t]
        # survivor: digit t of M*r^3 (shared by ALL children u=r+j*3^t:
        # u^3 = r^3 mod 3^(t+1)) — leaf iff == 2
        if (M * r * r * r) % (3 * Pt) >= 2 * Pt:
            continue
        if t < q:
            push((r, t + 1)); push((r + Pt, t + 1))
        elif t == q:
            push((r + 2 * Pt, t + 1))
        else:
            push((r, t + 1)); push((r + Pt, t + 1)); push((r + 2 * Pt, t + 1))
    leaves = len(leaflist) if collect_leaves else lev[D]
    # ---- Theorem A exact-doubling law: count(t+1) == 2*count(t) for t >= q+2
    if D >= q + 3:
        for t in range(q + 2, D):
            assert lev[t + 1] == 2 * lev[t], (M, q, D, t, lev[t], lev[t + 1])
    # ---- second-method verification of every member + invariants ----
    PD = P[D]
    for n in members:
        assert quiet_slow(M * n ** 3), (M, n)
        assert first2(n) == q, (n, first2(n), q)
        assert n % 3 == 1, n
        assert n < PD, n
        assert quiet_mod(M * n ** 3, D), n   # tree invariant, direct recheck
    return members, {t: lev[t] for t in range(1, D + 1)}, (leaflist if collect_leaves else leaves)

def pure_tree(M, D):
    """survivor tree with NO digit conditions: level-t = S_t(M) (3-free).
    Verifies |S_t| = 3*2^(t-2)."""
    P = [3 ** k for k in range(D + 2)]
    nodes = [1]
    lev = {1: 1}
    for t in range(1, D):
        Pt = P[t]
        Pt1 = P[t + 1]
        two = 2 * Pt
        new = []
        ap = new.append
        for r in nodes:
            if (M * r * r * r) % Pt1 >= two:
                continue
            ap(r)
            ap(r + Pt)
            ap(r + 2 * Pt)
        nodes = new
        lev[t + 1] = len(nodes)
    return lev, nodes

# ---------------- unit tests ----------------

def test_basics():
    assert quiet_fast(4) and quiet_slow(4)
    assert not quiet_fast(2) and not quiet_slow(2)
    assert first2(4) == -1            # 4 = 11_3
    assert first2(2) == 0
    assert first2(7) == 1             # 7 = 21_3
    assert first2(562) == 2           # 562 = 202211_3 (little-endian 1,1,2,2,0,2)
    assert digits3(562) == [1, 1, 2, 2, 0, 2]
    assert span(562) == 6
    assert first2(64) == 3            # 64 = 2101_3? little-endian (1,0,1,2)
    assert digits3(64) == [1, 0, 1, 2]
    # cross-check fast vs slow quiet on a range
    for X in list(range(0, 20000)) + [4 * 871070230939 ** 3]:
        assert quiet_fast(X) == quiet_slow(X)
    # 4^m quiet iff m in {0,1,4} (m<=30) — banked, re-verified
    for m in range(0, 31):
        assert quiet_fast(4 ** m) == (m in (0, 1, 4)), m
    print("test_basics OK")

def test_core_identity():
    """u = r + j*3^t => M*u^3 == M*r^3 mod 3^(t+1) (all-or-nothing engine)."""
    for M in (1, 4):
        for t in range(1, 9):
            Pt = 3 ** t
            Pt1 = 3 ** (t + 1)
            for r in range(1, Pt):
                if r % 3 == 0:
                    continue
                c = (M * r * r * r) % Pt1
                for j in (0, 1, 2):
                    u = r + j * Pt
                    cu = (M * u * u * u) % Pt1
                    assert cu == c, (M, t, r, j)   # shared digit t (all-or-nothing)
    print("test_core_identity OK (exhaustive t<=8, both M)")

def test_pure_law():
    """|S_t(M)| = 3*2^(t-2) for t>=2 — banked law, re-derived by tree."""
    for M in (1, 4):
        lev, _ = pure_tree(M, 22)
        for t in range(2, 23):
            assert lev[t] == 3 * 2 ** (t - 2), (M, t, lev[t])
    # brute-force second method to t=12
    for M in (1, 4):
        cnt = 0
        for r in range(3 ** 12):
            if r % 3 and quiet_mod(M * r ** 3 % 3 ** 12, 12):
                cnt += 1
        assert cnt == 3 * 2 ** 10, (M, cnt)
    print("test_pure_law OK (tree t<=22 both M; brute t=12: %d)" % cnt)

def test_joint_brute():
    """joint tree vs brute force, small q, both M."""
    for M in (1, 4):
        for q in (1, 2, 3, 4, 5):
            D = q + 4
            PD = 3 ** D
            brute = []
            for n in range(PD):
                if n % 3 != 1:
                    continue
                if first2(n) != q:
                    continue
                if quiet_mod(M * n ** 3, D):
                    brute.append(n)
            mem, lev, leaflist = joint_tree(M, q, D, collect_leaves=True)
            assert sorted(leaflist) == sorted(brute), (M, q, D)
            # full members among leaves:
            full = [r for r in leaflist if quiet_slow(M * r ** 3)]
            assert sorted(mem) == sorted(full)
    print("test_joint_brute OK (q=1..5, D=q+4, both M)")

def test_falsifier_facts():
    """banked facts: 871070230939 anatomy; F0 cores; 562 descendants."""
    c = 871070230939
    assert quiet_fast(4 * c ** 3)                 # F1 member
    assert first2(c) == 5
    assert span(c) == 26
    assert not quiet_fast(c ** 3)                 # NOT an F0 member
    assert 871070230939 == 254731 * 3419569
    for m in (562, 7489, 61933):
        assert quiet_fast(m ** 3), m              # F0 cores
    assert not quiet_fast(4 * 562 ** 3)           # 562 not F1
    assert first2(562) == 2 and span(562) == 6
    assert first2(7489) == 4 and span(7489) == 9
    assert first2(61933) == 2 and span(61933) == 11
    assert 653190945016 == 562 * (3 ** 19 + 1)
    assert quiet_fast(653190945016 ** 3) and not quiet_fast(653190945016)
    assert v2(653190945016) == 3
    assert 1959572833924 == 562 * (3 ** 20 + 1)
    assert quiet_fast(1959572833924 ** 3) and not quiet_fast(1959572833924)
    assert v2(1959572833924) == 2
    print("test_falsifier_facts OK")

if __name__ == "__main__":
    print(f"QTAB build: {QTAB_BUILD:.2f}s")
    test_basics()
    test_core_identity()
    test_pure_law()
    test_joint_brute()
    test_falsifier_facts()
    print("ALL UNIT TESTS PASSED")

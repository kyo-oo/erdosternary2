"""KC-01 COLLISION FINITENESS — independent library (written from scratch, before reading KA-06).

FROZEN CONVENTIONS (KC-01, my own derivation — see report §3):
  F0 := {n>=1 : n^3 quiet},  F1 := {n>=1 : 4*n^3 quiet}.  Quiet(X) := all ternary digits of X in {0,1}.
  For a member c in mode mu (mu=0 -> F0, mu=1 -> F1) the QUIET CUBE is X = c^3 (mu=0) / 4*c^3 (mu=1).
  M(c) := span(X) = number of trits of X (X < 3^M, top digit at column M-1).
  Shift identity: (3^j+1)^3 = 3^(3j) + 3^(2j+1) + 3^(j+1) + 1  -> four copies of X at
      OFFSETS O(j) = {0, j+1, 2j+1, 3j}   (consecutive gaps j+1, j, j-1: DECREASING).
  SINGLE-SHIFT CLEAN THRESHOLD: T(c) = M(c)+1:
      j >= T  =>  the four blocks [o, o+M-1] are pairwise disjoint (binding gap j-1 >= M),
                  hence c*(3^j+1) in F  (digit-wise concatenation, carry-free).
      j = M   =>  column 3M gets exactly a_{M-1}+a_0 = 1+1 = 2 with carry-in 0 (3-free cores,
                  M>=2)  =>  DEAD.  So the collision zone is Col*(c) := {j in [1, M-1] : member},
                  |Col*| <= M-1.  (This is the single-shift finiteness bound, re-derived here.)
  TWO-SHIFT: 16 copies of X at O(j1) (+) O(j2) = all 16 pairwise sums.  NESTED-CLEAN region
      (sorted a<=b): a >= M+1 and b >= 3a+M+1.  TAIL REDUCTION: b >= 3a+M+2 =>
      member(c*(3^a+1)*(3^b+1)) <=> member(c*(3^a+1)) (four disjoint copies of X1).
      PRIMARY COLLISION BOX: 1<=a<=b, a<=M, b<=3a+M+1  (finite, size sum_{a=1}^{M}(2a+M+2)
      = 2M^2+3M).
"""
import sys

def quiet(X):
    """All ternary digits of X in {0,1}. X=0 counts as quiet (empty expansion)."""
    while X:
        if X % 3 == 2:
            return False
        X //= 3
    return True

def span(X):
    """Number of trits of X (span of ternary expansion). span(0)=0."""
    s = 0
    while X:
        s += 1
        X //= 3
    return s

def digits3(X):
    """Little-endian ternary digits."""
    d = []
    while X:
        d.append(X % 3)
        X //= 3
    return d

def first2(X):
    """Position of first (lowest) ternary digit 2; -1 if quiet."""
    p = 0
    while X:
        if X % 3 == 2:
            return p
        X //= 3
        p += 1
    return -1

def Xof(n, mu):
    """The quiet-candidate cube of n in mode mu: n^3 (F0) or 4n^3 (F1)."""
    return n * n * n if mu == 0 else 4 * n * n * n

def member(n, mu):
    """Method A (big-int, direct): is n in F0 (mu=0) / F1 (mu=1)?  FULL check, exact."""
    return quiet(Xof(n, mu))

def offs(j):
    """Offsets of the four copies: O(j) = (0, j+1, 2j+1, 3j)."""
    return (0, j + 1, 2 * j + 1, 3 * j)

def shift_factor(j):
    return 3 ** j + 1

# ---------------- Method B: block convolution (independent verification algorithm) -------------
def cube_from_blocks(X, offsets):
    """Method B (independent of Method A): value and quietness of S = sum_{o in offsets} X*3^o,
    computed by digit convolution + carry normalisation (no big cube ever formed).
    Returns (value, quiet_flag).  value == sum(X*3**o for o in offsets) is cross-checked by caller."""
    a = digits3(X)
    tot = {}
    for o in offsets:
        for i, ai in enumerate(a):
            if ai:
                k = o + i
                tot[k] = tot.get(k, 0) + ai
    if not tot:
        return 0, True
    top = max(tot)
    ds = []
    carry = 0
    for p in range(top + 1):
        s = tot.get(p, 0) + carry
        ds.append(s % 3)
        carry = s // 3
    while carry:
        ds.append(carry % 3)
        carry //= 3
    v = 0
    for i in range(len(ds) - 1, -1, -1):
        v = v * 3 + ds[i]
    return v, all(d <= 1 for d in ds)

def kfold_offsets(js):
    """Multiset of 4^k offsets: all k-fold sums of O(j_i).  Order: iterated pairwise sums."""
    cur = [0]
    for j in js:
        O = offs(j)
        cur = [o1 + o2 for o1 in cur for o2 in O]
    return cur

def memberB(c, js, mu):
    """Method B membership test for n = c * prod (3^j+1):
    X_n = X * prod (3^j+1)^3 = 4^k copies of X at kfold_offsets(js).
    Returns (agrees_value, quiet_flag, value)."""
    X = Xof(c, mu)
    os_ = kfold_offsets(js)
    v, q = cube_from_blocks(X, os_)
    # cross-check the value identity: X * prod (3^j+1)^3 == sum of copies
    prod = 1
    for j in js:
        prod *= shift_factor(j) ** 3
    return v == X * prod, q, v

def v2(n):
    v = 0
    while n and n % 2 == 0:
        v += 1
        n //= 2
    return v

def is_pow2(n):
    return n >= 1 and (n & (n - 1)) == 0

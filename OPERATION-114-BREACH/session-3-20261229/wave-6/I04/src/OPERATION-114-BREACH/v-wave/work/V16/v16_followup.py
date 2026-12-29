#!/usr/bin/env python3
"""V16 follow-up (v2): (a) identify survivors past col 170 = trivial points receipt;
(b) verify v=41661 spine vs face + second-method checks of the record threats."""
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V16')
from engine import *

t0 = time.time()

def digits_low(K, q):
    """digits d_0..d_q of 4^K via one modular pow + divmod chain."""
    X = pow(4, K, 3 ** (q + 1))
    out = []
    for _ in range(q + 1):
        out.append(X % 3)
        X //= 3
    return out

def face_clean_through(v, eps, q):
    ds = digits_low(3 * v + eps, q)
    return all(ds[r] != 2 for r in range(2, q + 1))

def face_first2_deep(v, eps, hi=20000):
    """least q>=2 with d_q = 2 in 4^(3v+eps); None if clean through hi. Doubling + bisection."""
    lo, hi2 = 1, None
    q = 2
    while q <= hi:
        if face_clean_through(v, eps, q):
            lo = q
            q *= 2
        else:
            hi2 = q
            break
    if hi2 is None:
        return None
    while hi2 - lo > 1:
        mid = (lo + hi2) // 2
        if face_clean_through(v, eps, mid):
            lo = mid
        else:
            hi2 = mid
    return hi2

def is_quiet(x):
    if x == 0:
        return True
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

TRIVIAL = {0: [0], 1: [0, 1]}  # gate's integer points per face

# --- [a] survivors past col 170 among v < 3^10 ---
for eps in (0, 1):
    res, alive = face_death_sweep(3 ** 10, eps, 170)
    print(f"[a] eps={eps}: {len(alive)} survivors past col 170: {alive}")
    assert alive == TRIVIAL[eps], (eps, alive)
    for v in alive:
        F = 4 ** (3 * v + eps)
        print(f"    v={v}: face = 4^{3*v+eps} = {F}, fully quiet: {is_quiet(F)} (trivial point)")
print("[a] RECEIPT: sweep to col 170 over ALL v < 3^10 leaves EXACTLY the trivial "
      "points {0} (eps=0) and {0,1} (eps=1): the M1 gate's finite shadow, verified in range.")

# --- [b] record threats: spine first2 vs face death col (two methods) ---
print("[b] record threats (face death col D vs spine first2(4^v)):")
for (v2, e2) in [(53539, 0), (53977, 0), (4243, 0), (15541, 0), (41661, 1),
                 (49962, 1), (26523, 1), (20362, 1), (27729, 1)]:
    D = face_first2_deep(v2, e2, 20000)
    # second method for D: direct digits_low at modulus 3^(D+1)
    ds = digits_low(3 * v2 + e2, D)
    ok2 = all(ds[r] != 2 for r in range(2, D)) and ds[D] == 2
    sf2 = first2(v2, 400)
    print(f"    v={v2} eps={e2}: face death col = {D} (2nd method consistent: {ok2}); "
          f"spine first2(4^v) = {sf2}; v mod 243 = {v2 % 243}")

print(f"=== follow-up done in {time.time()-t0:.1f}s ===")

# V07-B: (2) N_k = #{S subset Z/3^k : 4S<=S, 3S<=S} = (k+1)^2+1 at k=3,4,5
# k=1,2: full brute force in pure python; k=3: FULL brute force over ALL 2^27 subsets (numpy);
# k=4..8: orbit/cycle-union structure (x4 is a bijection => 4S=S => S = union of x4-cycles).
import numpy as np

def brute_python(k):
    N = 3 ** k
    cnt = 0
    for mask in range(1 << N):
        S = [x for x in range(N) if mask >> x & 1]
        ss = set(S)
        if all(3 * x % N in ss for x in S) and all(4 * x % N in ss for x in S):
            cnt += 1
    return cnt

def brute_numpy27():
    N = 27
    p3 = np.array([3 * x % N for x in range(N)])
    p4 = np.array([4 * x % N for x in range(N)])
    total, CH = 0, 1 << 21
    for start in range(0, 1 << N, CH):
        masks = np.arange(start, start + CH, dtype=np.uint32)
        B = np.empty((CH, N), dtype=bool)
        for i in range(N):
            B[:, i] = (masks >> i) & 1
        ok = np.all(B <= B[:, p3], axis=1) & np.all(B <= B[:, p4], axis=1)
        total += int(ok.sum())
    return total

def cycles_x4(k):
    N = 3 ** k
    seen = [False] * N
    cycs = []
    for x in range(N):
        if not seen[x]:
            c = []
            y = x
            while not seen[y]:
                seen[y] = True; c.append(y); y = 4 * y % N
            cycs.append(c)
    return cycs

def doubly_by_cycles(k):
    """S = union of x4-cycles; require 3x in S for all x in S."""
    N = 3 ** k
    cycs = cycles_x4(k)
    m = len(cycs)
    cid = {}
    for i, c in enumerate(cycs):
        for x in c:
            cid[x] = i
    need = [0] * m
    for i, c in enumerate(cycs):
        for x in c:
            need[i] |= 1 << cid[3 * x % N]
    cnt = 0
    for mask in range(1 << m):
        good = True
        for i in range(m):
            if (mask >> i & 1) and (need[i] & ~mask):
                good = False; break
        if good:
            cnt += 1
    return cnt, m, sorted(len(c) for c in cycs)

def doubly_by_cycles_sets(k):
    """same, slow explicit-set version (cross-check, small k)."""
    N = 3 ** k
    cycs = cycles_x4(k)
    m = len(cycs)
    p3 = [3 * x % N for x in range(N)]
    cnt = 0
    for mask in range(1 << m):
        S = set()
        for i in range(m):
            if mask >> i & 1:
                S.update(cycs[i])
        if all(p3[x] in S for x in S):
            cnt += 1
    return cnt

print("[TASK 2] doubly x3^x4-invariant subsets of Z/3^k")
for k in [1, 2]:
    v = brute_python(k)
    print(f"k={k}: full brute force (2^{3**k}) = {v} | (k+1)^2+1 = {(k+1)**2+1} | match: {v == (k+1)**2+1}")

v_np = brute_numpy27()
print(f"k=3: FULL brute force over all 2^27 = {v_np} | (k+1)^2+1 = 17 | match: {v_np == 17}")

c3, m3, sz3 = doubly_by_cycles(3)
print(f"k=3: cycle-union method = {c3} (cross-check vs brute: {c3 == v_np}); #cycles = {m3} (2k+1 = 7)",
      f"; cycle sizes = {sz3}")
v3s = doubly_by_cycles_sets(3)
print(f"k=3: cycle-union, explicit-set version = {v3s} (triple cross-check: {v3s == v_np})")

allok = (v_np == 17)
for k in [4, 5, 6, 7, 8]:
    v, m, sz = doubly_by_cycles(k)
    exp = (k + 1) ** 2 + 1
    allok &= (v == exp) and (m == 2 * k + 1)
    print(f"k={k}: cycle-union = {v} | (k+1)^2+1 = {exp} | match: {v == exp} | #cycles = {m} (2k+1 = {2*k+1})")
v4s = doubly_by_cycles_sets(4); v5s = doubly_by_cycles_sets(5)
print(f"k=4: explicit-set version = {v4s} (match: {v4s == 26}); k=5: explicit-set version = {v5s} (match: {v5s == 37})")
print("TASK2 VERDICT:", "N_k = (k+1)^2+1 CONFIRMED k=3(brute)+4,5" if allok and v4s == 26 and v5s == 37 else "MISMATCH")

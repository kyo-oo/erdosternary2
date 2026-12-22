#!/usr/bin/env python3
# A18 (2) F2-RANK of the constraint system [3^i mod 2^k], i < L, k = 2m, L = L(m) = #ternary digits of 4^m.
# Rows j = 0..k-1 (bits), columns i = 0..L-1 (GP elements); entries bit_j(3^i mod 2^k).
import math
def f2rank(rows):
    piv = {}; rank = 0
    for rw in rows:
        cur = rw
        while cur:
            p = cur & (-cur)
            if p in piv: cur ^= piv[p]
            else: piv[p] = cur; rank += 1; break
    return rank

LOG34 = math.log(4, 3)
def Lm(m): return int(m * LOG34) + 1

print("m | k=2m | L=L(m) | rank_F2 | deficit L-rank")
for m in list(range(5, 65)):
    k = 2 * m; L = Lm(m)
    cols = [1] + [0] * (L - 1); v = 1
    for i in range(1, L):
        v = (v * 3) % (1 << k); cols[i] = v
    rows = [0] * k
    for j in range(k):
        mask = 0
        for i in range(L):
            if (cols[i] >> j) & 1: mask |= 1 << i
        rows[j] = mask
    rk = f2rank(rows)
    print(f"{m:3d} | {k:4d} | {L:3d} | {rk:4d} | {L-rk:3d}")

# rank profiles: rank of the low-k' bit-rows, for m=10,20,40 (k=20,40,80)
print("\nrank profile (rows j<k' only), L=L(m):")
for m in (10, 20, 40):
    k = 2 * m; L = Lm(m)
    cols = [1]; v = 1
    for i in range(1, L):
        v = (v * 3) % (1 << k); cols.append(v)
    rows = []
    for j in range(k):
        mask = 0
        for i in range(L):
            if (cols[i] >> j) & 1: mask |= 1 << i
        rows.append(mask)
    prof = []
    for kp in range(1, k + 1):
        prof.append(f2rank(rows[:kp]))
        if len(prof) >= 3 and len(set(prof[-3:])) == 1 and prof[-1] == L:
            print(f"  m={m} (L={L}): rank saturates at L={L} using k'>={len(prof)} rows; "
                  f"profile tail: {prof[-3:]}")
            break
    else:
        print(f"  m={m} (L={L}): rank at k'={k}: {prof[-1]} (L={L})")

# THE COUNTEREXAMPLE: full rank does NOT imply extinction — the paid point m=4
print("\ncounterexample (carries eat rank): m=4: k=8, L=6: cols 1,3,9,27,81,243 mod 256:")
cols = [3**i for i in range(6)]
rows = [sum(((cols[i] >> j) & 1) << i for i in range(6)) for j in range(8)]
print(f"  rank = {f2rank(rows)} (full = 6 = L)  YET 256 = 4^4 = 100111_3 IS clean, 256 = 2^8: "
      f"|S(6,8)| = 2 (words 000000, 100111)")

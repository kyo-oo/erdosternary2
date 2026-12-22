#!/usr/bin/env python3
"""M14 receipts part 2: (a) the 9-context table behind the fiber-split theorem;
(b) fiber gamma-pair = (h, h-1) prediction at w=12; (c) rational carry sets."""
PREC = 132; M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * inv(k2, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
USTAR = L4 // 3

print("[T] 9-context table (s=1): for parent a-bar in M_{w-1}, context")
print("    T = floor((u* a-bar mod 3^{w+1}) / 3^{w-1}) in [0,9); the two valid")
print("    children digits m (with (T + 7m) mod 3 in {0,1}) give gamma =")
print("    digit_1((T + 7m) mod 9).  Prediction: pair (floor(T/3), floor(T/3)-1 mod 3).")
u9 = USTAR % 9
tbl_ok = True
for T in range(9):
    valid = [m for m in range(3) if (T + u9*m) % 3 in (0, 1)]
    gs = [(T + u9*m) % 9 // 3 for m in valid]
    h = T // 3
    pred_ok = sorted(gs) == sorted([h, (h - 1) % 3])
    tbl_ok &= pred_ok and len(valid) == 2 and gs[0] != gs[1]
    print("    T=%d: valid m = %s, gamma pair = %s  %s"
          % (T, valid, gs, "OK" if pred_ok else "PREDICTION FAIL"))
print("    table complete: all 9 contexts split:", tbl_ok)

print("\n[F] fiber gamma-pair prediction at w = 12 (2^11 classes):")
w = 12
P1 = 3**w; P2 = 3**(w+1)
Uinv = inv(USTAR % P1, P1)
# parents: M_{w-1} by IFS
import numpy as np
A = np.zeros(1, dtype=np.int64)
for ww in range(1, w):
    raw = 3*A + (Uinv % 3**ww); wrap = (raw >= 3**ww).astype(np.int64)
    A = np.concatenate([(3*A) % 3**ww, (raw - wrap*3**ww) % 3**ww])
T = np.array([(USTAR % P2 * int(a)) % P2 // 3**(w-1) for a in A], dtype=np.int64)
# children level w
B = np.zeros(1, dtype=np.int64)
for ww in range(1, w+1):
    raw = 3*B + (Uinv % 3**ww); wrap = (raw >= 3**ww).astype(np.int64)
    B = np.concatenate([(3*B) % 3**ww, (raw - wrap*3**ww) % 3**ww])
# recompute v by direct multiply (2^12 = 4096, cheap)
V = np.array([(USTAR % P2 * int(b)) % P2 for b in B], dtype=np.int64)
g = V // 3**w
k1 = B % 3**(w-1)
order = np.lexsort((g, k1)); ks = k1[order]; gs = g[order]; ksort = ks[order]
pairs_ok = 0; tot = 0
for i in range(0, len(ks), 2):
    assert ks[i] == ks[i+1]
    Tbar = int((USTAR % P2 * int(ks[i])) % P2 // 3**(w-1))
    h = Tbar // 3
    if sorted([int(gs[i]), int(gs[i+1])]) == sorted([h, (h-1) % 3]): pairs_ok += 1
    tot += 1
print("    fibers matching predicted pair (h, h-1 mod 3): %d / %d" % (pairs_ok, tot))

print("\n[R] exact rational carry sets:")
def rat_carries(p, q):
    iq = inv(q, 3); seen = {0}; fr = [0]
    while fr:
        nf = []
        for kk in fr:
            for d in (0, 1, 2):
                t = kk + d*p; e = (t*iq) % 3; k2 = (t - e*q)//3
                if k2 not in seen: seen.add(k2); nf.append(k2)
        fr = nf
    return sorted(seen)
for (p, q) in [(1,2), (-1,2), (2,1), (1,7), (5,2)]:
    print("    C(%d/%d) = {%s}" % (p, q,
          ", ".join("%d/%d" % (kk, q) for kk in rat_carries(p, q))))
print("\nDONE")

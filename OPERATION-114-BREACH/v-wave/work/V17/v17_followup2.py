#!/usr/bin/env python3
"""V17 follow-up 2: corrected repunit face-class check (cols 2..t+1 per level t),
frontier-digit streams along the repunit branch (the dodge pattern), negative-lattice summary."""
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V17')
from engine import *
t0 = time.time()

print("[a2-fixed] repunit class r_t on each tree, CORRECT level bounds:")
for eps in (0, 1):
    ok = 0; bad = []
    for t in range(1, 62):
        r = (3 ** t - 1) // 2
        X = pow(4, 3 * r + eps, 3 ** (t + 2))
        clean = all((X // 3 ** q) % 3 != 2 for q in range(2, t + 2))
        if clean:
            ok += 1
        else:
            bad.append(t)
    print(f"    eps={eps}: 4^(3 r_t + eps) clean through col t+1 for t=1..61: {ok}/61; failures: {bad}")
ok = 0; bad = []
for t in range(1, 41):
    r = (3 ** t - 1) // 2
    X = pow(4, r, 3 ** (t + 2))
    clean = all((X // 3 ** q) % 3 != 2 for q in range(1, t + 2))
    if clean: ok += 1
    else: bad.append(t)
print(f"    spine: 4^(r_t) clean through col t+1 for t=1..40: {ok}/40; failures: {bad}")

print("[frontier] dodge pattern along the repunit branch (frontier digit D_t = col t+2 digit")
print("           of 4^(3 r_t + eps); branch survives via digit 1 whenever D_t != 1):")
for eps in (0, 1):
    Ds = []
    for t in range(0, 40):
        r = (3 ** t - 1) // 2 if t > 0 else 0
        X = pow(4, 3 * r + eps, 3 ** (t + 3))
        Ds.append((X // 3 ** (t + 2)) % 3)
    print(f"    eps={eps}: D_t (t=0..39) = {Ds}")

print(f"=== done in {time.time()-t0:.1f}s ===")

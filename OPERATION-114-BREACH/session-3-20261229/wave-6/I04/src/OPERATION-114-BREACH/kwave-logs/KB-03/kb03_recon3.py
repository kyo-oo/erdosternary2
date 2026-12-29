#!/usr/bin/env python3
# KB-03 recon3: B-only counts (no A-condition): #{v mod 3^(3p+1) : 4^(3v+1) quiet mod 3^(3p+3)}
# via direct enumeration over exponents e = 3v+1 (e = 1 mod 3), p = 1..4.
# Also: A∧B vs B-only ratio, and exact per-column survival chains for p=3,4.
import time

def T(t): return 3**t
def dig(X, p): return (X // T(p)) % 3
def quiet_mod(X, t):
    for i in range(t):
        if X % 3 == 2: return False
        X //= 3
    return True

for p in (1, 2, 3, 4):
    t0 = time.time()
    V = T(3*p+1); MB = T(3*p+3)
    cnt = 0
    # e = 3v+1 for v in [0, V): e in {1, 4, ..., 3V-2}
    for v in range(V):
        e = pow(4, 3*v+1, MB)
        if quiet_mod(e, 3*p+3):
            cnt += 1
    print(f"p={p}: B-only survivors (v mod 3^{3*p+1}) = {cnt}   [{time.time()-t0:.1f}s]")

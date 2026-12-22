#!/usr/bin/env python3
# A01 census — no_clean_u_star_multiple check: max rho(n) = first dirty digit of n*u*
# over n < 2*10^6 (I29 receipt: record 29 at n = 822643 for n < 10^6). Independent.
def v3(n):
    v = 0
    while n and n % 3 == 0: n //= 3; v += 1
    return v
def ustar_log(Q):
    M = 3**Q; s = 0
    for i in range(1, 5*Q):
        v = v3(i); q = i // 3**v; e = i - 1 - v
        if e >= Q: continue
        t = 3**e * pow(q, -1, M) % M
        s = (s - t) % M if i % 2 == 0 else (s + t) % M
    return s
U = ustar_log(50); M = 3**50
best = -1; bn = 0; hist = {}
mile = {}
import time
t0 = time.time()
for n in range(1, 2_000_001):
    x = n * U % M
    r = 0
    while x:
        x, d = divmod(x, 3)
        if d == 2:
            if r > best: best, bn = r, n
            hist[r] = hist.get(r, 0) + 1
            break
        r += 1
    else:
        best, bn = 50, n   # clean through 50 digits (would be sensational)
    if n in (1000, 10**4, 10**5, 10**6, 2*10**6):
        mile[n] = (best, bn)
print(f"u*-census n<2e6 done in {time.time()-t0:.1f}s")
print(f"milestones (n : (max_rho, argmax)): {mile}")
print(f"I29 receipt check: rho(822643) == 29: ", end="")
x = 822643 * U % M; r = 0
while True:
    x, d = divmod(x, 3)
    if d == 2: print(r); break
    r += 1
print(f"max rho over n<2e6 = {best} at n = {bn}")
print(f"growth: log_(3/2)(n) at n=2e6 ~ {__import__('math').log(2e6, 1.5):.1f} — max rho "
      f"grows like log_(3/2) (heuristic; rho unbounded = D1 not finitely tableable)")
top = sorted(hist.items(), reverse=True)[:8]
print(f"top rho values (rho:count): {top}")

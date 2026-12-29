#!/usr/bin/env python3
"""KE-01 walk-law second method (Task 2 cross-reference).

For EVERY K = 3v+sigma in the sweep (v = 5..VMAX, sigma in {0,1}):
compute the forbidden-trit walk (KD-01 Final Collision Theorem):
  j*_sigma(t, mu) = (2 - d_{t+2}(4^{3mu+sigma})) mod 3,  mu = m mod 3^t
  t* = first t with trit_t(m) == j*_sigma(t, m mod 3^t)
  predicted kill column = t* + 2
and assert it equals the engine's direct first2(4^K). This is an
independent algorithm (LTE-derived class arithmetic vs modular pow).
"""
import time, pickle

P = "/home/z/breach-reports/K-work/KE-01/"
POW3 = [1] * 80
for j in range(1, 80):
    POW3[j] = POW3[j - 1] * 3

with open(P + "results.pkl", "rb") as f:
    D = pickle.load(f)
VMAX = D["VMAX"]; q0 = D["q0"]; q1 = D["q1"]

cache = {}
cache_miss = 0

def jstar(t, sig, mu):
    global cache_miss
    key = (t, sig, mu)
    r = cache.get(key)
    if r is None:
        d = (pow(4, 3 * mu + sig, POW3[t + 3]) // POW3[t + 2]) % 3
        r = (2 - d) % 3
        cache[key] = r
        cache_miss += 1
    return r

def walk_kill(m, sig, tmax=58):
    mu, t, mt = 0, 0, m % 3
    while t <= tmax:
        if mt == jstar(t, sig, mu):
            return t + 2
        mu += mt * POW3[t]
        t += 1
        mt = (m // POW3[t]) % 3
    return -2

t0 = time.time()
mismatch = 0
nchecked = 0
first_mismatches = []
for v in range(5, VMAX + 1):
    for sig, arr in ((0, q0), (1, q1)):
        w = walk_kill(v, sig)
        q = arr[v]
        nchecked += 1
        if not (w == q or (w == -2 and q == -1)):
            mismatch += 1
            if len(first_mismatches) < 10:
                first_mismatches.append((v, sig, w, q))
t1 = time.time()

print(f"walk-law verification on ALL K in sweep: checked={nchecked} mismatches={mismatch}")
print(f"cache size={len(cache)} cache_misses={cache_miss} time={t1-t0:.1f}s")
for fm in first_mismatches:
    print("MISMATCH:", fm)

# explicit KD-01 C2-style block: all m in 0..1200 both faces (their range)
bad2 = 0
for m in range(0, 1201):
    for sig in (0, 1):
        w = walk_kill(m, sig)
        K = 3 * m + sig
        # direct:
        R = pow(4, K, POW3[62]); q = -1
        for p in range(61):
            if (R // POW3[p]) % 3 == 2:
                q = p; break
        if not (w == q or (w == -2 and q == -1)):
            bad2 += 1
print(f"KD-01 C2 re-verification m=0..1200 both faces: {2402-bad2}/2402 agreement (sentinel-aligned)")
print("WALK SECOND METHOD:", "PASS" if mismatch == 0 and bad2 == 0 else "FAIL")

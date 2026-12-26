#!/usr/bin/env python3
# KC-05 Phase B — exhaustive enumeration of 3-free F1 members.
#   T = 8, 12 : PURE BRUTE FORCE (every n < 3^T, 3-free, quiet(4n^3)) — second method.
#   T = 14, 18: tree prefilter (n in S1_{T+2} with n < 3^T, necessary condition
#               because a member has 4n^3 quiet, hence quiet mod 3^{T+2}),
#               then full arbiter quiet(4n^3) with double arbiter check.
# Also: full member counts including 3^a multiples; all-found-members-are-quiet check.
import time, pickle
WORK = "/home/z/breach-reports/K-work/KC-05/"
S = pickle.load(open(WORK + "S1_levels.pkl", "rb"))

def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def quiet9(x):
    while x:
        if x % 9 > 4:
            return False
        x //= 9
    return True

def members_brute(T):
    """Independent second method: no tree, no prefilter."""
    B = 3 ** T
    out = []
    for n in range(1, B):
        if n % 3 == 0:
            continue
        v = 4 * n * n * n
        if quiet(v):
            assert quiet9(v)                      # double arbiter
            out.append(n)
    return out

def members_prefiltered(T):
    arr = S[T + 2]
    B = 3 ** T
    cand = [n for n in arr if 0 < n < B]
    out = []
    for n in cand:
        v = 4 * n * n * n
        if quiet(v):
            assert quiet9(v)                      # double arbiter
            out.append(n)
    return sorted(out), len(cand)

t0 = time.time()
results = {}
for T in (8, 12):
    t1 = time.time()
    mb = members_brute(T)
    mp, ncand = members_prefiltered(T)
    assert mb == mp, (T, set(mb) ^ set(mp))
    results[T] = mb
    print(f"T={T:2d}: brute == prefiltered ({len(mb)} members, {ncand} candidates) "
          f"[{time.time()-t1:.1f}s]")
for T in (14, 18):
    t1 = time.time()
    mp, ncand = members_prefiltered(T)
    results[T] = mp
    print(f"T={T:2d}: prefiltered enumeration: {len(mp)} 3-free members "
          f"({ncand} candidates passed S1_{T+2}) [{time.time()-t1:.1f}s]")

# nested consistency: lists are cumulative prefixes of each other
for (a, b) in ((8, 12), (12, 14), (14, 18)):
    la, lb = results[a], results[b]
    assert la == [m for m in lb if m < 3 ** a], (a, b)

# every found member is itself quiet (census claim at these depths; falsifier 871070230939 > 3^18)
for T in (8, 12, 14, 18):
    bad = [m for m in results[T] if not quiet(m)]
    assert bad == [], (T, bad)
print("all members at T=8,12,14,18 are QUIET (falsifier 871070230939 = %.3e > 3^18 = %.3e)"
      % (871070230939, 3 ** 18))

# family presence: r_t (t<=T) and p_t (3<=t<=T-1) must all be there
def r_family(m):
    x = 2 * m + 1; t = 0
    while x % 3 == 0: x //= 3; t += 1
    return t if x == 1 else None
def p_family(m):
    x = m - 1; t = 0
    while x % 3 == 0: x //= 3; t += 1
    return t if x == 1 else None

for T in (14, 18):
    mem = set(results[T])
    for t in range(2, T + 1):
        assert (3 ** t - 1) // 2 in mem, ("missing r", t)
    for t in range(3, T):
        assert 3 ** t + 1 in mem, ("missing p", t)
    print(f"T={T}: all-ones r_2..r_{T} and one-plus p_3..p_{T-1} present "
          f"({sum(1 for m in mem if r_family(m))} r-members, "
          f"{sum(1 for m in mem if p_family(m))} p-members)")

# totals including 3^a multiples
for T in (14, 18):
    B = 3 ** T
    tot = 0
    for m in results[T]:
        x = m
        while x < B:
            tot += 1
            x *= 3
    print(f"T={T}: total F1 members < 3^{T} (incl. 3^a multiples) = {tot} "
          f"(3-free: {len(results[T])})")

with open(WORK + "members.pkl", "wb") as f:
    pickle.dump({T: results[T] for T in (8, 12, 14, 18)}, f)
print("elapsed %.1f s" % (time.time() - t0))

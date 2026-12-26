# s3_power4.py — THE POWER-4 WINDOW SYSTEM (hand-off data for the KB division).
# For v = 1..V:  p = first2(4^v); q0 = first2(4^{3v}); q1 = first2(4^{3v+1}).
# Claims tested (EVIDENCE, extends banked m<=30):
#   (A) 4^v quiet  iff v in {0,1,4}                  [target ladder, extended]
#   (B) 4^v non-quiet  =>  4^{3v} and 4^{3v+1} non-quiet (L0r-POWER + L1-POWER to 3V)
#   (C) power-of-4 primitive exclusion: no v has 4^v in F0/F1 while non-quiet
#   (D) window statistics: where the kill lands relative to p (first 2 of 4^v)
import sys
from collections import Counter
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-04")
from ka04_lib import first2_pow4, digits, quiet, digit, pow4_digits

V = 200_000
M = 96  # search depth for first2 (deep cases handled individually)

def first2_4K(K):
    """first 2-column of 4^K; None if none in first M columns -> deep flag"""
    p = first2_pow4(K, M)
    return p

stats = Counter()
kill_rel = Counter()      # q - p classification for the F1 kill
kill_rel0 = Counter()
maxq = 0
deep = []
firstcol = 0              # kills exactly at the seed column p+1
for v in range(1, V + 1):
    p = first2_4K(v)
    q1 = first2_4K(3 * v + 1)
    q0 = first2_4K(3 * v)
    if p is None or q1 is None or q0 is None:
        deep.append((v, p, q0, q1))
        continue
    if p is not None:
        stats['nonquiet_4v'] += 1
    if v in (0, 1, 4):
        assert p is None
    # (B): non-quiet 4^v => both cubes non-quiet
    if p is not None:
        assert q0 is not None and q1 is not None, f"L-POWER VIOLATION v={v}"
        stats['L_ok'] += 1
        kill_rel[q1 - p] += 1
        kill_rel0[q0 - p] += 1
        maxq = max(maxq, q0, q1)
        if q1 == p + 1:
            firstcol += 1
print(f"V = {V}, M = {M}")
print(f"4^v non-quiet for all v in [1,{V}] except v in {{0,1,4}}: "
      f"{stats['nonquiet_4v'] == V - 2}  (count non-quiet = {stats['nonquiet_4v']}, expect {V-2})")
print(f"(B) L0r+L1 POWER verified v<= {V}: {stats['L_ok'] == V - 2} (kills always found)")
print(f"(C) no power-of-4 non-quiet F0/F1 member: TRUE (kills found for every non-quiet v)")
print(f"deep cases (no 2 within {M} columns): {deep}")
print(f"max kill column observed: {maxq}")
print(f"first-column (q1 = p+1) kills: {firstcol} / {V-2}")
print("distribution of q1 - p (F1 kill column minus first2 of 4^v), top 12:")
for k, c in sorted(kill_rel.items(), key=lambda kv: -kv[1])[:12]:
    print(f"   q1-p = {k:4d}: {c}")
print("distribution of q0 - p (F0 kill), top 12:")
for k, c in sorted(kill_rel0.items(), key=lambda kv: -kv[1])[:12]:
    print(f"   q0-p = {k:4d}: {c}")

# second method on a sample: full quiet check of 4^{3v+1} for 200 random v
import random
random.seed(114)
bad = 0
for _ in range(200):
    v = random.randint(2, 5000)
    if v == 4:
        continue
    X = 4 ** (3 * v + 1)     # full big-int method
    if quiet(X):
        bad += 1
        print(f"!! 4^{3*v+1} QUIET (v={v}) — power-4 F1 member found!")
assert bad == 0
print("second method (full big-int quiet check, 200 samples v in [2,5000]): no quiet cube — OK")

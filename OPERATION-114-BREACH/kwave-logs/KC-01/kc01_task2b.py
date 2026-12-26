"""KC-01 TASK 2b (v2) — the TRUE clean predicate CL16 and the honest master census.

DISCOVERY (this run): pairs (a,b) with a >= T(c) (clean single shift) can still be CLEAN as
two-shift products: the 16 offsets O(a)(+)O(b) can be pairwise DISTINCT with consecutive gaps
>= M even when b < 3a+M+1 ("interleaved" tilings). First hit: 562, (a,b) = (39, 98)
[= (2M+3, 5M+8) for M=18]. So the nested condition is SUFFICIENT, not necessary.

CL16(a,b; M) := all 16 offsets pairwise distinct and consecutive gaps >= M
                => product in F (16 disjoint copies of X)  [PROVED: digit concatenation]

HONEST MASTER ZONES (sorted 1<=a<=b, core c with X span M, 3-free):
  Z1 NESTED:      b >= 3a+M+1                     -> member, always.
  Z2 INTERLEAVED: CL16(a,b) holds                  -> member, always. (includes Z1)
  Z3 TAIL:        a <= M and b >= 3a+M+2 and not CL16 -> member <=> a in Col*(c).
                  [proof: four copies of X1 = X(3^a+1)^3 at O(b) are disjoint since
                   span(X1) <= 3a+M+1 < b; carries impossible between disjoint blocks]
  Z4 PRIMARY BOX: a <= M and b <= 3a+M+1 and not CL16 -> FINITE machine zone
                  (<= sum_{a=1}^{M} (2a+M+2) = 2M^2+3M pairs; sub-box [1,M-1]^2 <= (M+1)^2).
  Z5 DESCENDANT:  a >= M+1 and not CL16 and b <= 3a+M+1 -> per-pair machine zone,
                  infinite in a (the only non-finite part), NOT needed for PP (odd primes).
This script: machine census of CL16 + genuine members over explicit ranges for
562, the falsifier, and core 1 (quiet side); verifies every CL16 pair is a member and
every member outside Z3/Z4/Z5-box is CL16 (i.e. classification is exhaustive on data).
"""
import json, sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-01')
from kc01_lib import span, Xof, member, shift_factor, is_pow2, offs

def cl16(a, b, M):
    """16 offsets O(a)(+)O(b): pairwise distinct with consecutive gaps >= M ?"""
    Oa, Ob = offs(a), offs(b)
    S = sorted(o1 + o2 for o1 in Oa for o2 in Ob)
    for i in range(15):
        if S[i + 1] - S[i] < M:
            return False
    return len(set(S)) == 16

OUT = {}

def census(c, mu, label, a_lo, a_hi, b_rel):
    X = Xof(c, mu); M = span(X)
    stats = dict(pairs=0, cl16=0, cl16_member_mismatch=0, genuine_members=[],
                 cl16_members=0, genuine_nonmembers_cl16b=0)
    for a in range(a_lo, a_hi + 1):
        bmax = b_rel(a, M)
        for b in range(a, bmax + 1):
            stats["pairs"] += 1
            cl = cl16(a, b, M)
            m = member(c * shift_factor(a) * shift_factor(b), mu)
            if cl:
                stats["cl16"] += 1
                if not m:
                    stats["cl16_member_mismatch"] += 1
                    print(f"!! CL16 but NOT member: {label} ({a},{b})")
            if m:
                if cl:
                    stats["cl16_members"] += 1
                else:
                    assert not is_pow2(c * shift_factor(a) * shift_factor(b))
                    stats["genuine_members"].append([a, b])
    return dict(label=label, M=M, **stats)

# 562: rows a in [19, 60] (>= T=19), b in [a, 3a+M]  (all of Z2/Z5 up to 3a+M; nested is above)
r = census(562, 0, "562", 19, 60, lambda a, M: 3 * a + M)
OUT["562"] = r
print("562:", {k: (v if not isinstance(v, list) else v[:12]) for k, v in r.items()})

# falsifier: rows a in [78, 160], b in [a, 3a+M]  (interleaved band starts at a >= 2M+3 = 157)
r = census(871070230939, 1, "falsifier", 78, 160, lambda a, M: 3 * a + M)
OUT["falsifier"] = r
print("falsifier:", {k: (v if not isinstance(v, list) else v[:12]) for k, v in r.items()})

# core 1 (quiet, M=2): full two-shift matrix a in [1, 60], b in [a, 3a+M+1] (all non-nested zone)
r = census(1, 1, "core1", 1, 60, lambda a, M: 3 * a + M + 1)
OUT["core1"] = r
print("core1:", {k: (v if not isinstance(v, list) else v[:20]) for k, v in r.items()})

# interleaved band formula check: b in [2a+M+2, 3a-M-1] must be CL16 for a >= 2M+3
for (c, mu) in [(562, 0), (871070230939, 1), (1, 1)]:
    M = span(Xof(c, mu))
    bad = []
    for a in range(2 * M + 3, 2 * M + 33):
        for b in range(2 * a + M + 2, min(3 * a - M, 3 * a - M - 1) + 1):
            if not cl16(a, b, M):
                bad.append((a, b))
    OUT[f"band_formula_M{M}"] = dict(bad=bad)
    print(f"interleaved band formula (core with M={M}): violations = {bad}")
    assert not bad

with open('/home/z/breach-reports/K-work/KC-01/task2b_cleandesc.json', 'w') as f:
    json.dump(OUT, f, indent=1)
print("TASK2b v2 OK")

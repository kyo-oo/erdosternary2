"""Part 3: check the earlier campaigns' specific claims (independent code)."""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE")
from engine import quiet, first2, supp2, digits

def span(x):
    return len(digits(x))

print("=== Claim: F_0 contains 562, 7489, 61933, 562*(3^19+1), 562*(3^20+1) ===")
for n in [562, 7489, 61933, 562 * (3 ** 19 + 1), 562 * (3 ** 20 + 1)]:
    print(f"  n={n}: quiet(n^3)={quiet(n**3)}  -> {'MATCH' if quiet(n**3) else 'MISMATCH'}; span(n^3)={span(n**3)}")

print("\n=== Claim: F_1 contains 871070230939 = 254731*3419569, first2=5, supp2={5,6,9,10,19,21} ===")
n = 871070230939
print(f"  254731*3419569 = {254731*3419569} -> {'MATCH' if 254731*3419569 == n else 'MISMATCH'}")
print(f"  quiet(4n^3) = {quiet(4*n**3)} -> {'MATCH' if quiet(4*n**3) else 'MISMATCH'}")
print(f"  first2(n) = {first2(n)} -> {'MATCH' if first2(n)==5 else 'MISMATCH'}")
print(f"  supp2(n) = {sorted(supp2(n))} -> {'MATCH' if supp2(n)=={5,6,9,10,19,21} else 'MISMATCH'}")
print(f"  span(4n^3) = {span(4*n**3)} (brief: 77 -> T=78)")
print(f"  3^24 < n < 3^26 : {3**24 < n < 3**26}")
# the shift threshold for this core: clean iff j >= 78?
M = span(4 * n ** 3)
cl = [j for j in range(0, M + 2) if quiet(4 * (n * (3 ** j + 1)) ** 3)]
print(f"  clean shifts j in [0,{M+1}]: {cl}")

print("\n=== Threshold law T = M+1 for the three F_0 non-quiet cores (clean iff j>=M+1, j<=M+1) ===")
for c in [562, 7489, 61933]:
    M = span(c ** 3)
    cl = [j for j in range(0, M + 2) if quiet((c * (3 ** j + 1)) ** 3)]
    print(f"  c={c}: M={M} clean j: {cl}  (brief T={ {562:19, 7489:26, 61933:32}[c] })")

print("\n=== Claim: F_1 contains {4, 13, 28, 40, 82, 121, 244} ===")
for c in [4, 13, 28, 40, 82, 121, 244]:
    print(f"  c={c}: quiet(4c^3)={quiet(4*c**3)}; quiet(c^3)={quiet(c**3)}")

print("\n=== Powers of 2: F_1 ∩ 2^N and F_0 ∩ 2^N, 2^k, k in [0, 6000] ===")
F1p = []; F0p = []
for k in range(0, 6001):
    n = 1 << k
    if quiet(4 * n ** 3):
        F1p.append(k)
    if quiet(n ** 3):
        F0p.append(k)
print(f"  F_1 ∩ 2^N (exponents k): {F1p}  -> {n if False else ''}{'MATCH' if F1p == [0, 2] else 'MISMATCH'} (brief {1,4})")
print(f"  F_0 ∩ 2^N (exponents k): {F0p}  -> {'MATCH' if F0p == [0] else 'MISMATCH'} (brief {1})")

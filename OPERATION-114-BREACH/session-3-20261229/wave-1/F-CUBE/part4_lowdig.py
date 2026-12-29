import sys, json
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE")
from engine import quiet, digits
# depth-3 residues mod 27 for 3-free n
for eps in (0, 1):
    ok = [n for n in range(1, 27, 3) if quiet((4 ** eps) * n ** 3 % 27)]
    print(f"eps={eps}: 3-free n mod 27 with 4^eps n^3 mod 27 quiet: {ok}")
# check against census
D = json.load(open("census16.json"))
for eps, key in ((0, "F0"), (1, "F1")):
    bad = [n for n in D[key] if n % 3 and (n % 27) not in [1, 10, 13, 22] and True]
    allowed = {0: {1, 10, 13, 22}, 1: {1, 4, 10, 13}}[eps]
    bad = [n for n in D[key] if n % 3 and n % 27 not in allowed]
    print(f"eps={eps}: census members (3-free) with n mod 27 outside allowed set: {len(bad)}")
# Is 22 in F_1?  Is 4 in F_0?
print("22 in F_1:", 22 in set(D["F1"]), "| 4 in F_0:", 4 in set(D["F0"]), "| 22 in F_0:", 22 in set(D["F0"]))
# 4^m: y_1 in {0,1} iff m not ≡ 2 mod 3 -- check m<=60
print("4^m mod 9 in {1,4} iff m%3!=2 (m<=60):", all(((4**m) % 9 in (1, 4)) == (m % 3 != 2) for m in range(1, 61)))

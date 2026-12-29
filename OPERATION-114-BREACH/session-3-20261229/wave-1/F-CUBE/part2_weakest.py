import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE")
from engine import quiet, first2, digits
def tri(x):
    return "".join(str(d) for d in reversed(digits(x))) or "0"
# (1) brief's weaker hypothesis: Y_q^3 quiet mod 3^p AND Y_q^3 < 3^{p+1} (no carry into column p+1) -- not sufficient
print("Counterexample to 'Yq^3 quiet mod 3^p + no carry into p+1 => forced at p+1':")
for Y in range(1, 2000):
    p = first2(Y)
    if p is None or p == 0 or Y % 3 == 0: continue
    Yq = Y % 3 ** p; A = Yq ** 3
    if quiet(A % 3 ** p) and A < 3 ** (p + 1) and first2(Y ** 3) != p + 1:
        print(f"  Y={Y}={tri(Y)}_3 p={p} Yq={Yq}={tri(Yq)}_3 Yq^3={A}={tri(A)}_3 ; Y^3={tri(Y**3)}_3 first2(Y^3)={first2(Y**3)}")
        print(f"     digit {p} of Yq^3 = {(A//3**p)%3}  (brief hyp holds: Yq^3 mod 3^{p}={tri(A%3**p)}_3 quiet, Yq^3={A} < 3^{p+1}={3**(p+1)})")
        break
# (2) H3 holds but H2 fails (Case A with A//3^{p+1} == 0 mod 3): show H3 alone insufficient
print("\nInstances where (H3) A//3^{p+1} ≡ 0 (mod 3) holds but first2 != p+1 (H2 fails):")
cnt = 0
for Y in range(1, 3001):
    if Y % 3 != 1: continue
    p = first2(Y)
    if p is None or p == 0: continue
    Yq = Y % 3 ** p
    for eps in (0, 1):
        A = 4 ** eps * Yq ** 3
        if (A // 3 ** (p + 1)) % 3 == 0 and first2(4 ** eps * Y ** 3) != p + 1:
            cnt += 1
            if cnt <= 3:
                print(f"  Y={Y} eps={eps} p={p} Yq={Yq} first2(Z)={first2(4**eps*Y**3)}")
print(f"  total such instances in range: {cnt}")
# (3) H2 alone insufficient: Case C instances count (quiet mod 3^{p+1} but not forced)
cntC = 0
for Y in range(1, 3001):
    if Y % 3 != 1: continue
    p = first2(Y)
    if p is None or p == 0: continue
    Yq = Y % 3 ** p
    for eps in (0, 1):
        A = 4 ** eps * Yq ** 3
        if quiet(A % 3 ** (p + 1)) and first2(4 ** eps * Y ** 3) != p + 1:
            cntC += 1
print(f"\n(H2)-only insufficient: Case C instances in range: {cntC}; smallest example Y=4^3=64 eps=1: 4*(64 mod 27)^3=4000, 4000 mod 81={tri(4000%81)}_3 quiet, 4000//81={4000//81}, first2(4*64^3)={first2(4*64**3)}")

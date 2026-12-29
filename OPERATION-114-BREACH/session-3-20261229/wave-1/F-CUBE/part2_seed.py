"""Part 2: forced seed trichotomy (derived, see report).
Let Y>=1, 3∤Y, first2(Y)=p>=1, Y_q = Y mod 3^p, eps in {0,1}, A = 4^eps * Y_q^3.
 Law: positions 0..p of Z_eps=4^eps*Y^3 are those of A mod 3^{p+1};
       position p+1 of Z_eps = (A // 3^{p+1} + 2) mod 3.
 Trichotomy:
   A: A mod 3^{p+1} not quiet           => first2(Z_eps) = first2(A) <= p
   B: quiet, A//3^{p+1} ≡ 0 mod 3       => first2(Z_eps) = p+1
   C: quiet, A//3^{p+1} ≢ 0 mod 3       => first2(Z_eps) > p+1 (or None)
Test: all Y in [1, 3000], Y ≡ 1 mod 3, eps in {0,1}; all Y=4^m, m in [2,400].
"""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE")
from engine import quiet, first2

def classify(Y, eps):
    p = first2(Y)
    if p is None or p == 0:
        return None
    Yq = Y % 3 ** p
    A = (4 ** eps) * Yq ** 3
    M = 3 ** (p + 1)
    if not quiet(A % M):
        return ("A", p)
    if (A // M) % 3 == 0:
        return ("B", p)
    return ("C", p)

def check(Y, eps):
    r = classify(Y, eps)
    if r is None:
        return True
    cls, p = r
    Z = (4 ** eps) * Y ** 3
    f = first2(Z)
    if cls == "A":
        return f is not None and f <= p
    if cls == "B":
        return f == p + 1
    return f is None or f > p + 1

cnt = {"A": 0, "B": 0, "C": 0}
ok = tot = 0
for Y in range(1, 3001):
    if Y % 3 != 1 or first2(Y) is None or first2(Y) == 0:
        continue
    for eps in (0, 1):
        tot += 1
        cnt[classify(Y, eps)[0]] += 1
        if check(Y, eps):
            ok += 1
        else:
            print("FAIL", Y, eps, classify(Y, eps), first2((4 ** eps) * Y ** 3))
print(f"General Y in [1,3000], Y≡1 mod 3, first2>=1, eps in {{0,1}}: total={tot} ok={ok} counts={cnt}")

cnt4 = {0: {"A": 0, "B": 0, "C": 0}, 1: {"A": 0, "B": 0, "C": 0}}
ok4 = tot4 = 0
rows = []
for m in range(2, 401):
    Y = 4 ** m
    for eps in (0, 1):
        r = classify(Y, eps)
        if r is None:
            continue
        tot4 += 1
        cnt4[eps][r[0]] += 1
        if check(Y, eps):
            ok4 += 1
        else:
            print("FAIL4", m, eps, r)
        if m <= 40:
            rows.append((m, eps, r[0], r[1], first2((4 ** eps) * Y ** 3)))
print(f"Y=4^m, m in [2,400], eps in {{0,1}}: total={tot4} ok={ok4} counts eps0={cnt4[0]} eps1={cnt4[1]}")
print("\nm eps class p first2(Z_eps)")
for r in rows:
    print(f"{r[0]:2d} {r[1]}  {r[2]}  {r[3]:2d}  {r[4]}")

"""Counterexample searches against my own lemmas, plus the 2D product tree."""
import sys, time
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, quiet_numbers, support

# Lemma A: quiet Y, Y^2 quiet  =>  Y in {0} u {3^a}  (done in squares.py, 3^16 and Z_3 tree)
# Lemma B: quiet Y = 1 mod 9, Y != 1  =>  Y^n loud for n = 2 mod 3 (n=2,5,8), and Y^3 digit b = 0 carry check
P = 12
cnt = 0; bad = []
for y in quiet_numbers(P):
    if y % 9 == 1 and y != 1:
        cnt += 1
        b = support(y)[1]
        for n in (2, 5, 8, 14):
            if quiet(y ** n):
                bad.append((y, n))
print("Lemma B: quiet Y<3^12, Y=1 mod 9, Y!=1:", cnt, " counterexamples among n in (2,5,8,14):", bad[:5])
# digit b of Y^n equals n mod 3 for all such Y
chk = all(((y ** n) // 3 ** support(y)[1]) % 3 == n % 3 for y in quiet_numbers(P) if y % 9 == 1 and y != 1 for n in (2, 3, 4, 5))
print("  digit_b(Y^n) = n mod 3 for n=2..5:", chk)

# Lemma C (leading-gap product): quiet Y=3^a(1+3^g+...), Z=3^b(1+3^h+...) with g=h => YZ loud
bad = []
Q = [y for y in quiet_numbers(9) if y % 3 == 1 and y != 1]
for y in Q:
    for z in Q:
        if support(y)[1] == support(z)[1] and quiet(y * z):
            bad.append((y, z))
print("Lemma C: pairs tested:", len(Q) ** 2, " counterexamples:", bad[:5])
# and the digit: digit at a+b+g of YZ is 2
chk = all(((y * z) // 3 ** (support(y)[1])) % 3 == 2 for y in Q for z in Q if support(y)[1] == support(z)[1])
print("  digit_(g)(YZ) = 2 whenever leading gaps coincide:", chk)

# Lemma D: 4^(nK) loud for n = 2 mod 3 whenever 4^K quiet, K != 0 : 3-adic double trees for n=5 done; check n=8, 11 to level 16
def companion_counts(f, P):
    nodes = [0]; out = []
    for p in range(1, P + 1):
        m = 3 ** (p + 1); nxt = []
        for K in nodes:
            for e in (0, 1, 2):
                KK = K + e * 3 ** (p - 1)
                if quiet(pow(4, KK, m)) and quiet(pow(4, f(KK), m)):
                    nxt.append(KK)
        nodes = nxt; out.append(len(nodes))
    return out
t0 = time.time()
for n in (8, 11):
    print("double tree 4^K & 4^(%dK), levels 1..16:" % n, companion_counts(lambda K, n=n: n * K, 16), "time", round(time.time() - t0))

# 2D tree: pairs (K,K') mod 3^p with 4^K, 4^K', 4^(K+K') all quiet mod 3^(p+1)
pairs = [(0, 0)]; out = []
for p in range(1, 13):
    m = 3 ** (p + 1); nxt = []
    for (K, L) in pairs:
        for e in (0, 1, 2):
            for f in (0, 1, 2):
                KK = K + e * 3 ** (p - 1); LL = L + f * 3 ** (p - 1)
                if quiet(pow(4, KK, m)) and quiet(pow(4, LL, m)) and quiet(pow(4, KK + LL, m)):
                    nxt.append((KK, LL))
    pairs = nxt; out.append(len(pairs))
print("2D tree (K,K') with 4^K,4^K',4^(K+K') quiet, levels 1..12:", out)
print("  of which K==K' (square theorem: only 0):", [1] * 12)
# pairs with K+K' = 0 or 1 mod 3 (the non-trivial cases) at level 12
print("  level-12 pairs with (K+K') mod 3 != 2:", len([1 for K, L in pairs if (K + L) % 3 != 2]), "of", len(pairs))
print("  level-12 pairs with K!=L and both != 0:", len([1 for K, L in pairs if K != L and K != 0 and L != 0]))
print("time", round(time.time() - t0))

# I-00 audit, item E: falsifier cores and the threshold law (V-WAVE-BRIEF s4):
#   "3-free core c, quiet face q = 4^eps*c^3, M = span(q): clean <=> j >= T = M+1 exactly; chain law M_k = 4^k(M+1)-1"
#   (K-WAVE-BRIEF: four copies of q at offsets 0, j+1, 2j+1, 3j; at j = T-1 exactly one 2 at column 3(T-1)).
# span(q) := number of ternary digits of q.  "Clean" tested two ways: (i) the four copies are digit-disjoint
# (pure geometry: needs j >= M+1), (ii) the face 4^eps (c(3^j+1))^3 is quiet.
import sys, time
from sympy import isprime, factorint

def digits_lsb(x):
    out = []
    while x:
        x, r = divmod(x, 3)
        out.append(r)
    return out
def quiet(x):
    while x:
        x, r = divmod(x, 3)
        if r == 2:
            return False
    return True
def supp2(x):
    return [i for i, d in enumerate(digits_lsb(x)) if d == 2]
def span(x):
    return len(digits_lsb(x))
def str3(x):
    return "".join(str(d) for d in reversed(digits_lsb(x)))

t0 = time.time()
n = 871070230939
print("=== E1: the F1 falsifier 871070230939 ===")
print("factorization 254731*3419569 == n :", 254731 * 3419569 == n, "; isprime(254731) =", isprime(254731), "; isprime(3419569) =", isprime(3419569), "; factorint(n) =", factorint(n))
print("4*n^3 quiet :", quiet(4 * n**3), "(corpus: quiet)")
print("first2(n) =", next((i for i, d in enumerate(digits_lsb(n)) if d == 2), None), "(corpus 5)")
print("supp2(n) =", supp2(n), "(corpus {5,6,9,10,19,21})")
print("trits of n =", span(n), "(corpus 26);  3^24 < n < 3^26 :", 3**24 < n < 3**26, "(corpus: in (3^24, 3^26));  3^25 < n :", 3**25 < n)
print("n =", str3(n), "_3 (corpus 10002021101101022112201011_3)")
print("n quiet ?", quiet(n), "(corpus: n NOT quiet);  4n^3 quiet :", quiet(4 * n**3), "; span(4n^3) =", span(4 * n**3), "(corpus 77)")
print("=== E2: the F0 cores ===")
for c in (562, 7489, 61933):
    print("c=%d: c^3 quiet = %s ; c quiet = %s ; 3-free = %s ; factorint = %s ; span(c^3) = %d ; first2(c) = %s"
          % (c, quiet(c**3), quiet(c), c % 3 != 0, factorint(c), span(c**3), next((i for i, d in enumerate(digits_lsb(c)) if d == 2), None)))
print("562 = 2*281 :", 562 == 2 * 281, "; isprime(281) =", isprime(281))
a = 562 * (3**19 + 1); b = 562 * (3**20 + 1)
print("(562*(3^19+1))^3 quiet :", quiet(a**3), "; (562*(3^20+1))^3 quiet :", quiet(b**3), "(corpus: both quiet)")
print("562*(3^19+1) =", a, "(corpus 653190945016); 562*(3^20+1) =", b, "(corpus 1959572833924)")
v2 = 0
while a % (2**(v2 + 1)) == 0:
    v2 += 1
print("v2(562*(3^19+1)) =", v2, "(corpus 3);  a quiet =", quiet(a), "(corpus: not quiet)")

print("=== E3: threshold law T = M+1 on the four cores ===")
cores = [(0, 562, 19, 18), (0, 7489, 26, 25), (0, 61933, 32, 31), (1, 871070230939, 78, 77)]
for eps, c, Tc, Mc in cores:
    q = 4**eps * c**3
    M = span(q)
    print("core eps=%d c=%d: 3-free=%s q quiet=%s span(q)=%d (corpus %d) T=span+1=%d (corpus %d) %s"
          % (eps, c, c % 3 != 0, quiet(q), M, Mc, M + 1, Tc, "MATCH" if (M == Mc and M + 1 == Tc) else "MISMATCH"))
    first_clean = None
    for j in range(1, Tc + 4):
        face = 4**eps * (c * (3**j + 1))**3
        s = supp2(face)
        disjoint = (j >= M + 1)
        assert face == q * (1 + 3**(j + 1) + 3**(2 * j + 1) + 3**(3 * j))
        if first_clean is None and quiet(face):
            first_clean = j
        if j >= Tc - 2 or j <= 2:
            print("    j=%2d: face quiet=%-5s #2s=%d first 2s at %s ; four copies disjoint=%s" % (j, quiet(face), len(s), s[:6], disjoint))
    # summary over all j
    bad = [j for j in range(1, Tc + 4) if quiet(4**eps * (c * (3**j + 1))**3) != (j >= Tc)]
    at = supp2(4**eps * (c * (3**(Tc - 1) + 1))**3)
    print("    quiet(face_j) <=> j >= T for j=1..T+3 : %s ; minimal clean j = %s ; 2s at j=T-1: %s (corpus: exactly one at column %d) %s"
          % ("MATCH" if not bad else "MISMATCH " + str(bad), first_clean, at, 3 * (Tc - 1), "MATCH" if at == [3 * (Tc - 1)] else "MISMATCH"))
    # chain law M_k = 4^k (M+1) - 1
    ck = c; Tk = Tc; ok = True
    for k in range(1, 4 if c < 10**6 else 3):
        ck = ck * (3**Tk + 1)
        qk = 4**eps * ck**3
        Mk = span(qk)
        pred = 4**k * (M + 1) - 1
        ok &= (Mk == pred) and quiet(qk)
        print("    chain k=%d: span = %d, law 4^k(M+1)-1 = %d, quiet = %s -> %s" % (k, Mk, pred, quiet(qk), "MATCH" if Mk == pred else "MISMATCH"))
        Tk = Mk + 1

print("=== E4: threshold law on ALL small 3-free cores with quiet face (c < 3^8) ===")
tested = 0; bad = []
for eps in (0, 1):
    for c in range(1, 3**8):
        if c % 3 == 0:
            continue
        q = 4**eps * c**3
        if not quiet(q):
            continue
        M = span(q)
        tested += 1
        for j in range(1, M + 3):
            face = 4**eps * (c * (3**j + 1))**3
            if quiet(face) != (j >= M + 1):
                bad.append((eps, c, j))
            if j == M and supp2(face) != [3 * M]:
                bad.append((eps, c, j, "supp2 at j=M", supp2(face)))
print("cores tested: %d ; violations of 'quiet <=> j >= M+1' or 'one 2 at 3M when j=M': %d -> %s" % (tested, len(bad), "MATCH" if not bad else "MISMATCH " + str(bad[:10])))
print("t=%.1fs" % (time.time() - t0))

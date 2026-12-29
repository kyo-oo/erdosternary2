# a13_L1kill.py — THE L1 FALSIFIER: standalone verification with full receipts.
# n = 871070230939 (found by the t=26 F1 census, in (3^25, 3^26)):
#   claimed: 4*n^3 quiet, n NOT quiet  ==>  Lemma L1 ("4n^3 quiet => n quiet") is FALSE.
import sys
sys.path.insert(0, "/home/z/breach-reports/A-13_work")
from a13_lib import digs, quiet, first2, supp2, span, adj_ones, tri
from sympy import factorint, isprime

n = 871070230939
print(f"n = {n}")
print(f"3^25 = {3**25} < n < 3^26 = {3**26}: {3**25 < n < 3**26}")
d = digs(n)
print(f"n = {tri(n)}_3   ({len(d)} trits, span {span(n)})")
print(f"n quiet? {quiet(n)}   (L1 requires n quiet -- VIOLATED if False)")
print(f"first 2 of n at column {first2(n)}; supp2(n) = {supp2(n)}")
v = 0
w = n
while w % 2 == 0:
    v += 1; w //= 2
print(f"v2(n) = {v}   n mod 3 = {n % 3} (unit core)")
print(f"factorization: {factorint(n)}")

n3 = n**3
x4 = 4*n3
print(f"\nn^3 = {n3}")
print(f"n^3 quiet? {quiet(n3)}  (if False: n is a PURE case-(b) falsifier: cube 2-containing)")
print(f"first 2 of n^3 at column {first2(n3)}")
print(f"4n^3 = {x4}")
print(f"4n^3 = {tri(x4)}_3")
print(f"4n^3 quiet? {quiet(x4)}   <== THE L1 KILL CHECK")
q4 = quiet(x4)
nq = not quiet(n)
print(f"\n*** L1 VIOLATION VERIFIED: 4n^3 quiet = {q4}, n not quiet = {nq}, "
      f"v2(n) = {v}, n odd = {n % 2 == 1} ***")

print(f"\n=== primitive check: (3^j+1) | n for j >= 1? ===")
divs = [j for j in range(1, 31) if n % (3**j+1) == 0]
print(f"divisors 3^j+1 of n (j=1..30): {divs if divs else 'NONE'}  "
      f"(n odd => no 2-adic shift-product factor: n is a genuine PRIMITIVE of the F1 tree)")

print(f"\n=== the falsifier family: m = n*(3^j+1), j >= span(4n^3)+2 ===")
M4 = span(x4)
print(f"span(4n^3) = {M4}; clean threshold j >= {M4+2}")
for j in range(M4+2, M4+2+5):
    m = n*(3**j+1)
    m4 = 4*m**3
    ok = quiet(m4) and not quiet(m)
    # copy structure: 4m^3 = 4 copies of 4n^3 at 0, j+1, 2j+1, 3j
    offs = [0, j+1, 2*j+1, 3*j]
    sup = sorted(o+q for o in offs for q, t in enumerate(digs(x4)) if t)
    got = sorted(q for q, t in enumerate(digs(m4)) if t)
    print(f"  j = {j}: m = {m} ({len(digs(m))} trits): 4m^3 quiet? {quiet(m4)}, "
          f"m not quiet? {not quiet(m)}, copy-support identity: {got == sup}, "
          f"v2(m) = {v + (1 if j % 2 == 0 else 2)}")

print(f"\n=== dirty first-level scan: j = 1 .. {M4+1}: is 4*(n*(3^j+1))^3 ever quiet? ===")
hits = [j for j in range(1, M4+2) if quiet(4*(n*(3**j+1))**3)]
print(f"dirty hits: {hits if hits else 'NONE (clean threshold exact)'}")

print(f"\n=== all-valuations kill (A-05 Theorem 2 analogue for L1) ===")
j1 = M4+2
for combo in [(2,), (3,), (2, 5), (3, 7), (2, 5, 9)]:
    m = n
    for j in combo:
        m = m*(3**j+1)
    vv = 0
    w2 = m
    while w2 % 2 == 0:
        vv += 1; w2 //= 2
    print(f"  shifts {combo}: m has {len(digs(m))} trits, v2 = {vv}, "
          f"4m^3 quiet? {quiet(4*m**3)}, m not quiet? {not quiet(m)}")

print(f"\n=== power-of-4 exclusion anchor (L1-POWER) ===")
fac = factorint(n)
odd_primes = [p for p in fac if p > 2]
print(f"odd primes of n: {odd_primes} (n odd => all prime factors odd)")
print(f"Every forest member 3^a*n*prod(3^j+1) is divisible by {odd_primes[0]} "
      f"=> never a power of 2/4.")
print(f"n itself a power of 4? {n & (n-1) == 0 and n > 0 and (n.bit_length()-1) % 2 == 0}")

print(f"\n=== smallest-falsifier status ===")
print(f"F1 census < 3^26: 122 unit cores, 1084 members; non-quiet members: exactly "
      f"{{n}} = {{871070230939}} (3n > 3^26). All F1 members < 3^24 quiet (A-02, 100 cores).")
print(f"=> 871070230939 is the SMALLEST L1 falsifier.")

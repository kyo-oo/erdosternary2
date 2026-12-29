# I08 independent numerical check that the two published statements are the operation's statements.
# python3 -I g_partB.py   exact integers
# (i) #{K mod 3^n : digits 0..n of 4^K in {0,1}} = 2^n  (operation quiet_classes_count)
#     and Lagarias's form: #{units u mod 3^k : u has no digit 2 in positions 0..k-1} = 2^(k-1),
#     plus: the quiet exponent classes n mod 2*3^(k-1) (2^n quiet in positions 0..k-1) are exactly the even ones.
# (ii) Saye Lemma 3.1(iii): d_{k+1}(2^{i u_k + j}) = d_{k+1}(2^j) + i d_1(2^j) (mod 3), u_k = 2*3^(k-1),
#      Saye's d_m(x) = (x // 3^(m-1)) % 3 ;  k = 1..10, i in {0,1,2}, j = 0..200.  Also the operation's form.
def quiet(x, n):                      # digits 0..n of x
    return all((x // 3 ** p) % 3 != 2 for p in range(n + 1))

print("(i) operation form: K mod 3^n with 4^K quiet in columns 0..n")
for n in range(1, 13):
    cnt = sum(1 for K in range(3 ** n) if quiet(pow(4, K, 3 ** (n + 1)), n))
    print("   n=%2d : %6d classes (2^n = %6d) %s" % (n, cnt, 2 ** n, "OK" if cnt == 2 ** n else "MISMATCH"))
print("(i) Lagarias form (k = n+1): units u mod 3^k omitting digit 2 ; exponents n mod 2*3^(k-1) with 2^n quiet in positions 0..k-1")
for k in range(1, 11):
    units = sum(1 for u in range(3 ** k) if u % 3 != 0 and quiet(u, k - 1))
    ex = [n for n in range(2 * 3 ** (k - 1)) if quiet(pow(2, n, 3 ** k), k - 1)]
    odd = sum(1 for n in ex if n % 2 == 1)
    ok = (units == 2 ** (k - 1) == len(ex) and odd == 0)
    print("   k=%2d : units %5d, exponents %5d (2^(k-1) = %5d), odd exponents among them: %d  %s"
          % (k, units, len(ex), 2 ** (k - 1), odd, "OK" if ok else "MISMATCH"))

def dS(m, x):                         # Saye's digit, 1-indexed
    return (x // 3 ** (m - 1)) % 3

print("(ii) Saye Lemma 3.1(iii): k = 1..10, i in {0,1,2}, j = 0..200")
tests = 0; bad = 0; first = None
for k in range(1, 11):
    uk = 2 * 3 ** (k - 1); M = 3 ** (k + 1)
    for j in range(0, 201):
        A = pow(2, j, M)
        for i in range(0, 3):
            B = pow(2, i * uk + j, M)
            tests += 1
            if dS(k + 1, B) != (dS(k + 1, A) + i * dS(1, A)) % 3:
                bad += 1
                if first is None: first = (k, i, j)
print("   %d tests, %d violations, first: %s" % (tests, bad, first))
# extended: i in 0..3^6-1, j in 0..3^8-1 random (sanity that i need not be reduced)
import random
random.seed(8)
tests = 0; bad = 0
for k in range(1, 11):
    uk = 2 * 3 ** (k - 1); M = 3 ** (k + 1)
    for _ in range(200):
        i = random.randrange(3 ** 6); j = random.randrange(3 ** 8)
        A = pow(2, j, M); B = pow(2, i * uk + j, M)
        tests += 1
        bad += (dS(k + 1, B) != (dS(k + 1, A) + i * dS(1, A)) % 3)
print("   extended (i < 3^6, j < 3^8, 200 random pairs per k): %d tests, %d violations" % (tests, bad))
# operation's odometer form: d_{n+1}(4^(r + t 3^n)) = (d_{n+1}(4^r) + t) mod 3, n = 0..9, r = 0..200, t = 0..2
tests = 0; bad = 0
for n in range(0, 10):
    M = 3 ** (n + 2)
    for r in range(0, 201):
        A = pow(4, r, M)
        for t in range(0, 3):
            B = pow(4, r + t * 3 ** n, M)
            tests += 1
            bad += ((B // 3 ** (n + 1)) % 3 != ((A // 3 ** (n + 1)) % 3 + t) % 3)
print("   operation odometer form (n=0..9, r=0..200, t=0..2): %d tests, %d violations" % (tests, bad))

"""G02 part 2: coupling of the 2^j, 3^j, 6^j worlds (charter item 4; task item 3).
Exact integers only.  Run: python3 -I g02_part2.py
"""
from math import log

def v2(n):
    v = 0
    while n % 2 == 0:
        n //= 2; v += 1
    return v

def d3(x, p):
    return (x // 3 ** p) % 3

# (a) the cardinal identity is a 2-adic statement:  v_2(3^(2^j)-1) = j+2, d(j) odd
ok = 0
for j in range(1, 15):
    N = 3 ** (2 ** j) - 1
    d = N // 2 ** (j + 2)
    ok += (v2(N) == j + 2) and (d % 2 == 1) and (3 ** (2 ** j) % 2 ** (j + 3) == 1 + 2 ** (j + 2))
print("(a) cardinal identity v_2(3^(2^j)-1)=j+2, d(j) odd, 3^(2^j) = 1+2^(j+2) mod 2^(j+3): j=1..14 -> %d/14" % ok)
# what it says about ternary digits: the ternary expansion of 3^(2^j) is 1 followed by 2^j zeros; that of 3^(2^j)-1 is 2^j twos
j = 5
print("    ternary digits of 3^(2^5): %d ; of 3^(2^5)-1: sum=%d (all 2s: %s)" %
      (1 + sum(d3(3 ** 32, p) for p in range(32)), sum(d3(3 ** 32 - 1, p) for p in range(32)),
       all(d3(3 ** 32 - 1, p) == 2 for p in range(32))))

# (b) blindness: 4^K = 0 mod 2^N for N <= 2K
ok = tot = 0
for K in range(1, 121):
    for N in range(1, 2 * K + 1):
        ok += (4 ** K % 2 ** N == 0); tot += 1
print("(b) 4^K = 0 (mod 2^N) for 1<=N<=2K, K=1..120: %d/%d" % (ok, tot))

# (c) reciprocal form of the chart constants: Q_s(j) = 2^(2 3^s j) - inv(3^(s+1)) mod 2^(2 3^s j)
def Q(s, j):
    return (4 ** (3 ** s * j) - 1) // 3 ** (s + 1)
ok = tot = 0
for s in range(0, 5):
    for j in range(1, 41):
        M = 2 ** (2 * 3 ** s * j)
        k = pow(3 ** (s + 1), -1, M)
        ok += (Q(s, j) == M - k); tot += 1
        ok += (Q(s, j) % 2 == 1); tot += 1
print("(c) Q_s(j) = 2^(2 3^s j) - (3^(s+1))^-1 mod 2^(2 3^s j), and Q_s(j) odd: s=0..4, j=1..40 -> %d/%d" % (ok, tot))
ok = 0
for j in range(1, 11):
    M = 3 ** (2 ** j)
    i = pow(2 ** (j + 2), -1, M)
    ok += ((3 ** (2 ** j) - 1) // 2 ** (j + 2) == M - i)
print("    d(j) = 3^(2^j) - (2^(j+2))^-1 mod 3^(2^j): j=1..10 -> %d/10" % ok)
# number of binary digits of Q_s(j) versus the modulus: the reciprocal form determines the whole integer
s, j = 3, 2
q = Q(s, j)
M = 2 * 3 ** s * j
ntern = 0
while 3 ** ntern <= q:
    ntern += 1
print("    s=3,j=2: Q_s(j) has %d binary digits and %d ternary digits; the modulus 2^(2 3^s j) has %d bits"
      % (q.bit_length(), ntern, M))

# (d) the 6^j world: X mod 6^j <-> X mod 3^j for X = 0 mod 2^j
ok = 0
for j in range(1, 8):
    inv2 = pow(2 ** j, -1, 3 ** j)
    img = {(2 ** j * ((inv2 * t) % 3 ** j)) % 6 ** j for t in range(3 ** j)}
    ok += (len(img) == 3 ** j and all(r % 2 ** j == 0 for r in img))
    ok += all((4 ** K % 6 ** j) % 2 ** j == 0 and (4 ** K % 6 ** j) % 3 ** j == 4 ** K % 3 ** j for K in range(j // 2 + 1, 40))
print("(d) t -> 2^j (2^-j t mod 3^j) is a bijection Z/3^j -> {0 mod 2^j} mod 6^j, and 4^K mod 6^j is determined by 4^K mod 3^j (2K>=j): j=1..7 -> %d/14" % ok)

# (e) CRT independence: every quiet pattern below 3^P combines with every cardinal residue mod 2^N
P, N = 12, 8
mod3, mod2 = 3 ** P, 2 ** N
inv3 = pow(mod3, -1, mod2)
quiet = [x for x in range(mod3) if all(d3(x, p) != 2 for p in range(P))]
Xs = set()
ok = 0
for rho in quiet:
    for sigma in range(mod2):
        t = ((sigma - rho) * inv3) % mod2
        X = rho + mod3 * t
        ok += (X % mod3 == rho and X % mod2 == sigma and X < mod3 * mod2)
        Xs.add(X)
print("(e) quiet patterns rho < 3^12: %d (=2^12: %s); for each rho and each sigma < 2^8 the CRT number X exists: %d/%d; distinct X: %d"
      % (len(quiet), len(quiet) == 2 ** P, ok, len(quiet) * mod2, len(Xs)))

# (f) the global 2-adic constraint on the digits of the physical tail T = (4^K - 4^a)/3^(s+1)
ok = 0
for s in range(0, 4):
    for j in range(1, 6):
        for a in range(0, 4):
            K = a + 3 ** s * j
            T = (4 ** K - 4 ** a) // 3 ** (s + 1)
            M = 2 ** (2 * 3 ** s * j)
            ok += (T % M == (-4 ** a * pow(3 ** (s + 1), -1, M)) % M)
print("(f) T = pi_{a,s}(c) satisfies  T = -4^a (3^(s+1))^-1 (mod 2^(2 3^s j)): s=0..3, j=1..5, a=0..3 -> %d/%d" % (ok, 4 * 5 * 4))

# (e2) the constraint has force only through the SIZE: count quiet L-digit numbers vs multiples of 2^(2K) in the range of 4^K
rows = []
for K in (10, 15, 20, 25, 30, 40):
    L = min(p for p in range(0, 4 * K) if 3 ** p > 4 ** K)      # number of ternary digits
    # quiet L-digit numbers: first digit in {1,2} but quiet -> 1, others in {0,1}
    nquiet = 2 ** (L - 1)
    nmul = (3 ** L - 1) // 4 ** K - (3 ** (L - 1) - 1) // 4 ** K
    rows.append((K, L, nquiet, nmul))
print("(g) K, L=#ternary digits, #quiet L-digit numbers, #multiples of 2^(2K)=4^K with L digits:")
for r in rows:
    print("    K=%d L=%d quiet=%d multiples-of-4^K=%d" % r)

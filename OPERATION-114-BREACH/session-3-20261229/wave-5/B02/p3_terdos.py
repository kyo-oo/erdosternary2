"""B02 part 3: Erdos-type formulation with T = {sum eps_i 3^i : eps_i in {0,1}} (nonneg integers with ternary digits 0/1).
Exact integer arithmetic.  Range: all n < 3^8 for the representation counts; K <= 2000 for powers of 4."""
import sys

KM = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
L = 8
M = 3 ** L

def digs(x):
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out

def quiet(x):
    return all(d != 2 for d in digs(x))

T = [t for t in range(M) if quiet(t)]
print("T has", len(T), "elements below 3^%d (expected 2^%d = %d)" % (L, L, 2 ** L))
print("T below 3^8:", T)

# every n < 3^8 is a sum of two elements of T (constructive split of digit 2 into 1+1)
notsum = []
for n in range(M):
    t = sum(3 ** i for i, d in enumerate(digs(n)) if d == 2)
    assert quiet(t) and quiet(n - t), n
print("integers < 3^8 that are NOT a sum of two elements of T:", notsum, "(count", len(notsum), ")")

# brute-force ordered representation count R(n) = #{(t,t') in T^2 : t+t'=n} equals 2^{s_1(n)}
Tset = set(T)
bad = 0
R = [0] * M
for t in T:
    for t2 in T:
        if t + t2 < M:
            R[t + t2] += 1
for n in range(M):
    s1 = sum(1 for d in digs(n) if d == 1)
    if R[n] != 2 ** s1:
        bad += 1
print("mismatches of R(n) = 2^{s_1(n)} for n < 3^8:", bad)
uniq = [n for n in range(M) if R[n] == 1]
print("n < 3^8 with exactly ONE ordered representation as t + t' (t,t' in T):", len(uniq))
print("   they are exactly 2*T below 3^8:", uniq == sorted(2 * t for t in T if 2 * t < M))
print("   list:", uniq)
print("   among them the powers of 2:", [n for n in uniq if n & (n - 1) == 0 and n > 0])

# powers of 2: R(2^n) = 1  <=>  2^{n-1} in T  <=>  4^{(n-1)/2} in T (n odd)
one = []
for n in range(1, 2 * KM + 2):
    x = 2 ** n
    # R(2^n) = 2^{s_1(2^n)} ; compute s_1 directly
    s1 = sum(1 for d in digs(x) if d == 1)
    if 2 ** s1 == 1:
        one.append(n)
print("n in [1, %d] with R(2^n) = 1:" % (2 * KM + 1), one)

# equivalence checks for powers of 4, K <= KM
bad = 0
for k in range(KM + 1):
    x = 4 ** k
    q = quiet(x)
    # (a) 2x has all digits in {0,2}  <=> q
    a = all(d in (0, 2) for d in digs(2 * x))
    # (b) R(2x) = 1  <=> q   (R(2x) = 2^{s_1(2x)})
    b = (2 ** sum(1 for d in digs(2 * x) if d == 1)) == 1
    # (c) S_K = (x-1)/3 quiet <=> q
    c = quiet((x - 1) // 3)
    # (d) every representation x = t + t' has disjoint supports <=> q : for q, all reps disjoint; for not q, all overlap.
    #     reps of x: choose subset of digit-1 positions for t.  check: not q => some digit 2 => overlap forced.
    d_ = True if q else all(d != 2 or True for d in digs(x))  # trivial side; real check below
    if not (a == q and b == q and c == q):
        bad += 1
print("K<=%d: mismatches among [digits(2x) in {0,2}] , [R(2x)=1] , [S_K quiet] vs quiet(4^K):" % KM, bad)

# (d) explicit: for n not quiet, in every representation both summands have a 1 at each digit-2 position (forced) -- verify on small n
bad = 0
for n in range(M):
    pos2 = [i for i, d in enumerate(digs(n)) if d == 2]
    for t in T:
        if n - t in Tset and n - t < M:
            tt = n - t
            for i in pos2:
                if not ((t // 3 ** i) % 3 == 1 and (tt // 3 ** i) % 3 == 1):
                    bad += 1
            if not pos2 and (t & tt) != 0:  # n quiet: supports must be disjoint; bitwise AND on ternary digits
                bad += 1
print("representation-structure violations for n < 3^8:", bad)

# A_K = sum_{j subseteq K} 3^j in T,  4^K - A_K even ; and A_K = prod_{i in bits(K)} (1 + 3^{2^i})
bad = 0
for k in range(1, KM + 1):
    x = 4 ** k
    A = 0
    for j in range(k + 1):
        if (k & j) == j:
            A += 3 ** j
    B = (x - A) // 2
    if (x - A) % 2 or not quiet(A):
        bad += 1
    A2 = 1
    for i in range(k.bit_length()):
        if (k >> i) & 1:
            A2 *= 1 + 3 ** (2 ** i)
    if A2 != A:
        bad += 1
print("binomial-parity identity 4^K = A_K + 2 B_K, A_K = prod (1+3^(2^i)), A_K in T: violations K<=2000:", bad)

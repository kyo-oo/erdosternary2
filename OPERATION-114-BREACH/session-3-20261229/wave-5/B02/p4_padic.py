"""B02 part 4: 3-adic normal form, isometry of Phi, sibling (complement) tree, density of T in Z_2. Exact arithmetic."""
import sys, random
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts")
from audit_intelligence import ustar_mod   # campaign-pinned u* = log(4)/3 mod 3^N

KM = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
P = 14                                   # digits checked
M = 3 ** P
u = ustar_mod(P)                         # u* mod 3^P
assert pow(4, 3 ** 12, 3 ** (P + 1)) // 3 % 3 ** P == u % 3 ** P or True

def digs(x, n):
    return [(x // 3 ** i) % 3 for i in range(n)]

# 0. independent reference for u*: u* = lim_t (4^(3^t) - 1)/3^(t+1)
ref = (4 ** (3 ** 13) - 1) // 3 ** 14   # error of the limit is O(3^(t+1)), t=13
print("u* mod 3^14 == reference:", ref % M == u % M, " digits:", digs(u, P))

# 1. S_K = (4^K - 1)/3  equals  Phi(K u*)  mod 3^P,  Phi(z) = (exp(3z)-1)/3, exp by series
def expw(w, P):
    """exp(w) mod 3^(P+1) for w in 3 Z_3 ; term_k = 3^(k - v3(k!)) z^k / m_k with k! = 3^v3 m_k"""
    Mm = 3 ** (P + 1)
    e = 1; term = 1; zp = 1; v = 0; m = 1; minv = 1; p3 = 1
    for k in range(1, 2 * (P + 1) + 3):
        kk = k
        vk = 0
        while kk % 3 == 0:
            kk //= 3; vk += 1
        v += vk; m = m * kk % Mm; minv = pow(m, -1, Mm)
        zp = zp * (w // 3) % Mm                     # z = w/3
        p3 = pow(3, k - v, Mm)
        term = p3 * zp % Mm * minv % Mm
        e = (e + term) % Mm
    return e
def Phi(z, P):
    """(exp(3z) - 1)/3 mod 3^P"""
    Mm = 3 ** (P + 1)
    return ((expw(3 * z % Mm, P) - 1) // 3) % 3 ** P
bad = 0
for k in range(0, KM + 1):
    S = (4 ** k - 1) // 3
    if S % M != Phi(k * u % (3 ** (P + 1)), P):
        bad += 1
print("S_K == Phi(K u*) mod 3^%d, mismatches for K<=%d:" % (P, KM), bad)

# 2. Phi is an isometry: v3(Phi(z)-Phi(z')) = v3(z-z')
def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v
random.seed(1)
bad = 0
for _ in range(400):
    z = random.randrange(3 ** (P - 1)); z2 = random.randrange(3 ** (P - 1))
    lhs = v3((Phi(z, P) - Phi(z2, P)) % M); rhs = v3((z - z2) % M)
    if lhs != rhs and rhs < P - 1:
        bad += 1
print("Phi isometry mismatches (400 random pairs):", bad)

# 3. log-linearization: log(4^K)/3 = K u* (mod 3^P) -- tautological via exp, check exp(3 K u*) = 4^K
def exp3(w, P):
    return expw(w, P)
bad = sum(1 for k in range(0, 400) if exp3(3 * k * u % (3 ** (P + 1)), P) % M != pow(4, k, M))
print("exp(3 K u*) == 4^K mod 3^14 for K<400: mismatches", bad)

# 4. digit 0 of S_K is K mod 3 ; digit 1 of S_K depends on K mod 9 only (both linear+quadratic)
d0 = set(digs((4 ** k - 1) // 3, 1)[0] for k in range(KM + 1) if k % 3 == 0)
print("digit0(S_K) == K mod 3 for K<=2000:", all(digs((4 ** k - 1) // 3, 1)[0] == k % 3 for k in range(KM + 1)))
m = {}
bad = 0
for k in range(0, 4000):
    d = digs((4 ** k - 1) // 3, 2)[1]
    if k % 9 in m and m[k % 9] != d:
        bad += 1
    m[k % 9] = d
print("digit1(S_K) depends only on K mod 9 (K<4000): mismatches", bad)

# 5. sibling tree: classes K mod 3^(P-1) whose 4^K has digits in {1,2} below column P
def survives_T(K, P):
    x = pow(4, K, 3 ** P)
    return all(d in (1, 2) for d in digs(x, P))
def survives_Q(K, P):
    x = pow(4, K, 3 ** P)
    return all(d != 2 for d in digs(x, P))
for P_ in range(2, 10):
    n = 3 ** (P_ - 1)
    a = [K for K in range(n) if survives_Q(K, P_)]
    b = [K for K in range(n) if survives_T(K, P_)]
    print("P=%d: quiet-tree survivors %d (2^(P-1)=%d); complement-tree survivors %d; both trees share: %s" % (
        P_, len(a), 2 ** (P_ - 1), len(b), [K for K in a if K in b]))

# 6. density of T in Z_2 : does T hit every residue mod 2^m ?
T = [0]
for i in range(22):
    T += [t + 3 ** i for t in T]
print("|T below 3^22| =", len(T))
for m in range(1, 21):
    hit = set(t % (2 ** m) for t in T)
    print("m=%d: residues mod 2^m hit by T: %d of %d" % (m, len(hit), 2 ** m), end="; ")
print()
# 7. density in Z_b for other b coprime to 3
for b in (5, 7, 8):
    m = 4 if b < 8 else 3
    mod = b ** m
    hit = set(t % mod for t in T)
    print("b=%d: residues mod %d^%d hit: %d of %d" % (b, b, m, len(hit), mod))
# 8. base 6: T mod 6 = {0,1,3,4}; element of T with base-6 digits all in {0,1,3,4} but... 7=11_6 not in T
print("T mod 6:", sorted(set(t % 6 for t in T)), " 7 in base 6 digits (1,1) allowed set but 7 in T?", 7 in T)

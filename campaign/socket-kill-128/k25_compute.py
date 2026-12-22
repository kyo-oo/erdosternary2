import math, time
from fractions import Fraction

PREC = 46
M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)

# ---- u* ladder (DOSSIER recipe, exact) ----
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * inv(k2, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 2187 == 664 and ustar % 3**20 == 235352482
uinv = pow(ustar, -1, M3)

def clean_depth(n, K):
    d = 0
    while d < K and (n // 3**d) % 3 <= 1: d += 1
    return d
def isclean(n, K): return clean_depth(n, K) == K
def digs(n, K): return [(n // 3**i) % 3 for i in range(K)]

print("u* receipts: mod9=7, mod2187=664, mod3^20=235352482  OK;  u*^-1 mod 3^20 =", uinv % 3**20)

# ================= A. six Mahler riders: r = m/2, clean depth (address cleanliness) =================
print("\n=== A. Six Mahler riders x = m/(2u*): address digits = digits of m/2 ===")
for m in (-7, -5, -1, 1, 5, 7):
    r = (m % M3) * inv(2, M3) % M3
    d = clean_depth(r, PREC)
    tag = "ETERNAL-CLEAN (in E)" if d >= PREC else f"dies at digit {d}"
    print(f"  m={m:+d}: r=m/2 depth={d:2d}  {tag}   digits[:8]={digs(r,8)}")
# pins receipt (K09): x* = -u*^-1/2 = 43 mod 243, 7x* = 58 mod 243
xstar = (-uinv % M3) * inv(2, M3) % M3
print("  pins: -u*^-1/2 mod 243 =", xstar % 243, " 7*(-u*^-1/2) mod 243 =", 7 * xstar % 243)

# ================= B. denominator census of E cap Q (purely periodic core) =================
print("\n=== B. E∩Q denominator census: δ≤100, purely-periodic core r=-m/δ ===")
def mult_order(a, mod):
    if mod == 1: return 1
    t, x = 1, a % mod
    while x != 1: x = x * a % mod; t += 1
    return t
ach = {}
for delta in range(2, 101):
    if delta % 3 == 0: continue
    p = mult_order(3, delta)
    B3p = 3**p - 1
    ms = [m for m in range(1, delta) if math.gcd(m, delta) == 1 and m <= delta // 2
          and isclean(m * (B3p // delta), p)]
    if ms: ach[delta] = (p, ms)
tot = 0
for delta, (p, ms) in sorted(ach.items()):
    tot += len(ms)
    print(f"  δ={delta:3d} ord₃(δ)={p:2d} count={len(ms)}  m∈{ms}")
notach = [d for d in range(2, 101) if d % 3 and d not in ach]
print("  ACHIEVED δ≤100:", sorted(ach.keys()), " total core elements:", tot)
print("  NOT achieved δ≤100 (3∤δ):", notach)
big_ord = [(d, mult_order(3, d)) for d in notach if mult_order(3, d) > 30]
print("  non-achieved with ord>30 (outside depth-30 mandate window):", big_ord)

# ================= B2. witness verification =================
print("\n=== B2. witness verification (e=-m/δ clean over 3 periods; IFS periodic equation; x·u*=e) ===")
nok = 0
for delta, (p, ms) in sorted(ach.items()):
    K = min(3 * p, PREC)
    for m in ms:
        T = m * ((3**p - 1) // delta)
        e = (-m) % M3 * inv(delta, M3) % M3
        assert isclean(e % 3**K, K), (delta, m)
        x = uinv * T % M3 * inv((1 - pow(3, p, M3)) % M3, M3) % M3
        assert (x - (uinv * T + pow(3, p, M3) * x)) % 3**K == 0
        assert (x * ustar - e) % 3**K == 0
        nok += 1
print(f"  {nok} witnesses: e=-m/δ clean; x=u*⁻¹T/(1-3^p) satisfies x = u*⁻¹T + 3^p x; x·u* = e. ALL OK")

# ================= C. periodic counts + K15 necklace receipt =================
print("\n=== C. periodic element counts A(p)=Σ_{d|p}μ(p/d)2^d; necklace sum p≤20 ===")
def mu(n):
    if n == 1: return 1
    x, m, cnt = n, 2, 0
    while m * m <= x:
        if x % m == 0:
            c = 0
            while x % m == 0: x //= m; c += 1
            if c > 1: return 0
            cnt += 1
        m += 1
    if x > 1: cnt += 1
    return -1 if cnt % 2 else 1
S = Fraction(0); Alist = []
for p in range(1, 21):
    A = sum(mu(p // d) * 2**d for d in range(1, p + 1) if p % d == 0)
    Alist.append((p, A)); S += Fraction(A, p)
print("  A(p):", Alist)
print("  Σ_{p≤20} A(p)/p =", S, " == 111013 (K15 clean-cycle census)?", S == 111013)

# ================= D. density receipt =================
print("\n=== D. |(E∩Q) mod 3^d)| = 2^d (dense in E; pad with 0-tail) ===")
for d in range(1, 13):
    res = set(from_d := sum(((bits >> i) & 1) * 3**i for i in range(d)) for bits in [0])  # dummy
    res = set(sum(((bits >> i) & 1) * 3**i for i in range(d)) % 3**d for bits in range(2**d))
    assert len(res) == 2**d
print("  d=1..12: 2^d residues each — E∩Q projects ONTO every level-d Cantor fiber ✓")

# ================= E. eventually-constant structure (Fraction-exact) =================
print("\n=== E. eventually-constant addresses => c ∈ Z ∪ (Z − 3^N/2): ALWAYS rational ===")
import random
random.seed(25)
ok = 0
for _ in range(300):
    N = random.randint(0, 12)
    P = sum(random.randint(0, 1) * 3**i for i in range(N))
    tail = random.choice([0, 1])
    c = Fraction(P) + Fraction(tail * 3**N, 1 - 3)
    if tail == 0: assert c.denominator == 1
    else: assert c.denominator == 2 and (2 * c).numerator % 2 == 1
    ok += 1
print(f"  {ok}/300 random eventually-constant addresses: c = P (δ=1) or c = P − 3^N/2 (δ=2, odd numerator). ALWAYS in Q ✓")
# and a preperiod-lift composition check
print("  preperiod lifts: r = P + 3^N·(−m/δ) clean in Z_3 (Fraction → 3-adic), 12 random checks:")
for _ in range(12):
    delta, (p, ms) = random.choice(sorted(ach.items()))
    m = random.choice(ms); N = random.randint(1, 6)
    P = sum(random.randint(0, 1) * 3**i for i in range(N))
    rf = Fraction(P) + Fraction(-m * 3**N, delta)
    rad = rf.numerator % M3 * inv(rf.denominator, M3) % M3
    assert rf.denominator % 3 != 0 and rf.denominator <= delta
    assert isclean(rad % 3**min(PREC, 3 * p + N), min(PREC, 3 * p + N))
print("   all clean over ≥3 periods ✓ (denominator preserved: δ independent of P,N)")

# ================= F. THE RATIONAL-POINT CENSUS M_∞ ∩ Q =================
print("\n=== F. M_∞∩Q census: r=a/b, b≤200, |a|≤400, gcd=1, 3∤b, depth 40 ===")
t0 = time.time()
LEVEL = 40; MQ = 3**41
uQ = ustar % MQ
hits = []; best = []; cnt = 0
for b in range(1, 201):
    if b % 3 == 0: continue
    bi = inv(b, MQ)
    for a in range(-400, 401):
        if math.gcd(abs(a) if a else 1, b) != 1: continue
        cnt += 1
        t = (a % MQ) * bi % MQ * uQ % MQ
        d = 0
        while d < LEVEL and (t // 3**d) % 3 <= 1: d += 1
        if d >= LEVEL: hits.append((a, b, d))
        else:
            if a != 0 and d >= 13: best.append((d, a, b))
print(f"  candidates: {cnt}   elapsed: {time.time()-t0:.1f}s")
print(f"  HITS (clean through depth 40): {hits}")
best.sort(reverse=True)
print("  top rational champions (depth, a, b):", best[:12])
intbest = sorted([x for x in best if x[2] == 1], reverse=True)[:6]
print("  integer champions in box (depth, a):", [(d, a) for d, a, _ in intbest])
# rider-coefficients-as-points sanity (the two faces are numerically far apart):
for a, b in [(-1, 2), (-7, 2)]:
    t = (a % MQ) * inv(b, MQ) % MQ * uQ % MQ
    print(f"  face-1 coefficient r={a}/{b} as a POINT: depth {clean_depth(t, 40)} (shallow — faces transverse numerically too)")

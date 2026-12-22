# S14 — p-adic transcendence status of u*: verification receipts
# All claims in S14.md that are machine-checkable are checked here.
import math
from sympy import n_order

# ---------- 1. u* ladder + core identities (DOSSIER recipe, independent re-run) ----------
PREC = 62; M = 3**PREC
def inv(a, m): return pow(a, -1, m)
def v3(n):
    if n == 0: return 10**9   # exact congruence to computed precision
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M
L4 = 0; Lm2 = 0
for k in range(1, PREC + 5):
    L4  = (L4  + term3(k,  1 if k % 2 == 1 else -1)) % M   # log(1+3) = log(4)
    Lm2 = (Lm2 - term3(k, 1)) % M                          # log(1-3) = log(-2)
assert L4 % 3 == 0
ustar = L4 // 3                                              # u* = log(4)/3: EXACT division (v3(log4)=1)
print("[1] u* mod 2187 =", ustar % 2187, "(expect 664); u* unit:", ustar % 3 == 1)
print("[1] 3u* == log(4) [mod 3^62]:", (3*ustar - L4) % M == 0)
d = (2*Lm2 - L4) % M
print("[1] v3(2*log(-2) - log(4)) =", v3(d), "(>=61 means the identity holds to computed precision)")
print("[1] v3(log(-2)) =", v3(Lm2), "; v3(log(4)) =", v3(L4), "(both = 1: u* is a unit)")
T = 40; MT = 3**T
E = 1; n = 1
while n - v3(math.factorial(n)) < T:
    f = math.factorial(n); w = v3(f); fu = f // 3**w
    E = (E + pow(3, n - w, M) * pow(ustar, n, M) % M * inv(fu, M)) % MT
    n += 1
print("[1] exp(3u*) mod 3^40 == 4:", E == 4)

# ---------- 2. E-membership receipts ----------
def digits3(n):
    ds = []
    while n: ds.append(n % 3); n //= 3
    return ds
S = sum(3**(3**k) for k in range(5))  # Fredholm value F(3), digit positions 1,3,9,27,81
print("[2] F(3)=sum 3^(3^k): digits<=1:", all(x <= 1 for x in digits3(S)),
      "; ones at positions", [i for i, x in enumerate(digits3(S)) if x == 1])
h = (3**30 - 1)//2
print("[2] -1/2 = 1^infinity (all digits 1):", all(x == 1 for x in digits3(h)))
e8 = (-inv(8, 3**30)) % 3**30
print("[2] -1/8 = (10)^infinity digits:", digits3(e8)[:6], "->", all(x <= 1 for x in digits3(e8)))
print("[2] 4 = 11_3:", digits3(4))

# ---------- 3. L0 rung: every positive rational has a Cantor-integer multiple ----------
def cantor_multiple(a):
    v = 0; a2 = a
    while a2 % 3 == 0: a2 //= 3; v += 1
    Tt = n_order(3, a2) if a2 > 1 else 1
    return 3**v * sum(3**(k*Tt) for k in range(a2))
ok = True
for a in range(1, 41):
    C = cantor_multiple(a)
    ok = ok and (C % a == 0) and (C > 0) and all(x <= 1 for x in digits3(C))
print("[3] L0 construction, a = 1..40 (a | C, C>0, digits in {0,1}):", ok)
from math import gcd
def witness(a, b):
    g = gcd(a, b); a1, b1 = a//g, b//g
    C = cantor_multiple(a1)
    j = b1 * (C // a1)
    assert j > 0 and (j*a1) % b1 == 0 and j*a1//b1 == C and all(x <= 1 for x in digits3(C))
    return j, C
for (a, b) in [(1,1),(2,1),(5,1),(7,1),(1,3),(9,2),(7,5)]:
    j, C = witness(a, b)
    print(f"[3] alpha = {a}/{b}: j = {j}, j*alpha = {C} (Cantor integer, in E)")

# ---------- 4. negative integers never in E (socket_{-2} HOLDS receipt) ----------
W = 30; MODW = 3**W
found = None
for j in range(1, 20000):
    x = (-2*j) % MODW
    if all(t <= 1 for t in digits3(x)): found = j; break
print("[4] -2*j Cantor-clean to depth 30 for some j < 20000:", found, "(want None)")
ci = [n for n in range(1, 122) if all(x <= 1 for x in digits3(n))]
print("[4] Cantor integers < 122 (alpha=1: socket fails at j=1,3,4,9,...):", ci[:11])

# ---------- 5. Dirichlet quality of socket E-approximations (Brumer vacuity receipt) ----------
W = 14
c = (7*ustar) % 3**W
lam = (7*ustar - c) % M
full = digits3((7*ustar) % 3**16)
print("[5] j=7: c_14 =", c, "; digits(c_14) in {0,1}:", all(x <= 1 for x in digits3(c)),
      "; v3(7u* - c_14) =", v3(lam), "(=14 EXACT: Dirichlet quality H^-1, heights ~ 3^14)")
print("[5] 7u* digits[0:14] clean:", all(x <= 1 for x in full[:14]), "; digit[14] =", full[14], "(first 2)")
Lam = (14*Lm2 - 3*c) % M   # 2j*log(-2) - 3c_w with j=7, c=c_14: integer-coefficient log form
print("[5] v3(2*7*log(-2) - 3*c_14) =", v3(Lam), "; coefficients 2j=14, 3c ==", 3*c, "(integers)")

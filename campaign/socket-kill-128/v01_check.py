#!/usr/bin/env python3
# V01 — Operation SK-128, Wave V: dual-engine verification of u*-receipts (DOSSIER §1–2).
# Engines: L1 = log(1+3)/3 ladder (dossier recipe); L2 = 2*log(-2)/3 ladder (log(1-3));
# H  = Hensel solve exp(3u)=4 (log-free); exp = valuation-aware exp series.
import time, random
from math import factorial
from fractions import Fraction
T0 = time.time()
def inv(a, m): return pow(a, -1, m)
def st(): return f"[{time.time()-T0:6.2f}s]"

PREC, M = 131, 3**131
def f3(k):
    v, k2 = 0, k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return v, k2

# ---------- Engine L1: u* = log(1+3)/3 (dossier ladder) ----------
L4 = 0
for k in range(1, PREC + 5):
    v, k2 = f3(k); sg = 1 if k % 2 == 1 else -1
    L4 = (L4 + sg * pow(3, k - v, M) * inv(k2, M)) % M
ustar = L4 // 3
assert 3 * ustar == L4                      # exact division receipt
# ---------- log(-2) = log(1-3) = -sum 3^k/k ----------
Lm2 = 0
for k in range(1, PREC + 5):
    v, k2 = f3(k)
    Lm2 = (Lm2 - pow(3, k - v, M) * inv(k2, M)) % M
# ---------- Engine L2: u2 = 2*log(-2)/3 = -2*sum 3^(k-1)/k ----------
u2 = 0
for k in range(1, PREC + 8):
    v, k2 = f3(k)
    u2 = (u2 - 2 * pow(3, k - 1 - v, M) * inv(k2, M)) % M

# ---------- exp engine: exp(3*xu) mod 3^P, 3s carried out of k! ----------
def exp3u(xu, P):
    Mp = 3**P; xu %= Mp; s = 1 % Mp; v = 0; fu = 1; xk = 1
    for k in range(1, 2 * P + 13):
        kk = k
        while kk % 3 == 0: kk //= 3; v += 1
        fu = fu * kk % Mp; xk = xk * xu % Mp
        e = k - v
        if e < P:
            s = (s + pow(3, e, Mp) * xk % Mp * inv(fu, Mp)) % Mp
    return s
def frac3mod(S, P):                          # 3-adic value of a Fraction, mod 3^P
    p, q = S.numerator, S.denominator
    a = 0
    while q % 3 == 0: q //= 3; a += 1
    assert p % 3**a == 0
    return (p // 3**a) * inv(q, 3**P) % 3**P
for P in (6, 10, 15):                       # rational ground truth
    S = sum(Fraction(3**k, factorial(k)) for k in range(2 * P + 1))
    assert exp3u(1, P) == frac3mod(S, P), P
random.seed(42)
for _ in range(6):                           # homomorphism self-test
    P = random.randrange(8, 30); Mp = 3**P
    a, b = random.randrange(Mp), random.randrange(Mp)
    assert exp3u(a, P) * exp3u(b, P) % Mp == exp3u((a + b) % Mp, P)
print(st(), "exp engine self-tests OK (rational ground truth + homomorphism)")

# ---------- Engine H: Hensel lift u from exp(3u) = 4, log-free ----------
def hensel(N):
    u = 1
    for n in range(1, N):
        E = exp3u(u, n + 2)
        c = ((E - 4) // 3**(n + 1)) % 3
        if c: u += (3 - c) % 3 * 3**n        # t = -c mod 3
    return u
u_h = hensel(60)
assert exp3u(u_h, 41) == 4
assert (ustar - u_h) % 3**60 == 0            # exp-solver == log-ladder, mod 3^60
assert (ustar - u2) % 3**130 == 0            # two log ladders agree, mod 3^130
print(st(), "u* triple-engine agreement: L1 == L2 (mod 3^130) == Hensel (mod 3^60)")

# ================= ITEM 1: digits[0..59] =================
CLAIM1 = "121022010212101121000120012010002120112102000111102110102201"
assert len(CLAIM1) == 60
def dig(x, n=60):
    out = []
    for _ in range(n): out.append(str(x % 3)); x //= 3
    return ''.join(out)
ok1 = dig(ustar) == CLAIM1 and dig(u2) == CLAIM1 and dig(u_h) == CLAIM1
print(st(), "ITEM1 digits[0..59] (3 engines: L1, L2, H):", ok1)

# ================= ITEM 2: 3u* = 2*log(-2) mod 3^131 =================
ok2 = ((3*ustar - 2*Lm2) % M == 0            # E1: direct series compare
       and (ustar - u2) % 3**130 == 0        # E2: independent u* ladder from log(-2)
       and (3*u2 - 2*Lm2) % M == 0           # E2 internal
       and exp3u(2*(Lm2 // 3), 40) == 4)     # E3 structural: exp(2 log(-2)) = 4
print(st(), "ITEM2 3u* = 2*log(-2) mod 3^131 (series cmp / log(-2)-ladder / exp):", ok2)

# ================= ITEM 3: exp(3u*) = 4 mod 3^40 =================
ok3 = (exp3u(ustar, 40) == 4                 # E1: exp series at ladder u*
       and exp3u(u_h, 41) == 4               # E2: Hensel solution of exp(3u)=4
       and (ustar - u_h) % 3**41 == 0)
print(st(), "ITEM3 exp(3u*) = 4 mod 3^40 (exp@ladder / Hensel-solve):", ok3)

# ================= ITEM 4: u* mod 3^20 = 235352482, mod 2187 = 664 =================
C20 = 235352482
ok4 = (ustar % 3**20 == C20 and u2 % 3**20 == C20 and u_h % 3**20 == C20
       and C20 % 2187 == 664 and ustar % 2187 == 664
       and int(CLAIM1[:20][::-1], 3) == C20 and int(CLAIM1[:7][::-1], 3) == 664  # little-endian digits
       and (ustar % 9, ustar % 27, ustar % 243) == (7, 16, 178))
print(st(), "ITEM4 u* mod 3^20 ==", C20, ", mod 2187 = 664, ladder 7/16/178:", ok4)

# ================= ITEMS 5+6: IFS census + M_12 head =================
MAXW = 14
Ms = [{0}]; Us = [0]; ok5 = True
for w in range(1, MAXW + 1):                 # Engine A: IFS recursion
    m3 = 3**w; U = pow(ustar % m3, -1, m3); Us.append(U)
    A = {3*a % m3 for a in Ms[w-1]}
    B = {(U + 3*a) % m3 for a in Ms[w-1]}
    if not A.isdisjoint(B): ok5 = False; print("  IFS branch collision at w =", w)
    s = A | B
    if len(s) != 2**w: ok5 = False; print("  census fail at w =", w)
    Ms.append(s)
for w in range(1, MAXW + 1):                 # Engine B: direct Cantor image
    m3 = 3**w; U = Us[w]
    E = {0}
    for b in range(w): E |= {e + 3**b for e in E}
    img = {e*U % m3 for e in E}
    if img != Ms[w] or len(img) != 2**w: ok5 = False; print("  engine-B mismatch at w =", w)
print(st(), "ITEM5 census |M_d| = 2^d, d=1..14 (IFS recursion vs Cantor image):", ok5,
      "| sizes:", [len(x) for x in Ms[1:]])
M12a = sorted(Ms[12])
m3_12 = 3**12; U12 = Us[12]
E12 = {0}
for b in range(12): E12 |= {e + 3**b for e in E12}
M12b = sorted({e*U12 % m3_12 for e in E12})
CLAIM6 = [0, 7, 21, 63, 97, 189, 265, 291]
ok6 = M12a[:8] == CLAIM6 and M12b[:8] == CLAIM6 and M12a == M12b
print(st(), "ITEM6 M_12 first 8 (IFS / Cantor-image):", M12a[:8], "->", ok6)

# ================= ITEM 7: extinction of [1,10^6] at level 45 =================
M45 = 3**45; u45 = ustar % M45; N = 10**6
cntd = [0]*46; fd = [0]*46; maxd = -1; maxj = -1
for j in range(1, N + 1):                    # Engine 1: direct depth scan
    p = (j * u45) % M45
    d = 0
    while p:
        p, r = divmod(p, 3)
        if r == 2: break
        d += 1
    if not p: d = 45                          # all remaining digits 0 -> clean
    cntd[d] += 1
    if not fd[d]: fd[d] = j
    if d > maxd: maxd, maxj = d, j
surv = [0]*47
for w in range(45, -1, -1): surv[w] = surv[w+1] + cntd[w]
assert surv[0] == N
print(st(), "ITEM7 engine1 (direct scan): survivors@44 =", surv[44], "@45 =", surv[45],
      "| max depth =", maxd, "at j =", maxj)

cur = list(range(1, N + 1)); c2 = {}          # Engine 2: level sieve
for w in range(1, 46):
    if w <= 13:
        sset = Ms[w]; pw = 3**w
        cur = [j for j in cur if j % pw in sset]        # structural M_w membership
    else:
        sh = 3**(w - 1)
        cur = [j for j in cur if ((j*u45) // sh) % 3 != 2]  # digit_{w-1} in {0,1}
    c2[w] = len(cur)
    assert c2[w] == surv[w], (w, c2[w], surv[w])          # per-level count agreement
ok7 = c2[45] == 0 and maxd <= 44
print(st(), "ITEM7 engine2 (M_w-sieve w<=13 + digit filter): per-level counts equal at ALL 45 levels;",
      "survivors@45 =", c2[45])

okk = True                                    # kill-rule identity (dossier §3), sampled
for _ in range(3000):
    j = random.randrange(1, N + 1); w = random.randrange(0, 30)
    lhs = ((j*u45) // 3**w) % 3
    r = j % 3**w
    rhs = (((r * (ustar % 3**(w+1))) // 3**w) % 3 + (j // 3**w) % 3) % 3
    if lhs != rhs: okk = False; print("  kill-rule FAIL", j, w); break
print(st(), "kill rule digit_w(j*u*) = digit_w(j)+digit_w(u*(j mod 3^w)) sampled 3000x:", okk)

DOSS = {20: 2037, 21: 6111, 22: 4111, 23: 12333, 24: 36999, 25: 10363,
        26: 31089, 27: 5215, 28: 15645, 29: 46935, 30: 140805}
mine_die = {w: fd[w] for w in range(20, 31)}
mine_reach = {w: min(fd[d] for d in range(w, 46) if fd[d]) for w in range(20, 31)}
print(st(), "champion cross-check (dossier table w=20..30):")
print("   mine first-j-DYING-at-w :", [mine_die[w] for w in range(20, 31)])
print("   mine first-j-REACHING-w :", [mine_reach[w] for w in range(20, 31)])
print("   dossier                 :", [DOSS[w] for w in range(20, 31)])
print(st(), "survivor counts @w=5,10,13,20,25,30,35,40,44,45:",
      [surv[w] for w in (5, 10, 13, 20, 25, 30, 35, 40, 44, 45)])
print(st(), "VERDICTS: 1:", ok1, "2:", ok2, "3:", ok3, "4:", ok4, "5:", ok5, "6:", ok6, "7:", ok7, "killrule:", okk)

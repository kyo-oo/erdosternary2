#!/usr/bin/env python3
# KB-01 Task 1+2 machine verification: LTE for (4,1,p=3), cycle law, order of 4 mod 3^t,
# binomial refinement, odometer law. All integer arithmetic (no floats).
import sys, random
random.seed(114)

def v3(x):
    assert x != 0
    c = 0
    while x % 3 == 0:
        x //= 3; c += 1
    return c

def dp(p, e):
    # ternary digit p (little-endian) of 4^e, via 3-arg pow
    m = 3 ** (p + 1)
    return (pow(4, e, m) // 3 ** p) % 3

fails = []
def check(name, ok):
    if not ok: fails.append(name)
    return ok

# ---- V1: LTE v3(4^n - 1) == 1 + v3(n), direct big-int valuation, n = 1..2000
N1 = 2000
bad = [n for n in range(1, N1 + 1) if v3(4 ** n - 1) != 1 + v3(n)]
check("V1", not bad)
print(f"[V1] v3(4^n-1) = 1 + v3(n) for n=1..{N1} (direct valuation): {'PASS' if not bad else 'FAIL ' + str(bad[:5])}  [{N1} values]")

# ---- V1b: 2nd method, cyclotomic-sum route: S_n = sum_{i<n} 4^i; 4^n-1 = 3*S_n; v3(S_n) = v3(n)
N1b = 500
bad = []
for n in range(1, N1b + 1):
    S = 0
    p4 = 1
    for i in range(n):
        S += p4; p4 *= 4
    if 4 ** n - 1 != 3 * S or v3(S) != v3(n):
        bad.append(n)
check("V1b", not bad)
print(f"[V1b] 2nd method: 4^n-1 = 3*sum_(i<n)4^i and v3(sum) = v3(n), n=1..{N1b}: {'PASS' if not bad else 'FAIL ' + str(bad[:5])}  [{N1b} values]")

# ---- V1c: 3rd method: sympy multiplicity, n = 1..300
from sympy import multiplicity
N1c = 300
bad = [n for n in range(1, N1c + 1) if multiplicity(3, 4 ** n - 1) != 1 + v3(n)]
check("V1c", not bad)
print(f"[V1c] 3rd method (sympy.multiplicity), n=1..{N1c}: {'PASS' if not bad else 'FAIL'}  [{N1c} values]")

# ---- V2: tripling identity (induction step), n = 1..200:
#     4^(3n)-1 = (4^n-1)(4^(2n)+4^n+1); v3(4^(2n)+4^n+1) = 1 EXACTLY (all n>=1)
N2 = 200
bad = []
for n in range(1, N2 + 1):
    a = 4 ** n; b = 4 ** (2 * n); c = 4 ** (3 * n)
    if c - 1 != (a - 1) * (b + a + 1): bad.append(('factorization', n))
    if v3(c - 1) != v3(a - 1) + 1:     bad.append(('tripling-v3', n))
    if v3(b + a + 1) != 1:             bad.append(('second-factor-v3', n))
check("V2", not bad)
print(f"[V2] tripling step: identity + v3(4^(3n)-1)=v3(4^n-1)+1 + v3(4^(2n)+4^n+1)=1 exactly, n=1..{N2}: {'PASS' if not bad else 'FAIL ' + str(bad[:5])}  [{N2} values x3 assertions]")

# ---- V2b: base case 3∤n: v3(4^n-1) = 1 exactly (i.e. 4^n ≢ 1 mod 9), n = 1..200
bad = [n for n in range(1, 201) if n % 3 != 0 and (v3(4 ** n - 1) != 1 or pow(4, n, 9) == 1)]
n0 = sum(1 for n in range(1, 201) if n % 3 == 0)
check("V2b", not bad)
print(f"[V2b] base case 3∤n ⇒ v3(4^n-1)=1 and 4^n ≢ 1 mod 9, n=1..200: {'PASS' if not bad else 'FAIL'}  [{200 - n0} values]")

# ---- V2c: exactness at powers of three: v3(4^(3^k) - 1) = k + 1, k = 0..14
bad = [k for k in range(0, 15) if v3(4 ** (3 ** k) - 1) != k + 1]
check("V2c", not bad)
print(f"[V2c] v3(4^(3^k)-1) = k+1 exactly, k=0..14: {'PASS' if not bad else 'FAIL ' + str(bad)}  [15 values]")

# ---- V3: CYCLE LAW 4^(v+3^(t-1)) ≡ 4^v (mod 3^t)
# (a) kernel: 3^t | 4^(3^(t-1)) - 1, t = 1..15
ok = all(pow(4, 3 ** (t - 1), 3 ** t) == 1 for t in range(1, 16))
check("V3a", ok)
print(f"[V3a] 3^t | 4^(3^(t-1))-1, t=1..15: {'PASS' if ok else 'FAIL'}  [15 checks]")
# (b) full scan: all v in [0, 3^t), t = 1..10
cnt = 0; bad = []
for t in range(1, 11):
    P = 3 ** (t - 1); m = 3 ** t
    for v in range(3 ** t):
        cnt += 1
        if pow(4, v + P, m) != pow(4, v, m): bad.append((t, v))
check("V3b", not bad)
print(f"[V3b] cycle law, ALL v < 3^t, t=1..10: {'PASS' if not bad else 'FAIL ' + str(bad[:3])}  [{cnt} pairs]")
# (c) large-v spot checks, t = 1..15
cnt = 0; bad = []
for t in range(1, 16):
    P = 3 ** (t - 1); m = 3 ** t
    vs = list(range(300)) + [random.randrange(10 ** 9) for _ in range(200)]
    for v in vs:
        cnt += 1
        if pow(4, v + P, m) != pow(4, v, m): bad.append((t, v))
check("V3c", not bad)
print(f"[V3c] cycle law spot, v<300 ∪ 200 random v<10^9 per t=1..15: {'PASS' if not bad else 'FAIL'}  [{cnt} pairs]")

# ---- V4: 2nd method for cycle law: direct big-int reduction 4^v mod 3^t
cnt = 0; bad = []
for t in range(1, 9):
    P = 3 ** (t - 1); m = 3 ** t
    vs = list(range(min(3 ** t, 400))) + [random.randrange(10 ** 7) for _ in range(50)]
    for v in vs:
        cnt += 1
        if (4 ** v) % m != (4 ** (v + P)) % m: bad.append((t, v))
check("V4", not bad)
print(f"[V4] 2nd method: (4^v mod 3^t) == (4^(v+3^(t-1)) mod 3^t) via big-int %, t=1..8: {'PASS' if not bad else 'FAIL'}  [{cnt} pairs]")

# ---- V5: multiplicative order of 4 mod 3^t
# (a) brute-force minimal k, t = 2..12
res = {}
for t in range(2, 13):
    m = 3 ** t
    k = 1
    while pow(4, k, m) != 1:
        k += 1
    res[t] = k
ok = all(res[t] == 3 ** (t - 1) for t in res)
check("V5a", ok)
print("[V5a] ord_{3^t}(4) by brute-force minimal k, t=2..12: " +
      ("PASS  " if ok else "FAIL  ") + " ".join(f"t={t}:{res[t]}" for t in sorted(res)) + f"  [{sum(3**(t-1) for t in range(2,13))} pow checks total]")
# (b) t = 13..15: 4^(3^(t-1)) ≡ 1 and every 4^(3^j) ≢ 1 for j < t-1
ok = True
for t in range(13, 16):
    m = 3 ** t
    if pow(4, 3 ** (t - 1), m) != 1: ok = False
    for j in range(t - 1):
        if pow(4, 3 ** j, m) == 1: ok = False
check("V5b", ok)
print(f"[V5b] t=13..15: 4^(3^(t-1))≡1 mod 3^t, all 3^j (j<t-1) fail: {'PASS' if ok else 'FAIL'}  [3 levels, 41 pow checks]")
# (c) the charter's formula ord = 2·3^(t-2) is FALSIFIED, t = 2..15
bad = [t for t in range(2, 16) if pow(4, 2 * 3 ** (t - 2), 3 ** t) == 1]
check("V5c", not bad)
print(f"[V5c] falsification of 'ord = 2·3^(t-2)': t with 4^(2·3^(t-2)) ≡ 1 mod 3^t: {bad} (expected [])  [14 checks]")

# ---- V6: binomial refinement 4^(3^(p-1)) ≡ 1 + 3^p (mod 3^(p+1)), p = 1..12
bad = [p for p in range(1, 13) if (4 ** (3 ** (p - 1)) - 1) % 3 ** (p + 1) != 3 ** p]
check("V6", not bad)
print(f"[V6] 4^(3^(p-1)) ≡ 1 + 3^p (mod 3^(p+1)), p=1..12: {'PASS' if not bad else 'FAIL ' + str(bad)}  [12 checks]")

# ---- V7: ODOMETER LAW d_p(4^(v+3^(p-1))) = d_p(4^v) + 1 (mod 3)
cnt = 0; bad = []
for p in range(1, 9):
    P = 3 ** (p - 1)
    for v in range(3 ** p):
        cnt += 1
        if dp(p, v + P) != (dp(p, v) + 1) % 3: bad.append((p, v))
check("V7", not bad)
print(f"[V7] odometer law, ALL v < 3^p, p=1..8: {'PASS' if not bad else 'FAIL ' + str(bad[:3])}  [{cnt} checks]")
cnt = 0; bad = []
for p in range(9, 13):
    P = 3 ** (p - 1)
    vs = list(range(5000)) + [random.randrange(10 ** 6) for _ in range(300)]
    for v in vs:
        cnt += 1
        if dp(p, v + P) != (dp(p, v) + 1) % 3: bad.append((p, v))
check("V7b", not bad)
print(f"[V7b] odometer law spot, v<5000 ∪ 300 random v<10^6, p=9..12: {'PASS' if not bad else 'FAIL'}  [{cnt} checks]")

# ---- V8: closed form d_1(4^v) = v mod 3
bad = [v for v in range(1000) if dp(1, v) != v % 3]
check("V8", not bad)
print(f"[V8] d_1(4^v) = v mod 3 for v=0..999: {'PASS' if not bad else 'FAIL'}  [1000 checks]")

print()
print("RESULT:", "ALL CHECKS PASS" if not fails else "FAILURES: " + str(fails))
sys.exit(0 if not fails else 1)

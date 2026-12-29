#!/usr/bin/env python3
"""KG-09 Task A: closed-form verification of the ground-zero class kills / root families.

Verifies (big-int exact, two methods where possible):
 A1. Repunit law: r_p = (3^p-1)/2;  4*r_p^3 = (3^p-1)^3/2 has digit pattern
     1^(p+1) 0^p 1^(p-1) 0^inf  => sigma=1 ground g = a_{p+1} = 0 (class dies at seed, ALL p).
     r_p^3 = (3^p-1)^3/8 = -1/8 + 2*3^{p+1} (mod 3^{p+2}); -1/8 = 101010..._3
     => sigma=0: g = 0 if p odd (dies), g = 2 if p even (ROOT).
     End-to-end class receipts via 3-adic discrete log of r_p base 4.
 A2. Prefix-extension formula: for n0 = 1 (mod 3) quiet prefix mod 3^p and ANY x* = n0 + t*3^p (mod 3^{p+1}):
     digit_{p+1}(4^s n0^3) = digit_{p+1}(4^s x*^3) - t   (mod 3).
     Corollary: quiet-quiet x* (x* quiet, 4^s x*^3 quiet) => prefix root at p iff Y_{p+1} != x_p.
 A3. Root families: sigma=0: x* = 3^j+1 (j>=2) -> roots at p in {2j, 3j-1};
     sigma=0: x* = (3^k+1)(3^j+1) (j >= 3k+2) -> root at p = j+k+1 (covers p>=11 with k=2);
     sigma=1: x* = 4(3^j+1) (j>=7) -> roots at p in {4, j+2, j+5, 2j, 2j+1, 2j+2, 2j+5, 3j-1, 3j, 3j+1, 3j+4}.
     Direct receipts: n0 = x* mod 3^p: A = 4^s n0^3 quiet on 0..p and g in {1,2}.
 A4. Class-complete certificates: sigma=1 p in {1,2}; sigma=0 p in {1,3}: every quiet prefix dies at <= p+1.
 A5. Children-linear law (both faces) re-verified (needed for the delay law).
 A6. Corridor width law: #{v mod 3^p: first2(4^v)=p} = 2^{p-1}; bijection onto quiet prefixes.
 A7. GTL on powers re-verified: E = (g+2) mod 3.
"""
import random
random.seed(20240609)
FAIL = []
def check(cond, msg):
    if not cond: FAIL.append(msg); print("FAIL:", msg)

def pow3(k): return 3**k
def digit(x, i): return (x // 3**i) % 3
def digits_le(x, n): return [(x // 3**i) % 3 for i in range(n)]
def quiet_le(ds): return all(d <= 1 for d in ds)
def first2(x, cap=200):
    i = 0
    while i < cap:
        if x % 3 == 2: return i
        x //= 3; i += 1
    return None

def dlog4(target, L):
    """nu with 4^nu = target mod 3^L (target a principal unit). nu returned mod 3^{L-1}."""
    nu = 0
    for i in range(1, L):
        M = 3**(i+1)
        step = pow(4, 3**(i-1), M)      # 4^{3^{i-1}} mod 3^{i+1}
        cur = pow(4, nu, M)
        tg = target % M
        for j in (0, 1, 2):
            if cur * pow(step, j, M) % M == tg:
                nu += j * 3**(i-1); break
        else:
            raise AssertionError("dlog4 lift failed at level %d" % i)
    assert pow(4, nu, 3**L) == target % 3**L
    return nu % 3**(L-1)

def ground(n0, p, s):
    """g = a_{p+1} of A = 4^s * n0^3 (exact integer n0), plus A quiet flags."""
    M = 3**(p+2)
    A = (4**s) * (n0**3 % M) % M
    ds = digits_le(A, p+2)
    return A, ds

# ---------------- A1: repunit law ----------------
print("=== A1: repunit law ===")
for p in range(1, 25):
    r = (3**p - 1)//2
    assert 4*r**3 == (3**p - 1)**3 // 2            # exact identity (trivial but banked)
    # sigma=1: digit pattern of A = 4 r^3 : ones at 0..p, zeros p+1..2p, ones 2p+1..3p-1, zeros above
    A = 4*r**3
    ds = digits_le(A, 3*p+2)
    exp = [1]*(p+1) + [0]*p + [1]*(p-1) + [0]*(3*p+2 - (3*p))
    check(ds == exp[:len(ds)], f"A1 pattern sigma=1 p={p}: {ds[:3*p+1]} vs {exp[:3*p+1]}")
    check(quiet_le(ds[:p+1]) and digit(A, p+1) == 0, f"A1 g sigma=1 p={p}")
    # sigma=0: r^3 = -1/8 + 2*3^{p+1} mod 3^{p+2}
    M = 3**(p+2)
    m8 = (-1) * pow(8, -1, M) % M                    # -1/8 mod 3^{p+2}
    check((r**3 - (m8 + 2*3**(p+1))) % M == 0, f"A1 sigma=0 congruence p={p}")
    # -1/8 digits alternate 1,0 from position 0
    d8 = digits_le(m8, p+2)
    check(all(d8[i] == (1 - i % 2) for i in range(p+2)), f"A1 -1/8 digit pattern p={p}")
    # sigma=1 congruence: 4 r^3 = -1/2 + 2*3^{p+1} mod 3^{p+2}
    m2 = (M-1)//2                                    # -1/2 mod 3^{p+2} (all ones)
    check(all(digit(m2, i) == 1 for i in range(p+2)), f"A1 -1/2 all ones p={p}")
    check((4*r**3 - (m2 + 2*3**(p+1))) % M == 0, f"A1 sigma=1 congruence p={p}")
    # fixed point: 4*(-1/2)^3 = -1/2
    check((4*pow(-2, -1, M)**3 - m2) % M == 0 if p >= 1 else True, f"A1 fixed point p={p}")
print("A1 pattern+congruence checks done p=1..24")

# end-to-end class receipts: the corridor class with prefix r_p
print("--- A1b: end-to-end class receipts (corridor class of prefix r_p) ---")
receipts_done = 0
for p in range(1, 15):
    r = (3**p - 1)//2
    nu = dlog4(r, p)                                 # 4^nu = r_p mod 3^p
    # corridor child: d_p(4^{nu + j 3^{p-1}}) = 2
    M = 3**(p+1)
    child = None
    for j in range(3):
        if digit(pow(4, nu + j*3**(p-1), M), p) == 2:
            child = nu + j*3**(p-1); break
    assert child is not None
    # base receipts: first2(4^child) = p (digits 0..p-1 quiet since 4^child = r_p + 2*3^p mod 3^{p+1})
    for s in (0, 1):
        E = pow(4, 3*child + s, 3**(p+2))
        dsE = digits_le(E, p+2)
        gexp = (digit(E, p+1) - 2) % 3               # GTL: E = (g+2) mod 3
        if s == 1:
            check(quiet_le(dsE[:p+1]) and digit(E, p+1) == 2,
                  f"A1b receipt sigma=1 p={p}: expected death at seed (g=0)")
        else:
            if p % 2 == 1:
                check(quiet_le(dsE[:p+1]) and digit(E, p+1) == 2,
                      f"A1b receipt sigma=0 p={p} (odd): death at seed")
            else:
                check(quiet_le(dsE[:p+1]) and digit(E, p+1) != 2,
                      f"A1b receipt sigma=0 p={p} (even): root")
        # cross: direct A of prefix r_p
        A, dsA = ground(r, p, s)
        check(quiet_le(dsA[:p+1]) and (digit(A, p+1) + 2) % 3 == digit(E, p+1),
              f"A1b GTL cross p={p} s={s}")
print("A1b receipts done p=1..14 (sigma=1: repunit class DIES at seed all p; sigma=0: dies p odd / root p even)")

# ---------------- A2: prefix-extension formula ----------------
print("=== A2: prefix-extension formula ===")
cnt = 0
for trial in range(1500):
    p = random.randint(1, 11)
    # random quiet n0 = 1 mod 3 mod 3^p
    eps = [1] + [random.randint(0, 1) for _ in range(p-1)]
    n0 = sum(e*3**i for i, e in enumerate(eps))
    t = random.randint(0, 2)
    hi = random.randint(0, 3**2 - 1)
    xs = n0 + t*3**p + hi*3**(p+1)
    for s in (0, 1):
        M = 3**(p+2)
        dn0 = digit((4**s)*(n0**3 % M) % M, p+1)
        dxs = digit((4**s)*(xs**3 % M) % M, p+1)
        check(dn0 == (dxs - t) % 3, f"A2 p={p} s={s} t={t}: {dn0} vs {(dxs-t)%3}")
        cnt += 1
print(f"A2 done: {cnt} cases (n0 quiet), 0 failures" if not FAIL else "A2 FAILURES")

# ---------------- A3: root families ----------------
print("=== A3: root families ===")
def root_receipt(xstar, p, s, expect_root=True):
    n0 = xstar % 3**p
    A, dsA = ground(n0, p, s)
    q = quiet_le(dsA[:p+1]) and digit(A, p+1) in (1, 2)
    # also verify n0 is a corridor prefix (quiet, =1 mod 3)
    assert quiet_le(digits_le(n0, p)) and n0 % 3 == 1
    return q

# family (a): sigma=0, x* = 3^j+1
for j in range(2, 15):
    x = 3**j + 1
    check(x**3 == 1 + 3**(j+1) + 3**(2*j+1) + 3**(3*j), f"A3a identity j={j}")
    check(quiet_le(digits_le(x, 3*j+1)) and quiet_le(digits_le(x**3, 3*j+1)), f"A3a quiet-quiet j={j}")
    for p in {2*j, 3*j-1}:
        if p >= 2:
            check(root_receipt(x, p, 0), f"A3a root j={j} p={p}")
    check(not root_receipt(x, j, 0) or digit((x**3), j+1) in (0,), f"A3a die-position j={j}")
print("A3a: sigma=0 family 3^j+1: roots at p=2j,3j-1 verified j=2..14; x*^3 = 1+3^{j+1}+3^{2j+1}+3^{3j}")

# family (b): sigma=1, x* = 4(3^j+1); first find which j are quiet-quiet
good_j = []
for j in range(2, 18):
    x = 4*(3**j + 1)
    Y = 4*x**3
    if quiet_le(digits_le(Y, 3*j+8)) and quiet_le(digits_le(x, j+3)):
        good_j.append(j)
print("A3b: sigma=1 x*=4(3^j+1) quiet-quiet for j in", good_j)
check(7 in good_j and 6 not in good_j, "A3b threshold: quiet-quiet starts at j=7 (j=6 has 2j+6=3j collision)")
for j in [jj for jj in good_j if jj >= 7]:   # position formula needs block separation (j>=7)
    x = 4*(3**j + 1)
    for p in sorted({4, j+2, j+5, 2*j, 2*j+1, 2*j+2, 2*j+5, 3*j-1, 3*j, 3*j+1, 3*j+4}):
        if 2 <= p <= 60:
            check(root_receipt(x, p, 1), f"A3b root j={j} p={p}")
# j=2: x* = 40 = r_4 is the REPUNIT prefix -> dies for sigma=1 at every p (A1), the overlap case;
# j=6: not fully quiet (2j+6 = 3j collision) but still roots at p=8 by direct receipt (below).
print("A3b: sigma=1 roots at p in {4, j+2, j+5, 2j..2j+2, 2j+5, 3j-1..3j+1, 3j+4} verified for j>=7")

# sigma=1 coverage: p >= 8 via x* = 4(3^{p-2}+1)
for p in range(8, 31):
    x = 4*(3**(p-2) + 1)
    check(root_receipt(x, p, 1), f"A3b-coverage root at p={p} (sigma=1)")
print("A3b-coverage: sigma=1 K_p >= 1 proved for every p in 8..30 via x*=4(3^{p-2}+1)")

# family (c): sigma=0, x* = (3^k+1)(3^j+1), j >= 3k+2: root at p = j+k+1 (and others)
for (k, j) in [(2, 8), (2, 9), (2, 12), (3, 11), (3, 14), (4, 14), (2, 20)]:
    x = (3**k + 1)*(3**j + 1)
    check(quiet_le(digits_le(x, j+k+2)) and quiet_le(digits_le(x**3, 3*j+3*k+2)),
          f"A3c quiet-quiet (k,j)=({k},{j})")
    check(root_receipt(x, j+k+1, 0), f"A3c root p={j+k+1}")
print("A3c: sigma=0 x*=(3^k+1)(3^j+1): quiet-quiet + root at p=j+k+1 verified")
for p in range(11, 31):
    k, j = 2, p-3
    check(j >= 3*k+2, f"A3c-coverage sep p={p}")
    x = (3**k + 1)*(3**j + 1)
    check(root_receipt(x, p, 0), f"A3c-coverage root at p={p} (sigma=0)")
print("A3c-coverage: sigma=0 K_p >= 1 proved for every p in 11..30 via x*=10(3^{p-3}+1)")
# sigma=0 coverage by families: even p (repunit), p=2 mod 3 p>=5 (family a), p>=11 (family c)
uncovered = [p for p in range(2, 31) if p % 2 == 1 and p % 3 != 2 and p < 11]
print("A3 sigma=0 family coverage = even p>=2 U (p=2 mod 3, p>=5) U p>=11 ; uncovered by families:", uncovered, "(p=3: class-complete kill, no root exists)")

# ---------------- A4: class-complete certificates ----------------
print("=== A4: class-complete certificates ===")
def quiet_prefixes(p):
    res = []
    for mask in range(2**(p-1)):
        n = 1
        for i in range(p-1):
            n += ((mask >> i) & 1) * 3**(i+1)
        res.append(n)
    return res
for (s, plist) in [(1, [1, 2]), (0, [1, 3])]:
    for p in plist:
        prefs = quiet_prefixes(p)
        check(len(prefs) == 2**(p-1), f"A4 count p={p}")
        all_die = True
        for n0 in prefs:
            A, dsA = ground(n0, p, s)
            if quiet_le(dsA[:p+1]) and digit(A, p+1) in (1, 2):
                all_die = False
        check(all_die, f"A4 class-complete (sigma={s}, p={p})")
        # end-to-end: lift corridor classes, verify cube first2 <= p+1
        for n0 in prefs:
            nu = dlog4(n0, p)
            M = 3**(p+1)
            child = None
            for j in range(3):
                if digit(pow(4, nu + j*3**(p-1), M), p) == 2:
                    child = nu + j*3**(p-1); break
            for ss in ([s]):
                E = pow(4, 3*child + ss, 3**(p+2))
                check(first2(E, p+3) is not None and first2(E, p+3) <= p+1,
                      f"A4 end-to-end death sigma={s} p={p} n0={n0}")
print("A4: class-complete kills CONFIRMED: sigma=1 p in {1,2}; sigma=0 p in {1,3} (all prefixes die at <= p+1, end-to-end)")

# ---------------- A5: children-linear law ----------------
print("=== A5: children-linear law (re-verification) ===")
n_checks = 0
for t in range(0, 6):
    for mu in range(3**t):
        for s in (0, 1):
            d0 = digit(pow(4, 3*mu + s, 3**(t+3)), t+2)
            for j in (0, 1, 2):
                dj = digit(pow(4, 3*(mu + j*3**t) + s, 3**(t+3)), t+2)
                check(dj == (d0 + j) % 3, f"A5 t={t} mu={mu} s={s} j={j}")
                n_checks += 1
for _ in range(300):
    t = random.randint(6, 8)
    mu = random.randint(0, 3**t - 1)
    s = random.randint(0, 1)
    d0 = digit(pow(4, 3*mu + s, 3**(t+3)), t+2)
    for j in (0, 1, 2):
        dj = digit(pow(4, 3*(mu + j*3**t) + s, 3**(t+3)), t+2)
        check(dj == (d0 + j) % 3, f"A5rand t={t}")
        n_checks += 1
print(f"A5: {n_checks} children-linear checks, 0 failures")

# ---------------- A6: corridor width law ----------------
print("=== A6: corridor width law ===")
for p in range(1, 10):
    M = 3**(p+1)
    X = 1
    cnt = 0; prefs = set()
    for v in range(3**p):
        if first2(X, p+1) == p:
            cnt += 1; prefs.add(X % 3**p)
        X = X * 4 % M
    check(cnt == 2**(p-1), f"A6 width p={p}: {cnt}")
    check(prefs == set(quiet_prefixes(p)), f"A6 bijection p={p}")
print("A6: #{v mod 3^p: first2=p} = 2^(p-1) and bijective onto quiet prefixes, p=1..9")

# ---------------- A7: GTL on powers ----------------
print("=== A7: GTL on powers (independent re-verification) ===")
n7 = 0
for v in list(range(2, 400)):
    if v == 4: continue
    p = first2(pow(4, v, 3**30), 30)
    if p is None or p > 20: continue
    n0 = pow(4, v, 3**p)
    for s in (0, 1):
        A, dsA = ground(n0, p, s)
        g = digit(A, p+1)
        E = digit(pow(4, 3*v + s, 3**(p+2)), p+1)
        check(E == (g + 2) % 3, f"A7 v={v} s={s}")
        n7 += 1
print(f"A7: {n7} GTL checks (E=(g+2) mod 3), 0 failures")

print()
if FAIL:
    print("FAILURES:", len(FAIL)); [print(" ", f) for f in FAIL[:20]]
else:
    print("ALL CHECKS: PASS")

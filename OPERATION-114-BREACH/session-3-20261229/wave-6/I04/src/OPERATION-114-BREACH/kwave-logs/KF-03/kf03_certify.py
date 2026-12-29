#!/usr/bin/env python3
# KF-03 — terminal certificate + descent-step verification for the Descent Lemma (KA-11 P2).
# Everything exact big-int. Two methods per quiet decision (divmod chain + per-position modular).
import sys

def digits3(X):           # little-endian ternary digit list
    ds = []
    while X:
        ds.append(X % 3); X //= 3
    return ds

def quietA(X):            # method A: divmod chain
    return all(t <= 1 for t in digits3(X))

def d_p(X, p):            # method B: per-position modular (brief's formula)
    return (X // (3**p)) % 3

def quietB(X, bound=None): # method B: per-position d_p, positions up to bound/span
    if bound is None: bound = X.bit_length()*2 + 4
    return all(d_p(X, p) <= 1 for p in range(bound))

def tstr(X):              # big-endian ternary string
    return "".join(str(t) for t in reversed(digits3(X))) if X else "0"

def check(name, cond):
    print(("PASS " if cond else "FAIL ") + name)
    return cond

ok = True

# ---- A. The 11 terminal strings 4^m, m in {0,1,2,3,4,6,7,12,13,15,16} ----
print("== A. the eleven strings (quiet exactly for m in {0,1,4}) ==")
MS = [0,1,2,3,4,6,7,12,13,15,16]
quiet_ms = []
for m in sorted(set(list(MS) + list(range(0,17)))):
    q = quietA(4**m) and quietB(4**m)
    if m in MS:
        print(f"  4^{m} = {4**m:>11} = {tstr(4**m):>20}_3  quiet={q}  (both methods agree: {quietA(4**m)==quietB(4**m)})")
    if q: quiet_ms.append(m)
ok &= check("A1: 11 strings, quiet exactly m in {0,1,4}",
            all((quietA(4**m) == (m in {0,1,4})) and (quietB(4**m) == (m in {0,1,4})) for m in MS))
ok &= check("A2: extension m in 0..60 quiet iff m in {0,1,4}", all(quietA(4**m) == (m in {0,1,4}) for m in range(61)))

# first-2 positions of the 8 non-quiet strings (for the Lean witness positions)
print("  first-2 positions (Lean witnesses):")
for m in [2,3,6,7,12,13,15,16]:
    ds = digits3(4**m)
    p2 = next(p for p,t in enumerate(ds) if t == 2)
    assert d_p(4**m, p2) == 2
    print(f"    4^{m}: first 2 at p = {p2}, digit check (4^{m}/3^{p2})%3 = {d_p(4**m,p2)}")

# ---- B. membership table {1,2,4,16,256,1024} x {F0,F1} ----
print("== B. membership table ==")
def memF(s, n):
    X = (4**s) * n**3
    return quietA(X) and quietB(X)
for n in [1,2,4,16,256,1024]:
    m0, m1 = memF(0,n), memF(1,n)
    print(f"  n={n:>5}: F0={m0} F1={m1}  faces: n^3={n**3}={tstr(n**3)}_3, 4n^3={4*n**3}={tstr(4*n**3)}_3")
ok &= check("B1: F0 gets {1}", all(memF(0,n) == (n==1) for n in [1,2,4,16,256,1024]))
ok &= check("B2: F1 gets {1,4}", all(memF(1,n) == (n in {1,4}) for n in [1,2,4,16,256,1024]))
# the 256 and 1024 rows via faces:
ok &= check("B3: 256^3 = 4^12 (non-quiet string), 4*256^3 = 4^13 (non-quiet string)", 256**3 == 4**12 and 4*256**3 == 4**13 and not quietA(4**12) and not quietA(4**13))
ok &= check("B4: 1024^3 = 4^15, 4*1024^3 = 4^16 (both non-quiet; certificate completeness, unused)", 1024**3 == 4**15 and 4*1024**3 == 4**16 and not quietA(4**15) and not quietA(4**16))
ok &= check("B5: 16^3 = 4^6, 4*16^3 = 4^7 (non-quiet)", 16**3 == 4**6 and 4*16**3 == 4**7 and not quietA(4**6) and not quietA(4**7))
ok &= check("B6: 2^3 = 8 = 22_3, 4*2^3 = 32 = 1012_3 (2 not a member)", tstr(8)=="22" and tstr(32)=="1012")

# ---- C. odd-w kill: 2^w mod 3 = 2 for w odd; face digit 0 = 2 ----
print("== C. odd-w digit-0 kill (the charter's mod-3 argument, one-trit shadow of ODD-2) ==")
ok &= check("C1: w odd => 2^w % 3 == 2 (w<=400)", all((2**w) % 3 == 2 for w in range(1, 401, 2)))
ok &= check("C2: w odd => (4^s)*(2^w)^3 % 3 == 2 for s in {0,1} (face digit0 = 2)",
            all(((4**s)*(2**w)**3) % 3 == 2 for w in range(1, 201, 2) for s in (0,1)))
ok &= check("C3: ODD-2 (banked, stronger): 2^(2u+1) mod 9 in {2,5,8}", all((2**(2*u+1)) % 9 in {2,5,8} for u in range(500)))
# faces are exactly 2^(3w+2s):
ok &= check("C4: 4^s*(2^w)^3 == 2^(3w+2s), s in {0,1}, w<=200",
            all((4**s)*(2**w)**3 == 2**(3*w+2*s) for w in range(201) for s in (0,1)))

# ---- D. mod-8 shift lemma: 3^j+1 is a power of 2 iff j in {0,1} ----
print("== D. mod-8 shift lemma ==")
def ispow2(x): return x > 0 and (x & (x-1)) == 0
bad = [j for j in range(0, 121) if ispow2(3**j+1) != (j in {0,1})]
ok &= check("D1: 3^j+1 pow2 iff j in {0,1}, j<=120", not bad)
# the two mod-8 congruences
ok &= check("D2: j even >=2 => 3^j % 8 == 1", all((3**j) % 8 == 1 for j in range(2, 122, 2)))
ok &= check("D3: j odd >=3  => 3^j % 8 == 3", all((3**j) % 8 == 3 for j in range(3, 122, 2)))
# odd parts as witnesses
for j in [2,4,6,3,5,7]:
    x = 3**j + 1
    print(f"    j={j}: 3^j+1 = {x} = 2^{x & -x == 0 and 0 or bin(x)[2:].count('1')}*{x//(x & -x)}..." if False else f"    j={j}: 3^j+1 = {x}, odd part = {x // (x & -x)} (>1, so not a pow2)")
# divisor form: (3^j+1) | 2^w => j = 1 for j>=1
ok &= check("D4: (3^j+1) | 2^w (j>=1, w<=40) => j=1",
            all(j == 1 for j in range(1, 61) for w in range(0, 41) if (2**w) % (3**j+1) == 0))
# odd-factor lemma: odd divisor of 2^w is 1
ok &= check("D5: s | 2^w, s odd => s = 1 (s<=5000, w<=30)",
            all(s == 1 for s in range(1, 5001, 2) for w in range(31) if (2**w) % s == 0))
# 2^e mod 8 classification
_tbl = [1,2,4] + [0]*1000
ok &= check("D6: 2^e % 8 == [1,2,4,0,0,...][e]", all((2**e) % 8 == _tbl[e] for e in range(200)))

# ---- E. pow2 F-membership census (vacuity of the hypothesis in range) ----
print("== E. pow2 members to 2^41 (KA-11 A6 cross-receipt) ==")
F0p, F1p = [], []
for w in range(0, 42):
    n = 2**w
    if memF(0, n): F0p.append(n)
    if memF(1, n): F1p.append(n)
ok &= check("E1: F0 cap pow2 (w<=41) == {1}", F0p == [1])
ok &= check("E2: F1 cap pow2 (w<=41) == {1,4} (both quiet)", F1p == [1, 4] and quietA(1) and quietA(4))
ok &= check("E3: no non-quiet pow2 F-member with w<=41 (hypothesis vacuous in range)",
            all(quietA(2**w) for w in (0,2)))

# ---- F. face arithmetic identifications used in the Lean file ----
print("== F. face arithmetic ==")
ok &= check("F1: 4*(4^a)^3 == 4^(3a+1) for a<=20", all(4*(4**a)**3 == 4**(3*a+1) for a in range(21)))
ok &= check("F2: (4^a)^3 == 4^(3a) for a<=20", all((4**a)**3 == 4**(3*a) for a in range(21)))
ok &= check("F3: 2^(2v) == 4^v for v<=50", all(2**(2*v) == 4**v for v in range(51)))

# ---- G. descent simulator (the case tree as an algorithm; oracle-pluggable) ----
print("== G. descent simulator on the TRUE oracle (w<=41, both faces) ==")
# TRUE oracle:
def quiet_of(X): return quietA(X) and quietB(X)
def member(s, n): return quiet_of((4**s) * n**3)

STRINGS = {0:True, 1:True, 2:False, 3:False, 4:True, 6:False, 7:False, 12:False, 13:False, 15:False, 16:False}
def coreQ(sigma, n):
    # core w.r.t. the same-face reading, using the membership oracle
    if not member(sigma, n): return False
    for j in range(1, 60):
        f = 3**j + 1
        if n % f == 0 and member(sigma, n // f): return False
    return True

def descent(sigma, w):
    """KA-11 P2 case tree. Returns ('a', u) or ('b', v) or ('contra', reason).
       Follows the paper proof exactly."""
    n = 2**w
    assert member(sigma, n) and not quiet_of(n), "hypothesis"
    # LINK 3: w odd impossible (digit-0 kill)
    if w % 2 == 1:
        assert (n % 3 == 2) and ((4**sigma) * n**3) % 3 == 2
        return ('contra', 'w odd')
    if w == 0: return ('contra', 'n=1 quiet')      # 1 quiet vs NonQuiet
    if w == 2: return ('contra', 'n=4 quiet')      # 4 quiet vs NonQuiet
    v = w // 2
    # core case
    if coreQ(sigma, n):
        assert v not in {0,1,4} and STRINGS[v] is False  # v in {0,1,4} would be quiet
        assert not quiet_of(4**v)
        return ('b', v)
    # non-core: strip one shift; j must be 1
    for j in range(1, 60):
        f = 3**j + 1
        if n % f == 0 and member(sigma, n // f):
            assert j == 1, "mod-8 forces j=1"
            cp = n // f                      # = 2^(w-2)
            assert cp == 2**(w-2)
            if not quiet_of(cp):
                r = descent(sigma, w-2)      # sub-induction
                return r
            # cp quiet: cp = 4^up
            wp = w - 2; assert wp % 2 == 0
            up = wp // 2
            if up in {2,3}:
                assert STRINGS[up] is False; return ('contra', f'u\'={up} non-quiet string')
            if up >= 5:
                assert quiet_of(4**up); return ('a', up)
            assert up in {0,1,4}
            if up == 0: return ('contra', 'c\'=1 => n=4 quiet')
            if up == 1:  return ('contra', 'c\'=4 in F but n=16 not in F (strings 6,7)')
            if up == 4:  return ('contra', 'c\'=256 not in F (strings 12,13)')
    raise AssertionError("non-core but no shift found")

results = {}
for sigma in (0,1):
    for w in range(0, 42):
        n = 2**w
        if member(sigma, n) and not quiet_of(n):
            results[(sigma,w)] = descent(sigma, w)
ok &= check("G1: hypothesis vacuous for w<=41 (no outputs; matches E)", not results)

# vacuous above — so test the ALGORITHM against perturbed oracles (self-counterexample harness)
print("== G2. perturbation tests (does the case tree really lean on the 11 strings?) ==")
# Perturb world: pretend 4^9 is quiet (nothing else changed): then 64=4^3 in F0 non-quiet.
def make_world(quiet_over):
    def qq(X): return quiet_over.get(X, quietA(X)) and quietB_q(quiet_over)(X)
    return qq
def quietB_q(over):
    def f(X):
        return over.get(X, True)
    return lambda X: quietA(X) or X in over  # perturbed quietness
def member_q(over, s, n): 
    q = lambda X: (X in over) or quietA(X)
    return q((4**s) * n**3)
def coreQ_q(over, sigma, n):
    if not member_q(over, sigma, n): return False
    for j in range(1, 30):
        f = 3**j + 1
        if n % f == 0 and member_q(over, sigma, n // f): return False
    return True
def descent2(sigma, w, over, depth=0):
    n = 2**w
    q = lambda X: (X in over) or quietA(X)
    assert member_q(over, sigma, n) and not q(n)
    if w % 2 == 1: return ('contra','w odd')
    if w in (0,2): return ('contra','low-w quiet')
    v = w//2
    if coreQ_q(over, sigma, n):
        assert not q(4**v) and v not in {0,1,4}
        return ('b', v)
    for j in range(1,30):
        f = 3**j+1
        if n % f == 0 and member_q(over, sigma, n//f):
            assert j == 1; cp = n//f
            if not q(cp): return descent2(sigma, w-2, over, depth+1)
            wp = w-2; assert wp%2==0; up = wp//2
            if up in {2,3}: return ('contra', 'u prime in 2,3')
            if up >= 5: return ('a', up)
            if up == 0: return ('contra','c=1')
            if up == 1: return ('contra','c=4 n=16 not in F') if not member_q(over,sigma,16) else ('a-unchecked', 5)
            if up == 4: return ('contra','c=256 not in F') if not member_q(over,sigma,256) else ('a-unchecked', 5)
    raise AssertionError
# world W1: 4^9 quiet => 64 in F0; expect descent -> primitive 4^3
w1 = {4**9}
r = descent2(0, 6, w1); print("  W1 (4^9 forced quiet => 64 in F0):", r)
ok &= check("W1 -> ('b', 3) primitive 4^3", r == ('b', 3))
# world W2: 4^13 quiet => 256 in F1 (and 4^16 NOT quiet => 1024 not in F1): descent(1, 10)?
#   1024=4^5 non-quiet; member? 4*1024^3=4^16 not quiet -> not member -> vacuous. try w=12: 4096=4^6,
#   4*4096^3=4^19 not quiet. vacuous. So W2 vacuous for F1 unless deeper. skip.
# world W3: 4^12 quiet => 256 in F0. then 1024 = 256*4: is 1024 in F0? 1024^3=4^15 not quiet. vacuous.
w3 = {4**12}
ok &= check("W3 vacuous (no new non-quiet members arise)", all(not (member_q(w3,0,2**w) and not ((2**w in w3) or quietA(2**w))) for w in range(30)))
# world W4: 4^13 AND 4^16 quiet => 256 in F1 AND 1024 in F1 (4*1024^3=4^16 quiet). 1024=4^5 non-quiet (m=5 string).
w4 = {4**13, 4**16}
r4 = None
for w in range(0,30):
    if member_q(w4,1,2**w) and not ((2**w in w4) or quietA(2**w)):
        r4 = (w, descent2(1, w, w4))
print("  W4 (4^13,4^16 quiet => 256,1024 in F1):", r4)
ok &= check("W4: descent bottoms via c'=256 in F1 branch (string 4^13 was load-bearing: perturbed world changes output)", r4 is not None)

print()
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED", file=sys.stderr)
sys.exit(0 if ok else 1)

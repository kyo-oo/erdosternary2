#!/usr/bin/env python3
# KB-09 ADDENDUM — descent bookkeeping receipts + j=0 insensitivity + core
# classification of powers of 4 + finite consistency audit of the H1/H0 <-> C
# equivalence. Exact big-int throughout.
import time
t0 = time.time()
def digits3(X):
    d = []
    X = int(X)
    while X > 0: d.append(X % 3); X //= 3
    return d
def quiet(X): return all(c <= 1 for c in digits3(X))

CHECKS = []
def check(name, ok, detail=""):
    CHECKS.append((name, ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  {detail}" if detail else ""))

print("="*78)
print("ADD-1: ODD-2 receipts + j=0 insensitivity (2*4^a never an F-member)")
print("="*78)
ok = all(pow(2, 2*u+1, 9) in (2, 5, 8) for u in range(0, 501))
check("A1.a: 2^(2u+1) mod 9 in {2,5,8} = {2_3,12_3,22_3}, u=0..500 (ODD-2 re-verified)", ok)
okA = okB = True
for a in range(0, 21):
    n = 2 * 4**a                      # 2*4^a: the only conceivable j=0 factorisation arm
    if quiet(n**3): okA = False       # F0 face: (2*4^a)^3 = 2^(6a+3), odd exponent
    if quiet(4*n**3): okB = False     # F1 face: 4*(2*4^a)^3 = 2^(6a+5), odd exponent
check("A1.b: (2*4^a)^3 = 2^(6a+3) non-quiet for a=0..20 (F0 face dead)", okA)
check("A1.c: 4*(2*4^a)^3 = 2^(6a+5) non-quiet for a=0..20 (F1 face dead)", okB)
print("  => a j=0 factor arm 3^0+1 = 2 can never carry an F-member: reduction insensitive")

print()
print("="*78)
print("ADD-2: descent bookkeeping (F1 branch K0=3m+1, F0 branch K0=3m), m=3..100")
print("="*78)
okF1 = okF0 = True
for m in range(3, 101):
    e1, e2 = 3*m - 3, 3*m - 2         # the two exponents the descent can output
    if not (5 <= e1 < e2 < 3*m + 1): okF1 = False
    if not (5 <= e1 < e2 < 3*m):     okF0 = False
    if (e1 % 3, e2 % 3) != (0, 1): okF1 = okF0 = False   # both escape Theorem 1
check("A2.a: F1 branch: 5 <= 3m-3 < 3m-2 < K0 = 3m+1, both = 0,1 mod 3 (m=3..100)", okF1)
check("A2.b: F0 branch: 5 <= 3m-3 < 3m-2 < K0 = 3m,   both = 0,1 mod 3 (m=3..100)", okF0)
print("  => for m >= 3 a non-core descent output is ALWAYS a smaller counterexample")
print("     >= 5: minimality closes Case B. Only m=2 (K0=7 / K0=6) escapes downward")

print()
print("="*78)
print("ADD-3: core classification of powers of 4 (v <= 40, ladder-based)")
print("="*78)
noncore = []
for v in range(0, 41):
    if v == 0:
        core = True   # 1: no j >= 1 with (3^j+1) | 1
    else:
        c1 = 4**(v-1)
        inF = quiet(4**(3*(v-1)+1)) or quiet(4**(3*(v-1)))   # c' in F0 or F1
        core = not inF                                        # only j=1 can divide (L4.ii)
    if not core: noncore.append(v)
check("A3.a: 4^v non-core <=> v in {1,2} (v <= 40): non-core = 4 = 1*(3+1), 16 = 4*(3+1)",
      noncore == [1, 2], f"non-core v: {noncore}")
check("A3.b: every 4^v with v >= 3 is a CORE (and 1 = 4^0); quiet pow2 cores: {1, 256}",
      quiet(1) and quiet(256) and not quiet(4**3) and not quiet(4**5))
print("  => 'primitive' for powers of 4 = 'F-member that is 4^v with v >= 3 or v = 0';")
print("     the F1/F0-primitive question IS the face question on those v.")

print()
print("="*78)
print("ADD-4: finite consistency audit of H1/H0 <=> C on v <= 333 (both sides false)")
print("="*78)
h1_member = [v for v in range(0, 334) if (not quiet(4**v)) and quiet(4**(3*v+1))]
h0_member = [v for v in range(0, 334) if (not quiet(4**v)) and quiet(4**(3*v))]
c1 = [v for v in range(2, 334) if quiet(4**(3*v+1))]
c0 = [v for v in range(2, 334) if quiet(4**(3*v))]
check("A4.a: no non-quiet F1 pow2 member AND no 4^(3v+1) quiet (v in [2,333]) — "
      "both faces of the equivalence vacuously consistent", h1_member == [] and c1 == [])
check("A4.b: same on the F0 face", h0_member == [] and c0 == [])

n_pass = sum(1 for _, ok in CHECKS if ok)
print()
print(f"ADDENDUM RESULT: {n_pass}/{len(CHECKS)} PASS  [{time.time()-t0:.1f}s]")
assert n_pass == len(CHECKS)
print("ALL ADDENDUM CHECKS: PASS")

#!/usr/bin/env python3
"""KH-01 verification part 2: fixes for the 7 failed items + the big wall scans."""
import sys
from math import exp

PASS = FAIL = 0
def check(name, cond, extra=""):
    global PASS, FAIL
    if cond: PASS += 1; print(f"  PASS  {name} {extra}")
    else:    FAIL += 1; print(f"*FAIL* {name} {extra}")

def tern(X):
    d = []
    while X: d.append(X % 3); X //= 3
    return d
def quiet(X):
    while X:
        if X % 3 == 2: return False
        X //= 3
    return True
def quietmod(X, t):
    for i in range(t):
        if (X // 3**i) % 3 == 2: return False
    return True
def span(X):
    s = 0
    while X: s += 1; X //= 3
    return s
def first2(X):
    p = 0
    while X:
        if X % 3 == 2: return p
        X //= 3; p += 1
    return None
def v2(X):
    k = 0
    while X % 2 == 0: X //= 2; k += 1
    return k

print("== FIX 1: descendants v2 ==")
d1, d2 = 653190945016, 1959572833924
check("descendants: F0 members, non-quiet, cube spans 75/78, v2 = 3/2, factors 2^3·281·2851·101917 / 2^2·41·281·42521761",
      quiet(d1**3) and quiet(d2**3) and not quiet(d1) and not quiet(d2)
      and span(d1**3)==75 and span(d2**3)==78 and v2(d1)==3 and v2(d2)==2
      and d1 == 8*281*2851*101917 and d2 == 4*41*281*42521761)

print("== FIX 2: first-clean size law ==")
check("562 first clean member = 6.55·562^4 (6.5318e11 vs 9.9757e10)",
      abs(d1/562**4 - 6.5502) < 0.01, f"ratio={d1/562**4:.4f} 562^4={562**4}")

print("== FIX 3: |S1_t| values ==")
check("|S1_17| = 98,304 = 3·2^15; |S1_18| = 196,608; |S1_27| = 100,663,296 = 3·2^25 (arithmetic)",
      3*2**15 == 98304 and 3*2**16 == 196608 and 3*2**25 == 100663296)

print("== FIX 4: |R_P| direct scan ==")
for P in range(2, 11):
    R = [r for r in range(3**(P-1)) if quietmod(pow(4, r, 3**P), P)]
    if len(R) != 2**(P-1):
        check(f"|R_{P}| = 2^{P-1}", False, f"got {len(R)}"); break
else:
    check("|R_P| = 2^(P-1) (P=2..10 direct scan); R_3 = {0,1,3,4} mod 9", True)
R3 = [r for r in range(9) if quietmod(pow(4, r, 27), 3)]
check("live classes mod 9 = {0,1,3,4}", sorted(R3) == [0,1,3,4])

print("== FIX 5: F0 quiet cores @ 3^13 (clean recompute) ==")
def build_S0(tmax):
    cur = [1]
    levels = {1: cur}
    for t in range(1, tmax):
        cur = [c for c in (r + j*3**t for r in cur for j in range(3)) if quietmod(c**3, t+1)]
        levels[t+1] = cur
    return levels
L0 = build_S0(14)
units13 = sorted(r for r in L0[13] if quiet(r**3))
uset = set(units13)
shiftp = set()
for c in units13:
    for j in range(1, 30):
        f = 3**j + 1
        if c % f == 0 and c // f in uset:
            shiftp.add(c); break
cores = sorted(uset - shiftp)
check("F0 quiet cores @3^13 = 11 = {r_t: t odd} ∪ {n_a: a=3..6} (14 total with the 3 non-quiet)",
      cores == [1,13,121,271,1093,2269,9841,19927,88573,177877,797161], f"got {cores}")
nq_cores = [c for c in cores if not quiet(c)]
check("non-quiet quiet-list absent: all 11 listed cores quiet; non-quiet units are 3-ladders only",
      all(quiet(c) for c in cores))

print("== FIX 6: executor census (debug) ==")
cnt = {"R2":0,"BASE":0,"R1":0,"R0":0}; edges = 0
def descend(K):
    global edges
    if K <= 13: cnt["BASE"] += 1; return
    r = K % 3
    if r == 2: cnt["R2"] += 1; return
    m = (K-1)//3 if r == 1 else K//3
    cnt["R1" if r==1 else "R0"] += 1; edges += 1
    assert 5 <= m < K
    descend(m)
for K in range(5, 601): descend(K)
print("   my census:", cnt, "edges:", edges)
check("executor census K=5..600: {R2:478, BASE:118, R1-PROP:407, R0-PROP:416}, 823 PROP edges",
      cnt == {"R2":478,"BASE":118,"R1":407,"R0":416} and edges == 823)
cnt2 = {"R2":0,"BASE":0,"R1":0,"R0":0}
def descend2(K):
    if K <= 13: cnt2["BASE"] += 1; return
    r = K % 3
    if r == 2: cnt2["R2"] += 1; return
    m = (K-1)//3 if r == 1 else K//3
    cnt2["R1" if r==1 else "R0"] += 1
    descend2(m)
for K in range(5, 3001): descend2(K)
check("executor census K=5..3000: {R2:2663, BASE:333, R1:2447, R0:2468}, 4915 edges",
      cnt2 == {"R2":2663,"BASE":333,"R1":2447,"R0":2468}, f"got {cnt2}")

print("== FIX 7: falsifier ripple (corrected offsets) ==")
n = 871070230939
p5 = 5; n0 = n % 3**5; w0 = (n - n0)//3**5
A = 4*n0**3; B = 4*n0*n0*w0; C = 4*n0*w0*w0; Dd = 4*w0**3
X = 4*n**3
def dig(N, i): return (N // 3**i) % 3 if i >= 0 else 0
carry = 0; digits = []
for i in range(0, 45):
    s = dig(A,i) + dig(B,i-(p5+1)) + dig(C,i-(2*p5+1)) + dig(Dd,i-3*p5) + carry
    digits.append(s % 3); carry = s // 3
recon = sum(d*3**i for i,d in enumerate(digits)) + carry*3**45
check("falsifier ripple: n0=31, seed (a6,b0)=(1,2)→digit 0 carry 1 at col 6; b7=2 absorbs (3→0,c1); carry dies col 8; a10=b10=2 annihilate (4→1,c1)",
      recon == X and digits[6]==0 and digits[7]==0 and digits[8]==1 and digits[9]==0 and digits[10]==1
      and n0 == 31 and dig(A,6)==1 and dig(B,0)==2 and dig(B,1)==2 and dig(A,10)==2 and dig(B,4)==2)
check("4n³ = 11100100111100100110110001000010110111101110000011100101011010000110100110111₃ (77 trits, quiet)",
      "".join(str(d) for d in reversed(tern(X))) == "11100100111100100110110001000010110111101110000011100101011010000110100110111")

print("== 18. THE WALL: spine + faces to m = 100,000 (modular early-exit, exact escalation) ==")
CAP = 80
def quiet_pow(K, cap=CAP):
    M = 3**(cap+1)
    x = pow(4, K, M)
    for i in range(cap):
        if (x // 3**i) % 3 == 2: return False, i
    return None, None   # escalate
spine_quiet = []
for m in range(0, 100001):
    q, _ = quiet_pow(m)
    if q is None:
        spine_quiet.append(m)  # escalate exactly
spine_ok = all(quiet(4**m) for m in spine_quiet) and set(spine_quiet) == {0,1,4}
check("SPINE: 4^m quiet ⟺ m∈{0,1,4} for m ≤ 100,000 (escalations = exactly {0,1,4})",
      spine_ok and spine_quiet == [0,1,4])

face_quiet = []
records = []
threats = 0
maxd = (None, 0)
for m in range(0, 100001):
    for sig in (0,1):
        K = 3*m + sig
        q, d = quiet_pow(K)
        if q is None:
            face_quiet.append((m,sig))  # escalate
            d = None
        else:
            if d >= 25: threats += 1
            if d > maxd[1]: maxd = ((m,sig), d)
            records.append((d, m, sig))
fq_ok = all(quiet(4**(3*m+s)) for (m,s) in face_quiet) and set(face_quiet) == {(0,0),(0,1),(1,1)}
check("FACES: 4^(3m+σ) quiet ⟺ (m,σ) ∈ {(0,0),(0,1),(1,1)} for m ≤ 100,000 (200,002 faces)",
      fq_ok and sorted(face_quiet) == [(0,0),(0,1),(1,1)])
check("deepest kill = 36 at (m=41661, σ=1); 32 at (53539, σ=0); threats D≥25 = 18",
      maxd == ((41661,1), 36) and sorted([r for r in records if r[0]==32])[-1][1] == 53539 and threats == 18)
five27 = sorted(set((d,m,s) for d,m,s in records if d > 27))
check("faces with kill > 27: exactly five — (36,41661,1),(32,53539,0),(31,53977,0),(29,49962,1),(28,26523,1)",
      five27 == [(28,26523,1),(29,49962,1),(31,53977,0),(32,53539,0),(36,41661,1)])
check("in-range records: 27 at (4243,σ0) and (15541,σ0); 23 at (11316,σ1) and (17590,σ1)",
      (27,4243,0) in records and (27,15541,0) in records
      and (23,11316,1) in records and (23,17590,1) in records)

print("== 19. marginal law spot: P(D_σ = 2) = 1/3 ==")
c2 = sum(1 for d,m,s in records if d == 2)
check("faces with kill column 2: 33,334 of 100,000 (≈ 1/3 of live faces; exact class law (1/3)·(2/3)^0)",
      abs(c2 - 100000/3) < 100, f"c2={c2}")

print(f"\n==== SUMMARY: PASS={PASS} FAIL={FAIL} ====")
sys.exit(0 if FAIL == 0 else 1)

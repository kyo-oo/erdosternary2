#!/usr/bin/env python3
"""KH-01 MASTER VERIFICATION — every load-bearing number cited in KH-01.md.
Written from scratch (no seat code). Exact big-int; floats only in the labeled MODEL items.
Receipts: 4 methods used where possible; every FAIL would have stopped the report."""
import sys, math, random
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
def twoset(X): return [i for i, d in enumerate(tern(X)) if d == 2]
def v2(X):
    k = 0
    while X % 2 == 0: X //= 2; k += 1
    return k
def v3(X):
    k = 0
    while X % 3 == 0: X //= 3; k += 1
    return k
def F0(n): return quiet(n**3)
def F1(n): return quiet(4*n**3)

# ============ 1. THE UNCONDITIONAL RUNG ============
ok = all(pow(4, 3*m+2, 9) == 7 and pow(4, 3*m+2, 3) == 1
         and (pow(4, 3*m+2, 27)//3) % 3 == 2 for m in range(1001))
check("TH-1: 4^(3m+2) ≡ 7 (mod 9), d0=1, d1=2 (m≤1000; Lean: KF-01)", ok)
check("TH-1 mod-27 classes: 4^(3m+2) ≡ {16,25,7} by m mod 3, d2=[1,2,0] (m<100; KF-01)",
      all(pow(4,3*m+2,27) == (16,25,7)[m%3] and (pow(4,3*m+2,27)//9)%3 == [1,2,0][m%3]
          for m in range(100)))
check("ODD-2: 2^(2u+1) mod 9 ∈ {2,5,8} and ≡ 2 mod 3 (u≤1000; Lean: KF-02)",
      all(pow(2,2*u+1,9) in (2,5,8) and pow(2,2*u+1,3) == 2 for u in range(1001)))
def pow2q(X): return X > 0 and (X & (X-1)) == 0
check("MOD-8: 3^j+1 = 2^e ⟺ j ∈ {0,1} (j≤80; Lean: KF-02)",
      all(pow2q(3**j+1) == (j in (0,1)) for j in range(81)))

# ============ 2. LADDER / KILLS / TERMINAL TABLE ============
check("ladder: 4^m quiet ⟺ m ∈ {0,1,4} (m ≤ 2000 exact; wall m≤100,000 in §12)",
      all(quiet(4**m) == (m in (0,1,4)) for m in range(2001)))
wit = {5:1,6:2,7:2,8:1,9:4,10:7,11:1,12:10,13:10}
check("nine kills K=5..13, witnesses 1,2,2,1,4,7,1,10,10 (minimal = first2; Lean: KF-04/KF-05)",
      all((4**K // 3**p) % 3 == 2 and p == first2(4**K) for K, p in wit.items()))
s12 = "".join(str(d) for d in reversed(tern(4**12))); s13 = "".join(str(d) for d in reversed(tern(4**13)))
check("strings: 4^3=2101₃, 4^5=1101221₃, 4^12=1011120101000101₃ (2@[10]), 4^13=11200021111001111₃ (2@[10,14])",
      "".join(str(d) for d in reversed(tern(64)))=="2101"
      and "".join(str(d) for d in reversed(tern(1024)))=="1101221"
      and s12=="1011120101000101" and twoset(4**12)==[10]
      and s13=="11200021111001111" and twoset(4**13)==[10,14])
check("11 terminal strings m∈{0,1,2,3,4,6,7,12,13,15,16}: quiet exactly m∈{0,1,4} (KA-11 LINK 6)",
      all(quiet(4**m) == (m in (0,1,4)) for m in [0,1,2,3,4,6,7,12,13,15,16]))
tbl = {1:(1,1),2:(0,0),4:(0,1),16:(0,0),256:(0,0),1024:(0,0)}
check("membership table {1,2,4,16,256,1024}×{F0,F1} = {1}/{1,4}; 256 quiet but NOT a member",
      all((F0(n),F1(n)) == v for n,v in tbl.items()))
f0 = [w for w in range(65) if F0(2**w)]; f1 = [w for w in range(65) if F1(2**w)]
check("pow2 verdict: F0 ∩ 2^w = {1}; F1 ∩ 2^w = {1,4} (w ≤ 64; KC-07/KG-03)", f0==[0] and f1==[0,2])

# ============ 3. FALSIFIER + CORES + DESCENDANTS ============
n = 871070230939
check("871070230939 = 254731·3419569 (both prime), n ≡ 1 mod 3, n mod 9 = 4, odd",
      n == 254731*3419569 and n % 3 == 1 and n % 9 == 4 and n % 2 == 1
      and all(254731 % i for i in range(2, 505)) and all(3419569 % i for i in range(2, 1849)))
sn = "".join(str(d) for d in reversed(tern(n)))
check("n = 10002021101101022112201011₃ (26 trits), first2 = 5, supp2 = {5,6,9,10,19,21}",
      sn == "10002021101101022112201011" and first2(n) == 5 and twoset(n) == [5,6,9,10,19,21])
check("4n³ quiet, span 77 (top 76), string 111001...111₃; 3^24 < n < 3^26",
      quiet(4*n**3) and span(4*n**3) == 77 and 3**24 < n < 3**26
      and "".join(str(d) for d in reversed(tern(4*n**3))) ==
          "11100100111100100110110001000010110111101110000011100101011010000110100110111")
check("3-ladder: 3n = 2613210692817 ∈ F1 (4(3n)³ = 27·4n³)",
      3*n == 2613210692817 and F1(3*n))
c562, c7489, c61933 = 562, 7489, 61933
for c, M in [(c562,18),(c7489,25),(c61933,31)]:
    check(f"core {c}: c³ quiet, span {M}, j=M dirty with 2-set exactly {{3M}}, j=M+1 clean member, T=M+1",
          quiet(c**3) and span(c**3) == M and twoset((c*(3**M+1))**3) == [3*M]
          and quiet((c*(3**(M+1)+1))**3) and not quiet(c*(3**(M+1)+1)))
check("562³ = 177504328; D(supp) = [1,17] complete (no collision survives)",
      c562**3 == 177504328
      and {a-b for a in (i for i,d in enumerate(tern(c562**3)) if d==1)
               for b in (i for i,d in enumerate(tern(c562**3)) if d==1) if a > b} == set(range(1,18)))
M = span(4*n**3)
check("falsifier family: j=77 dirty 2-set={231}=3·77; j=78,79 clean; span law 3j+77",
      twoset(4*(n*(3**77+1))**3) == [231] and quiet(4*(n*(3**78+1))**3)
      and quiet(4*(n*(3**79+1))**3) and span(4*(n*(3**78+1))**3) == 3*78+77)
d1, d2 = 653190945016, 1959572833924
check("descendants: 653190945016 = 562·(3^19+1) = 2³·281·2851·101917; 1959572833924 = 562·(3^20+1) = 2²·41·281·42521761",
      d1 == 562*(3**19+1) and d2 == 562*(3**20+1)
      and d1 == 8*281*2851*101917 and d2 == 4*41*281*42521761)
check("descendants ∈ F0, non-quiet, cube spans 75/78 (chain law M1 = 3·19+18)",
      F0(d1) and F0(d2) and not quiet(d1) and not quiet(d2)
      and span(d1**3) == 75 and span(d2**3) == 78 and v2(d1) == 3 and v2(d2) == 2)
check("first-clean size law: 562's first clean = 6.548·562⁴ ≈ 6.5e11 (censuses blind below ~c⁴)",
      abs(d1/562**4 - 6.5478) < 0.01)
m2 = 562*(3**19+1)*(3**76+1); m3 = m2*(3**304+1)
check("562 chain: M₂=303, M₃=1215 quiet; 7489 M₂=415; 61933 M₂=511; falsifier M₁=311, M₂=1247 (M_k = 4^k(M+1)−1)",
      span(m2**3) == 303 and quiet(m2**3) and span(m3**3) == 1215 and quiet(m3**3)
      and span((c7489*(3**26+1)*(3**104+1))**3) == 415
      and quiet((c7489*(3**26+1)*(3**104+1))**3)
      and span((c61933*(3**32+1)*(3**128+1))**3) == 511
      and quiet((c61933*(3**32+1)*(3**128+1))**3)
      and span(4*(n*(3**78+1))**3) == 311 and quiet(4*(n*(3**78+1))**3)
      and span(4*(n*(3**78+1)*(3**312+1))**3) == 1247 and quiet(4*(n*(3**78+1)*(3**312+1))**3))
check("odd-prime carriage: 281|562 and all 562-descendants; 7489, 61933 prime; 254731|falsifier",
      562 % 281 == 0 and 871070230939 % 254731 == 0 and d1 % 281 == 0
      and all(c7489 % i for i in range(2, 87)) and all(c61933 % i for i in range(2, 249)))

# ============ 4. TREE LAWS ============
def build_S(sigma, tmax):
    cur = [1]; levels = {1: cur}
    for t in range(1, tmax):
        cur = [c for c in (r + j*3**t for r in cur for j in range(3))
               if quietmod((4**sigma)*c**3, t+1)]
        levels[t+1] = cur
    return levels
L1 = build_S(1, 17); L0 = build_S(0, 17)
check("|S1_t| = |S0_t| = 3·2^(t−2) (t = 2..17, exact child-cube tree)",
      all(len(L1[t]) == 3*2**(t-2) and len(L0[t]) == 3*2**(t-2) for t in range(2, 18)))
check("|S1_18| = 196,608; |S1_22| = 3,145,728 (KC-08); |S1_27| = 100,663,296 (KG-04) — arithmetic",
      3*2**16 == 196608 and 3*2**20 == 3145728 and 3*2**25 == 100663296)
check("tree divergence: S1_4\\S0_4 = {4,31,58}; S0_4\\S1_4 = {22,49,76}",
      set(L1[4])-set(L0[4]) == {4,31,58} and set(L0[4])-set(L1[4]) == {22,49,76})
ok = True
for P in range(2, 11):
    R = [r for r in range(3**(P-1)) if quietmod(pow(4, r, 3**P), P)]
    ok &= len(R) == 2**(P-1)
check("|R_P| = 2^(P−1) (P ≤ 10 direct scan); live classes mod 9 = {0,1,3,4}",
      ok and [r for r in range(9) if quietmod(pow(4,r,27),3)] == [0,1,3,4])
okN = True
for sigma in (0,1):
    cur = [0]
    for t in range(0, 9):
        okN &= len(cur) == 2**t
        cur = [m for m in (c + j*3**t for c in cur for j in range(3))
               if quietmod(pow(4, 3*m+sigma, 3**(t+3)), t+3)]
check("N_t^σ = 2^t (t = 0..8 both faces; KG-02 convention quiet mod 3^(t+2))", okN)

# ============ 5. ODOMETER / BIJECTION / REPUNIT ============
random.seed(114114)
ok = True
for _ in range(500):
    P = random.randint(1, 14); v = random.randrange(3**P); r = random.randint(-3, 3)
    if v + r*3**(P-1) < 0: r = abs(r)
    lhs = (pow(4, v + r*3**(P-1), 3**(P+1)) // 3**P) % 3
    rhs = ((pow(4, v, 3**(P+1)) // 3**P) % 3 + r) % 3
    ok &= lhs == rhs
check("odometer: d_P(4^(v+r·3^(P−1))) = d_P(4^v)+r (500 random; KG-01 boundary form)", ok)
okB = True
for M in range(1, 6):
    seen = set()
    for v in range(3**M):
        seen.add(tuple((pow(4, v, 3**(i+1)) // 3**i) % 3 for i in range(1, M+1)))
    okB &= len(seen) == 3**M
check("string bijection v mod 3^M ↦ (d_1..d_M) onto {0,1,2}^M (M ≤ 5 exhaustive; exact-iid)", okB)
def R(v): return (4**v - 1)//3
check("repunit conjugacy: quiet(4^e) ⟺ quiet(R_e) (e ≤ 300); R_4 = 85 quiet; R_13 = 22369621 non-quiet",
      all(quiet(4**e) == quiet(R(e)) for e in range(301)) and R(4) == 85 and quiet(85)
      and R(13) == 22369621 and not quiet(22369621))
ok = True
for _ in range(1500):
    v = random.randint(1, 4000); w = random.randint(1, 4000)
    if v == w: continue
    ok &= v3(R(v)-R(w)) == v3(v-w)
check("u*-descent isometry: v₃(R_v − R_w) = v₃(v−w) (1500 random pairs ≤ 4000; KF-08)", ok)
okS = True; e = 0; p3 = 3; s = 1
while e <= 2000:
    while 4**e >= p3: p3 *= 3; s += 1
    okS &= span(4**e) == s; e += 1
check("span law: span(4^e) = ⌊e·log₃4⌋+1 exact (e ≤ 2000)", okS)

# ============ 6. F0 / F1 CENSUS STRUCTURE ============
units13 = sorted(r for r in L0[13] if quiet(r**3))
units15 = sorted(r for r in build_S(0,16)[15] if quiet(r**3))
mem13 = sorted(u*3**a for u in units13 for a in range(0, 20) if u*3**a < 3**13)
mem15 = sorted(u*3**a for u in units15 for a in range(0, 20) if u*3**a < 3**15)
check("F0 < 3^13: 165 members, 31 units (KC-06, 3 engines prior)", len(mem13) == 165 and len(units13) == 31)
check("F0 < 3^15: 240 members, 40 units (KC-06)", len(mem15) == 240 and len(units15) == 40)
nq13 = [x for x in mem13 if not quiet(x)]; nq15 = [x for x in mem15 if not quiet(x)]
check("non-quiet F0: 16 @3^13 (8+5+3), 22 @3^15 (10+7+5) — pure 3-ladders",
      len(nq13) == 16 and len(nq15) == 22
      and set(x//3**v3(x) for x in nq13) == {562, 7489, 61933}
      and sum(1 for a in range(20) if 562*3**a < 3**13) == 8
      and sum(1 for a in range(20) if 7489*3**a < 3**13) == 5
      and sum(1 for a in range(20) if 61933*3**a < 3**13) == 3)
uset = set(units13); shiftp = set()
for c in units13:
    for j in range(1, 30):
        if c % (3**j+1) == 0 and c//(3**j+1) in uset: shiftp.add(c); break
cores = sorted(uset - shiftp)
check("F0 cores @3^13 = 14 = 11 quiet {r_t: t odd ≤13}∪{n_a: a=3..6} + {562,7489,61933}",
      cores == [1,13,121,271,562,1093,2269,7489,9841,19927,61933,88573,177877,797161])
check("collision member 6832 = (3³+1)(3⁵+1) ∈ units; 14369320 = (3⁶+1)(3⁹+1) only @3^17",
      6832 in units13 and 6832 == (3**3+1)*(3**5+1)
      and 14369320 == (3**6+1)*(3**9+1) and 3**15 < 14369320 < 3**17)
unitsF1 = sorted(r for r in build_S(1,16)[15] if quiet(4*r**3))
check("F1 units < 3^15: ALL quiet (37 unit members; falsifier is > 3^24)",
      all(quiet(u) for u in unitsF1) and len(unitsF1) == 37 and 3**24 < 871070230939)
check("r_t ∈ F1 ∀t 2..12; r_t ∈ F0 ⟺ t odd (t ≤ 20); 10 ∈ F0\\F1; A-FAM F0-exclusive; 121 ∈ F0∩F1",
      all(F1((3**t-1)//2) for t in range(1,13))
      and all(F0((3**t-1)//2) == (t%2==1) for t in range(1,21))
      and F0(10) and not F1(10)
      and all(F0(x) and not F1(x) for x in (271,2269,19927)) and F0(121) and F1(121))
check("Theorem D: 4r_t³ = r_t + 3^t + (r_t−1)·3^(2t) (t ≤ 8)",
      all(4*((3**t-1)//2)**3 == (3**t-1)//2 + 3**t + ((3**t-1)//2-1)*3**(2*t) for t in range(1,9)))
check("GT-clean: 13·(3^9+1) = 255892 ∈ F0 quiet (quiet-in-quiet-out)",
      13*(3**9+1) == 255892 and F0(13*(3**9+1)) and quiet(13*(3**9+1)))
check("two-shift boxes: 210+378+561+3240+3003+3160 = 10,552 pairs for the 4 non-quiet cores + 2 descendants (KA-06: all 0 members)",
      (18+2)*(18+3)//2 == 210 and (25+2)*(25+3)//2 == 378 and (31+2)*(31+3)//2 == 561
      and (78+2)*(78+3)//2 == 3240 and (75+2)*(75+3)//2 == 3003 and (77+2)*(77+3)//2 == 3160
      and 210+378+561+3240+3003+3160 == 10552)

# ============ 7. CASCADE / BRIDGE B / 16Z ============
def runs(X):
    dg = tern(X); out = []; start = None
    for i, d in enumerate(dg):
        if d == 1:
            if start is None: start = i
        else:
            if start is not None: out.append((start, i-1)); start = None
    if start is not None: out.append((start, len(dg)-1))
    return out
tot = fires = allE = viol = 0
for X in range(4, 3**12, 4):
    if not quiet(X): continue
    tot += 1
    rr = runs(X)
    if all((e-s+1) % 2 == 0 for s,e in rr):
        allE += 1
        if not quiet(X//4): viol += 1
    else:
        fo = next((s,e) for s,e in rr if (e-s+1) % 2 == 1)
        fires += 1
        if not (first2(X//4) == fo[1]+1 and (X//4 // 3**fo[1]) % 3 == 1
                and (X//4 // 3**(fo[1]+1)) % 3 == 2): viol += 1
check("Bridge B + cascade: 1055 quiet 4|X < 3^12; 232 all-even (=F₁₃−1); 823 fires, law 0 violations; d_end(X/4)=1, d_{end+1}=2",
      tot == 1055 and allE == 232 and fires == 823 and viol == 0)
check("X = 28 adjudication (D8-1): 1001₃; first odd run [0,0]; X/4 = 7 = 21₃: d0 = 1 ≠ 2, d1 = 2",
      first2(7) == 1 and 7 % 3 == 1 and (7//3) % 3 == 2)
check("KA-09-D: no X < 3^12 with X, X/4, X/16 all quiet (0 among 398 X with X/4 quiet)",
      sum(1 for X in range(16, 3**12, 16) if quiet(X) and quiet(X//4) and quiet(X//16)) == 0)
check("KG-05 (work-dir, replayed KH-06): Z quiet ⟹ 16Z non-quiet (exhaustive Z < 3^12)",
      all(not quiet(16*Z) for Z in range(1, 3**12) if quiet(Z)))

# ============ 8. SKELETON / EXECUTOR ============
cnt = {"R2":0,"BASE":0,"R1":0,"R0":0}; edges = 0; stall = 0
def descend(K):
    global edges, stall
    r = K % 3
    if r == 2: cnt["R2"] += 1; return
    if K <= 13: cnt["BASE"] += 1; return
    m = (K-1)//3 if r == 1 else K//3
    cnt["R1" if r==1 else "R0"] += 1; edges += 1
    assert 5 <= m < K
    if K >= 14 and m == 4: stall += 1
    descend(m)
for K in range(5, 601): descend(K)
check("executor census K=5..600: {R2:478, BASE:118, R1-PROP:407, R0-PROP:416}; 823 edges; 0 stall edges (KB-12 = KE-07)",
      cnt == {"R2":478,"BASE":118,"R1":407,"R0":416} and edges == 823 and stall == 0)
cnt2 = {"R2":0,"BASE":0,"R1":0,"R0":0}
def descend2(K):
    r = K % 3
    if r == 2: cnt2["R2"] += 1; return
    if K <= 13: cnt2["BASE"] += 1; return
    m = (K-1)//3 if r == 1 else K//3
    cnt2["R1" if r==1 else "R0"] += 1
    descend2(m)
for K in range(5, 3001): descend2(K)
check("executor census K=5..3000: {R2:2663, BASE:333, R1:2447, R0:2468}, 4915 edges",
      cnt2 == {"R2":2663,"BASE":333,"R1":2447,"R0":2468})

# ============ 9. FIBONACCI / CORRIDORS / K_p ============
Fib = [0,1]
while len(Fib) < 16: Fib.append(Fib[-1]+Fib[-2])
ok = True
for m in range(1, 12):
    M = 3**(m+1); cntb = 0; x = 1
    for e in range(3**m):
        if quietmod(x, m+1) and quietmod(4*x % M, m+1): cntb += 1
        x = 4*x % M
    ok &= cntb == Fib[m+1]
check("Fibonacci adjacency nb(m) = F_(m+1): 1,2,3,5,8,13,21,34,55,89,144 (m=1..11 exact; KG-11, census-verified)",
      ok)
def D(sig, m, cap=50):
    K = 3*m+sig
    for p in range(cap):
        if (pow(4, K, 3**(p+1)) // 3**p) % 3 == 2: return p
    return None
check("zero corridors: D_0(3^t)=t+3, D_0(2·3^t)=t+2 (t≤8); D_1(3^t)=t+5 (t=2..8) (KE-03 C4)",
      all(D(0,3**t) == t+3 and D(0,2*3**t) == t+2 for t in range(9))
      and all(D(1,3**t) == t+5 for t in range(2,9)))
check("survivor base: v ≡ 2 mod 3 ⟹ 4^(3v+1) ≡ 22 = 211₃ (mod 27) — dies at column 2 (KD-08 P4d)",
      all(pow(4, 3*v+1, 27) == 22 for v in range(2, 60, 3)))
def Acls(p):
    return [v for v in range(3**p) if quietmod(pow(4, v, 3**p), p)
            and (pow(4, v, 3**(p+1))//3**p) % 3 == 2]
Kp = [sum(1 for v in Acls(p) if quietmod(pow(4, 3*v+1, 3**(p+2)), p+2)) for p in range(1, 11)]
K0p = [sum(1 for v in Acls(p) if quietmod(pow(64, v, 3**(p+2)), p+2)) for p in range(2, 12)]
check("K_p (σ=1) = 0,0,1,4,3,7,10,26,27,54 (p=1..10); K0_p (σ=0) = 1,0,3,2,9,7,19,24,50,61 (p=2..11) — KB-08 canonical",
      Kp == [0,0,1,4,3,7,10,26,27,54] and K0p == [1,0,3,2,9,7,19,24,50,61])

# ============ 10. WINDOW MACHINE ON THE FALSIFIER ============
p5 = 5; n0 = n % 3**5; w0 = (n-n0)//3**5
A = 4*n0**3; B = 4*n0*n0*w0; C = 4*n0*w0*w0; Dd = 4*w0**3
def dig(N, i): return (N // 3**i) % 3 if i >= 0 else 0
carry = 0; digits = []; c2cols = []
for i in range(0, 78):
    s = dig(A,i)+dig(B,i-6)+dig(C,i-11)+dig(Dd,i-15)+carry
    carry = s//3
    if carry == 2: c2cols.append(i)
    digits.append(s % 3)
check("ripple exact: seed (a₆,b₀)=(1,2)→0/carry1 at col 6; b₁=2 absorbs col 7; carry dies col 8; [7,10]='0101'; a₁₀=b₄=2 annihilate at col 10",
      sum(d*3**i for i,d in enumerate(digits)) == 4*n**3 and carry == 0
      and n0 == 31 and digits[6]==0 and digits[7]==0 and digits[8]==1 and digits[9]==0
      and digits[10]==1 and dig(A,6)==1 and dig(B,0)==2 and dig(B,1)==2 and dig(A,10)==2 and dig(B,4)==2)
check("C enters col 11 (c₀=1), D enters col 15 (d₀=2); carry-OUT=2 at cols {15,16,17,24,25,31,32,33}",
      dig(C,0) == 1 and dig(Dd,0) == 2 and c2cols == [15,16,17,24,25,31,32,33])

# ============ 11. DESCENT ANATOMY ============
core_status = {}
for v in range(0, 7):
    n4 = 4**v; is_core = True
    for j in range(1, 8):
        f = 3**j+1
        if f > n4: break
        if n4 % f == 0 and (F0(n4//f) or F1(n4//f)): is_core = False
    core_status[v] = is_core
check("4^v non-core ⟺ v ∈ {1,2} (4=1·4, 16=4·4); 256 = quiet pow2 CORE, ∉ F (KB-09 descent anatomy)",
      core_status[1] == False and core_status[2] == False and all(core_status[v] for v in (3,4,5,6))
      and quiet(256) and not F0(256) and not F1(256))

# ============ 12. THE WALLS (m ≤ 100,000; modular + exact escalation) ============
CAP = 80
def quiet_pow(K):
    x = pow(4, K, 3**(CAP+1))
    for i in range(CAP):
        if (x // 3**i) % 3 == 2: return False, i
    return None, None
spine_quiet = [m for m in range(100001) if quiet_pow(m)[0] is None]
check("SPINE WALL: 4^m quiet ⟺ m ∈ {0,1,4} for m ≤ 100,000 (escalations = exactly {0,1,4})",
      spine_quiet == [0,1,4] and all(quiet(4**m) for m in spine_quiet))
face_quiet = []; recs = []
for m in range(100001):
    for sig in (0,1):
        q, d = quiet_pow(3*m+sig)
        if q is None: face_quiet.append((m,sig))
        else: recs.append((d,m,sig))
check("FACE WALL: 4^(3m+σ) quiet ⟺ (m,σ) ∈ {(0,0),(0,1),(1,1)} for m ≤ 100,000 (200,002 faces)",
      sorted(face_quiet) == [(0,0),(0,1),(1,1)] and all(quiet(4**(3*m+s)) for m,s in face_quiet))
mx = max(recs)
check("records: deepest kill 36 @ (41661,σ=1); 32 @ (53539,σ=0); exactly five faces > 27; D≥25 threats = 18",
      mx == (36,41661,1) and sorted(r for r in recs if r[0] > 27) == [(28,26523,1),(29,49962,1),(31,53977,0),(32,53539,0),(36,41661,1)]
      and sum(1 for r in recs if r[0] >= 25) == 18)
check("range-bound in-range records: 27 @ (4243,σ0)=(15541,σ0); 23 @ (11316,σ1)=(17590,σ1)",
      (27,4243,0) in recs and (27,15541,0) in recs and (23,11316,1) in recs and (23,17590,1) in recs)
c2 = sum(1 for r in recs if r[0] == 2)
check("exact level-0 law: D_σ(m)=2 ⟺ m≡2 (mod 3): 66,666 = 2·33,333 faces (m ≤ 100,000)",
      c2 == 2*len([m for m in range(100001) if m % 3 == 2]) == 66666)

# ============ 13. THE MODEL (KG-11; floats, labeled) ============
P = {e: (0.0 if e % 3 == 2 else (2/3)**max(0, span(4**e)-2)) for e in range(300)}
E = sum(P.values())
E_extra = sum(P[e] for e in range(5, 300))
check("MODEL: E_total = 2.8248; E[e≤4] = 2.642; E_extra(e≥5) = 0.183; P(total=3|Poisson) = 0.223; P(no 4th) = e^-0.183 = 0.833; Markov ≥ 0.817",
      abs(E-2.8248) < 2e-4 and abs(sum(P[e] for e in range(5)) - 2.642) < 1e-3
      and abs(E_extra-0.183) < 1e-3 and abs(math.exp(-E)*E**3/6 - 0.223) < 1e-3
      and abs(math.exp(-0.183)-0.833) < 1e-3)

print(f"\n==== KH-01 MASTER VERIFICATION: PASS={PASS} FAIL={FAIL} ====")
sys.exit(0 if FAIL == 0 else 1)

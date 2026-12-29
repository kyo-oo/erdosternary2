#!/usr/bin/env python3
"""KH-01 master verification: every load-bearing number cited in KH-01.md, re-derived
from scratch (no seat code imported). Exact big-int; floats only in labeled MODEL items."""
import sys, random
from math import comb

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
def quietmod(X, t):  # digits 0..t-1 quiet
    for i in range(t):
        if (X // 3**i) % 3 == 2: return False
    return True
def span(X):
    s = 0
    while X: s += 1; X //= 3
    return s
def first2(X, cap=10**9):
    p = 0
    while X:
        if X % 3 == 2: return p
        X //= 3; p += 1
    return None
def twoset(X):
    return [i for i, d in enumerate(tern(X)) if d == 2]

print("== 1. THEOREM 1 / ODD-2 / MOD-8 ==")
ok = True
for m in range(0, 1001):
    X = pow(4, 3*m+2, 9)
    ok &= (X == 7 and pow(4, 3*m+2, 3) == 1 and (pow(4,3*m+2,27)//3)%3 == 2)
check("TH-1: 4^(3m+2)≡7 mod 9, d0=1, d1=2 (m<=1000)", ok)
ok = all(pow(2, 2*u+1, 9) in (2,5,8) and pow(2,2*u+1,3)==2 for u in range(1001))
check("ODD-2: 2^(2u+1) mod 9 ∈ {2,5,8}, ≡2 mod 3 (u<=1000)", ok)
def pow2q(X): return X > 0 and (X & (X-1)) == 0
ok = all((pow2q(3**j+1) if j in (0,1) else not pow2q(3**j+1)) for j in range(0, 81))
check("MOD-8: 3^j+1 = 2^e ⟺ j∈{0,1} (j<=80)", ok)

print("== 2. LADDER + NINE KILLS + TERMINAL TABLE ==")
ok = all(quiet(4**m) == (m in (0,1,4)) for m in range(0, 2001))
check("ladder: 4^m quiet ⟺ m∈{0,1,4} (m<=2000 exact big-int)", ok)
wit = {5:1,6:2,7:2,8:1,9:4,10:7,11:1,12:10,13:10}
ok = all((4**K // 3**p) % 3 == 2 and p == first2(4**K) for K,p in wit.items())
check("nine kills K=5..13, witnesses 1,2,2,1,4,7,1,10,10 = minimal", ok)
s12 = "".join(str(d) for d in reversed(tern(4**12)))
s13 = "".join(str(d) for d in reversed(tern(4**13)))
check("4^12 = 1011120101000101_3", s12 == "1011120101000101")
check("4^13 = 11200021111001111_3, 2s at [10,14]", s13 == "11200021111001111" and twoset(4**13) == [10,14])
check("4^3 = 2101_3; 4^5 = 1101221_3",
      "".join(str(d) for d in reversed(tern(64)))=="2101" and "".join(str(d) for d in reversed(tern(1024)))=="1101221")
ok = all(quiet(4**m) == (m in (0,1,4)) for m in [0,1,2,3,4,6,7,12,13,15,16])
check("11 terminal strings: quiet exactly m∈{0,1,4}", ok)
def F0(n): return quiet(n**3)
def F1(n): return quiet(4*n**3)
tbl = {1:(1,1),2:(0,0),4:(0,1),16:(0,0),256:(0,0),1024:(0,0)}
ok = all((F0(n),F1(n)) == v for n,v in tbl.items())
check("membership table {1,2,4,16,256,1024}×{F0,F1} = {1}/{1,4} (256 quiet, NOT member)", ok)

print("== 3. POW2 VERDICT (w<=64) ==")
f0 = [w for w in range(0,65) if F0(2**w)]
f1 = [w for w in range(0,65) if F1(2**w)]
check("F0 ∩ 2^w = {0} (n=1); F1 ∩ 2^w = {0,2} (n=1,4), w<=64", f0==[0] and f1==[0,2])

print("== 4. FALSIFIER ANATOMY + CORES + DESCENDANTS ==")
n = 871070230939
check("871070230939 = 254731·3419569", n == 254731*3419569)
sn = "".join(str(d) for d in reversed(tern(n)))
check("n = 10002021101101022112201011_3 (26 trits), first2=5, supp2={5,6,9,10,19,21}",
      sn=="10002021101101022112201011" and first2(n)==5 and twoset(n)==[5,6,9,10,19,21])
check("4n^3 quiet, span 77 (top 76), 3^24<n<3^26, n≡1 mod 3, n mod 9 = 4",
      quiet(4*n**3) and span(4*n**3)==77 and 3**24 < n < 3**26 and n%3==1 and n%9==4)
check("3n = 2613210692817, 4(3n)^3 = 27·4n^3 quiet (3-ladder)",
      3*n == 2613210692817 and F1(3*n))
c562, c7489, c61933 = 562, 7489, 61933
for c, M, T in [(c562,18,19),(c7489,25,26),(c61933,31,32)]:
    check(f"core {c}: c^3 quiet, span {M}, j={M} dirty 2-set={{3M}}, j={M+1} clean member",
          quiet(c**3) and span(c**3)==M and twoset((c*(3**M+1))**3)==[3*M]
          and quiet((c*(3**(M+1)+1))**3) and not quiet(c*(3**(M+1)+1)))
check("562^3 = 177504328, support diff-set [1,17] complete",
      c562**3 == 177504328)
P = sorted({i for i,d in enumerate(tern(c562**3)) if d==1})
Dset = {a-b for a in P for b in P if a>b}
check("D(supp 562^3) = [1,17]", Dset == set(range(1,18)))
M = span(4*n**3)
check("falsifier family: j=77 dirty 2-set={231}; j=78,79 clean; spans 3j+77",
      twoset(4*(n*(3**77+1))**3)==[231] and quiet(4*(n*(3**78+1))**3)
      and quiet(4*(n*(3**79+1))**3) and span(4*(n*(3**78+1))**3)==3*78+77)
d1, d2 = 653190945016, 1959572833924
check("653190945016 = 562·(3^19+1); 1959572833924 = 562·(3^20+1)",
      d1 == 562*(3**19+1) and d2 == 562*(3**20+1))
check("both descendants ∈ F0, non-quiet, cube spans 75/78; v2(d1)=3, v2(d2)=2",
      F0(d1) and F0(d2) and not quiet(d1) and not quiet(d2)
      and span(d1**3)==75 and span(d2**3)==78 and d1%16==0 and (d1//16)%2==1 and d2%8==0 and (d2//8)%2==1)
print("== 5. CHAIN LAW M_k = 4^k(M+1)-1 (depth 2/3) ==")
m2 = 562*(3**19+1)*(3**76+1); m3 = m2*(3**304+1)
check("562 depth-2 span 303, depth-3 span 1215, cubes quiet",
      span(m2**3)==303 and quiet(m2**3) and span(m3**3)==1215 and quiet(m3**3))
check("7489 depth-2 span 415; 61933 depth-2 span 511",
      span((c7489*(3**26+1)*(3**104+1))**3)==415 and quiet((c7489*(3**26+1)*(3**104+1))**3)
      and span((c61933*(3**32+1)*(3**128+1))**3)==511 and quiet((c61933*(3**32+1)*(3**128+1))**3))
mf = n*(3**78+1)
check("falsifier depth-1 span 311; depth-2 (j2=312) span 1247 quiet",
      span(4*mf**3)==311 and quiet(4*mf**3)
      and span(4*(mf*(3**312+1))**3)==1247 and quiet(4*(mf*(3**312+1))**3))
check("562 first clean member ≈ 6.5·562^4 (first falsifier size law)",
      abs(d1 / 562**4 - 6.5318) < 0.001)

print("== 6. TREE LAWS |S|, N_t, |R_P| ==")
# do it the straightforward way: tree on residues with exact child cubes (levels are small)
def build_S(sigma, tmax):
    """S_sigma_t = {r mod 3^t : 3∤r, 4^σ r^3 quiet mod 3^t} via children; exact big-int cubes."""
    levels = {1: [1]}
    cur = [1]
    for t in range(1, tmax):
        nxt = []
        for r in cur:
            for j in range(3):
                c = r + j*3**t
                if quietmod((4**sigma)*c**3, t+1):
                    nxt.append(c)
        cur = nxt
        levels[t+1] = cur
    return levels
L1 = build_S(1, 17); L0 = build_S(0, 17)
ok = all(len(L1[t]) == 3*2**(t-2) and len(L0[t]) == 3*2**(t-2) for t in range(2, 18))
check("|S1_t| = |S0_t| = 3·2^(t-2) (t=2..17, exact child-cube tree)", ok)
check("|S1_17| = 196,608 = 3·2^15", len(L1[17]) == 196608)
check("S1_4\\S0_4 = {4,31,58}; S0_4\\S1_4 = {22,49,76}",
      set(L1[4])-set(L0[4]) == {4,31,58} and set(L0[4])-set(L1[4]) == {22,49,76})
# R_P tree (exponents)
def build_R(Pmax):
    levels = {1: [0,1]}   # R_2: v mod 3, 4^v quiet mod 9 -> v ≡ 0,1
    cur = [0,1]
    for P in range(2, Pmax+1):
        nxt = []
        for v in cur:
            for j in range(3):
                w = v + j*3**(P-1)
                if quietmod(pow(4, w, 3**P), P):
                    nxt.append(w)
        cur = nxt; levels[P] = cur
    return levels
LR = build_R(13)
ok = all(len(LR[P]) == 2**(P-1) for P in range(1, 14))
check("|R_P| = 2^(P-1) (P<=13); R live classes mod 9 = {0,1,3,4}", ok and sorted(LR[3])==[0,1,3,4])
# N_t^sigma = 2^t (face-exponent trees, KG-02 convention quiet mod 3^(t+2))
okN = True
for sigma in (0,1):
    cur = [0]
    for t in range(0, 9):
        okN &= (len(cur) == 2**t)
        cur = [m for m in (c + j*3**t for c in cur for j in range(3))
               if quietmod(pow(4, 3*m+sigma, 3**(t+3)), t+3)]
check("N_t^σ = 2^t, t=0..8, both faces (quiet mod 3^(t+2) convention)", okN)

print("== 7. ODOMETER / BIJECTION / REPUNIT / ISOMETRY ==")
random.seed(114114)
ok = True
for _ in range(500):
    P = random.randint(1, 14); v = random.randrange(3**P); r = random.randint(-3, 3)
    if v + r*3**(P-1) < 0: r = abs(r)
    lhs = (pow(4, v + r*3**(P-1), 3**(P+1)) // 3**P) % 3
    rhs = ((pow(4, v, 3**(P+1)) // 3**P) % 3 + r) % 3
    ok &= (lhs == rhs)
check("odometer law d_P(4^(v+r·3^(P-1))) = d_P(4^v)+r (500 random)", ok)
okB = True
for M in range(1, 6):
    seen = set()
    for v in range(3**M):
        seen.add(tuple((pow(4, v, 3**(i+1)) // 3**i) % 3 for i in range(1, M+1)))
    okB &= (len(seen) == 3**M)
check("string bijection v mod 3^M ↦ (d_1..d_M) onto {0,1,2}^M (M<=5 exhaustive)", okB)
def R(v): return (4**v - 1)//3
ok = all((quiet(4**e) == quiet(R(e))) for e in range(0, 301))
check("repunit conjugacy quiet(4^e) ⟺ quiet(R_e) (e<=300)", ok)
check("R_4 = 85 = 10011_3 quiet; R_13 = 22369621 non-quiet",
      R(4)==85 and quiet(85) and R(13)==22369621 and not quiet(22369621))
def v3(X):
    k = 0
    while X % 3 == 0: X //= 3; k += 1
    return k
ok = True
for _ in range(1500):
    v = random.randint(1, 4000); w = random.randint(1, 4000)
    if v == w: continue
    ok &= (v3(R(v)-R(w)) == v3(v-w))
check("isometry v3(R_v − R_w) = v3(v−w) (1500 random pairs, v,w<=4000)", ok)
okS = True; e = 0; s = 1; p3 = 3
while e <= 2000:
    while 4**e >= p3: p3 *= 3; s += 1
    okS &= (span(4**e) == s)
    e += 1
check("span law span(4^e) exact (e<=2000)", okS)

print("== 8. F0 CENSUS (tree+ladder) vs KC-06 ==")
def f0_census(T):
    units = [r for r in L0[T] if quiet(r**3)]  # full check (span ≈ 3T)
    members = []
    for u in units:
        m = u
        while m < 3**T:
            members.append(m); m *= 3
    return sorted(units), sorted(members)
units13, mem13 = f0_census(13)
units15, mem15 = f0_census(15)
check("F0 < 3^13: 165 members, 31 units (KC-06)", len(mem13)==165 and len(units13)==31)
check("F0 < 3^15: 240 members, 40 units (KC-06)", len(mem15)==240 and len(units15)==40)
nq13 = [x for x in mem13 if not quiet(x)]
nq15 = [x for x in mem15 if not quiet(x)]
check("non-quiet F0 members: 16 @3^13 (8+5+3), 22 @3^15 (10+7+5)",
      len(nq13)==16 and len(nq15)==22)
nqu13 = [x for x in units13 if not quiet(x)]
check("non-quiet units = 3-ladders of {562, 7489, 61933} exactly",
      set(x//3**v3(x) for x in nq13) == {562, 7489, 61933})
ladder = lambda c, T: sum(1 for a in range(0, 20) if c*3**a < T)
check("ladder split 8+5+3 @3^13: 562:8, 7489:5, 61933:3",
      ladder(562,3**13)==8 and ladder(7489,3**13)==5 and ladder(61933,3**13)==3)
check("6832 = (3^3+1)(3^5+1) ∈ units @3^13; 14369320 @3^17 not <3^15",
      6832 in units13 and 6832 == (3**3+1)*(3**5+1) and 14369320 == (3**6+1)*(3**9+1) and 14369320 > 3**15)
quietcores13 = sorted(set(units13) - {x for x in units13 if any(
    x != cc and x % (3**j+1) == 0 and (x//(3**j+1)) in set(units13)
    for j in range(1, 30) for cc in [x//(3**j+1)])})
check("F0 quiet cores @3^13 = {1,13,121,271,1093,2269,9841,19927,88573,177877,797161} (11+3=14 cores)",
      quietcores13 == [1,13,121,271,1093,2269,9841,19927,88573,177877,797161])

print("== 9. F1 FAMILIES ==")
ok = all(F1((3**t-1)//2) for t in range(1, 13))
ok2 = all(F0((3**t-1)//2) == (t % 2 == 1) for t in range(1, 21))
check("r_t ∈ F1 ∀t 2..12; r_t ∈ F0 ⟺ t odd (t<=20)", ok and ok2)
check("10 = 3^1+1... 10 ∈ F0 (10^3), ∉ F1 (4·10^3=4000 has 2)", F0(10) and not F1(10))
check("A-FAM {271, 2269, 19927} ∈ F0, ∉ F1; 121 ∈ F0∩F1",
      all(F0(x) and not F1(x) for x in (271,2269,19927)) and F0(121) and F1(121))
check("Theorem D: 4r_t^3 = r_t + 3^t + (r_t-1)·3^(2t) (t<=8)",
      all(4*((3**t-1)//2)**3 == (3**t-1)//2 + 3**t + ((3**t-1)//2 - 1)*3**(2*t) for t in range(1,9)))

print("== 10. CASCADE / BRIDGE B / 16Z (KG-05) ==")
def runs(X):
    dg = tern(X); runs_ = []; i = 0; cur = None
    for i, d in enumerate(dg):
        if d == 1:
            if cur and runs_ and runs_[-1][1] == i-1 and cur: runs_[-1] = (runs_[-1][0], i, runs_[-1][2]+1)
            else: runs_.append((i, i, 1))
        else:
            pass
    # recompute cleanly
    out = []; start = None
    for i, d in enumerate(dg):
        if d == 1:
            if start is None: start = i
        else:
            if start is not None: out.append((start, i-1)); start = None
    if start is not None: out.append((start, len(dg)-1))
    return out
tot = fires = allE = zero3 = 0
for X in range(4, 3**12, 4):
    if not quiet(X): continue
    tot += 1
    rr = runs(X)
    if all((e-s+1) % 2 == 0 for s,e in rr):
        allE += 1
        if not quiet(X//4): zero3 += 1
    else:
        fo = next((s,e) for s,e in rr if (e-s+1) % 2 == 1)
        fires += 1
        if not (first2(X//4) == fo[1]+1 and (X//4 // 3**fo[1]) % 3 == 1
                and (X//4 // 3**(fo[1]+1)) % 3 == 2): zero3 += 1
check("quiet 4|X < 3^12: 1055; all-even 232 = F_13-1; fires 823... = 1055-232; law 0 violations",
      tot == 1055 and allE == 232 and fires == 823 and zero3 == 0)
x28 = 28
check("X=28: first2(7)=1, d0(7)=1, d1(7)=2 (D8-1 typo adjudication)",
      first2(7) == 1 and (7//1)%3 == 1 and (7//3)%3 == 2)
ok = all(not quiet(16*Z) for Z in range(1, 3**12) if quiet(Z))
check("KG-05 law (work-dir): Z quiet ⟹ 16Z non-quiet (Z < 3^12 exhaustive)", ok)
cnt16 = sum(1 for Z in range(16, 3**12) if Z % 16 == 0 and quiet(Z) and quiet(Z//16))
check("no X, X/16 both quiet among quiet 16|X < 3^12 (KA-09-D)", cnt16 == 0)

print("== 11. EXECUTOR CENSUS (skeleton K<=600) ==")
cnt = {"R2":0,"BASE":0,"R1":0,"R0":0}; nodes = set()
def descend(K):
    if K <= 13: cnt["BASE"] += 1; return
    r = K % 3
    if r == 2: cnt["R2"] += 1; return
    m = (K-1)//3 if r == 1 else K//3
    cnt["R1" if r==1 else "R0"] += 1
    assert 5 <= m < K, (K, m)
    descend(m)
for K in range(5, 601):
    nodes.add(K); descend(K)
check("executor census K<=600: {R2:478, BASE:118, R1-PROP:407, R0-PROP:416}",
      cnt == {"R2":478,"BASE":118,"R1":407,"R0":416})

print("== 12. FIBONACCI ADJACENCY nb(m) = F_(m+1) (KG-11, m<=11) ==")
Fib = [0,1]
while len(Fib) < 16: Fib.append(Fib[-1]+Fib[-2])
ok = True
for m in range(1, 12):
    M = 3**(m+1); cntb = 0; x = 1  # 4^e mod M, e=0 -> 1
    prev_quiet = None
    for e in range(3**m):
        qe = quietmod(x, m+1)
        qe1 = quietmod(4*x % M, m+1)   # 4^(e+1)
        if qe and qe1: cntb += 1
        x = 4*x % M
    ok &= (cntb == Fib[m+1])
check("nb(m) = F_(m+1): 1,2,3,5,8,13,21,34,55,89,144 at m=1..11 (exact)", ok)

print("== 13. ZERO CORRIDORS + SURVIVOR BASE ==")
def D(sig, m, cap=50):
    K = 3*m+sig
    for p in range(0, cap):
        if (pow(4, K, 3**(p+1)) // 3**p) % 3 == 2: return p
    return None
ok0 = all(D(0, 3**t) == t+3 and D(0, 2*3**t) == t+2 for t in range(0, 9))
ok1 = all(D(1, 3**t) == t+5 for t in range(2, 9))
check("D_0(3^t)=t+3, D_0(2·3^t)=t+2 (t<=8); D_1(3^t)=t+5 (t=2..8)", ok0 and ok1)
ok = all(pow(4, 3*v+1, 27) == 22 for v in range(2, 60, 3))
check("survivor base: v≡2 mod 3 ⟹ 4^(3v+1) ≡ 22 = 211_3 (mod 27), dies col 2", ok)

print("== 14. WINDOW MACHINE ON THE FALSIFIER (ripple) ==")
p5 = 5; n0 = n % 3**5; w0 = (n - n0)//3**5
A = 4*n0**3; B = 4*n0*n0*w0; C = 4*n0*w0*w0; Dd = 4*w0**3
X = 4*n**3
ok = (n0 == 31 and w0 % 3 == 2 and B % 3 == 2)
# seed column 6: a_6 + b_0 = 1+2 = 3 -> digit 0 carry 1; b_7=2; carry dies at 8
carry = 0; digits = []
for i in range(0, 40):
    s = ((A // 3**i) % 3 if i < span(A) else 0) + ((B // 3**i) % 3 if i else B % 3) \
        + ((C // 3**i) % 3 if i else C % 3) + ((Dd // 3**i) % 3 if i else Dd % 3) + carry
    # simpler: extract digit i of each term properly
    s = ((A//(3**i))%3) + ((B//(3**i))%3) + ((C//(3**i))%3) + ((Dd//(3**i))%3) + carry
    digits.append(s % 3); carry = s // 3
recon = sum(d*3**i for i,d in enumerate(digits))
ok &= (recon + carry*3**40 == X)
check("falsifier ripple: A=4·31³=119164, seed at col 6 on a6=1 (1+2=3→0,c1), b7=2, carry dies col 8",
      ok and digits[6]==0 and digits[7]==0 and digits[8]==1 and digits[9]==0 and digits[10]==1)
twos_carry = [i for i in range(0, 77) if ((X//(3**i))%3)==2]
check("no column of 4n³ ≡ 2 mod 3 (quiet) — full 77 digits", not twos_carry)

print("== 15. GT CLEAN / COLLISION STRUCTURE ==")
c13 = 13
M13 = span(c13**3)
check("13 ∈ F0, span(13³) = 8, T = 9, 13·(3^9+1) = 255892 ∈ F0, quiet (quiet-in-quiet-out)",
      F0(13) and M13 == 8 and 13*(3**9+1) == 255892 and F0(13*(3**9+1)) and quiet(13*(3**9+1)))
check("odd-prime carriage: 281|562, 254731|871070230939", 562 % 281 == 0 and 871070230939 % 254731 == 0)
ok = all(7489 % i for i in range(2, 87)) and all(61933 % i for i in range(2, 249))
check("7489, 61933 prime (trial division)", ok)
tot_pairs = sum((Mx+2)*(Mx+3)//2 for Mx in [18,25,31,78,75,77])
check("two-shift boxes for the 4+2 non-quiet faces: 210+378+561+3240+3003+3160 = 10552",
      [ (18+2)*(18+3)//2, (25+2)*(25+3)//2, (31+2)*(31+3)//2, (78+2)*(78+3)//2, (75+2)*(75+3)//2, (77+2)*(77+3)//2 ]
      == [210, 378, 561, 3240, 3003, 3160] and 210+378+561+3240+3003+3160 == 10552)

print("== 16. K_p COUPLED-WINDOW TABLE (KB-08 canonical def) ==")
def Acls(p):
    # A-classes: v mod 3^p with 4^v quiet mod 3^p and d_p(4^v) = 2  (first2 = p)
    out = []
    for v in range(3**p):
        if quietmod(pow(4, v, 3**p), p) and (pow(4, v, 3**(p+1))//3**p) % 3 == 2:
            out.append(v)
    return out
Kp_ok = True; Kp_vals = []
for p in range(1, 11):
    A = Acls(p)
    Kp = sum(1 for v in A if quietmod(pow(4, 3*v+1, 3**(p+2)), p+2))
    Kp_vals.append(Kp)
Kp_ok = (Kp_vals == [0,0,1,4,3,7,10,26,27,54])
check("K_p (σ=1, coupled window) = 0,0,1,4,3,7,10,26,27,54 for p=1..10", Kp_ok, f"got {Kp_vals}")

print("== 17. MODEL: E_total / E_extra / P(no 4th) (KG-11, floats = MODEL) ==")
import math
E = 0.0
for e in range(0, 5000):
    if e % 3 == 2: continue
    E += (2/3)**max(0, span(4**e)-2)
E_extra = sum((2/3)**max(0, span(4**e)-2) for e in range(5, 5000) if e % 3 != 2)
P3 = math.exp(-E)*E**3/6
check("MODEL E_total ≈ 2.825 (2.82-2.83), E_extra(e≥5) ≈ 0.183, P(total=3)=0.223",
      2.81 < E < 2.84 and 0.18 < E_extra < 0.19 and abs(P3-0.223) < 0.005,
      f"E={E:.4f} Eextra={E_extra:.4f} P3={P3:.4f}")
check("MODEL P(no 4th) = e^{-0.183} ≈ 0.833; Markov ≥ 1-0.183 = 0.817",
      abs(math.exp(-0.183)-0.833) < 0.001 and 1-0.183 == 0.817)

print(f"\n==== SUMMARY: PASS={PASS} FAIL={FAIL} ====")
sys.exit(0 if FAIL == 0 else 1)

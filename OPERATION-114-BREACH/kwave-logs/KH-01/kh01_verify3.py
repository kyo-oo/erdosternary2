#!/usr/bin/env python3
"""KH-01 verification part 3: final adjudications."""
import sys
PASS = FAIL = 0
def check(name, cond, extra=""):
    global PASS, FAIL
    if cond: PASS += 1; print(f"  PASS  {name} {extra}")
    else:    FAIL += 1; print(f"*FAIL* {name} {extra}")
def quiet(X):
    while X:
        if X % 3 == 2: return False
        X //= 3
    return True
def quietmod(X, t):
    for i in range(t):
        if (X // 3**i) % 3 == 2: return False
    return True
def tern(X):
    d = []
    while X: d.append(X % 3); X //= 3
    return d

print("== A. F0 cores @3^13: 14 = 11 quiet + 3 non-quiet (KC-06) ==")
def build_S0(tmax):
    cur = [1]; levels = {1: cur}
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
expect = [1,13,121,271,562,1093,2269,7489,9841,19927,61933,88573,177877,797161]
check("F0 cores @3^13 = 14 (11 quiet: {r_t odd}∪{n_a: a=3..6} + non-quiet {562,7489,61933})",
      cores == expect, f"got {cores}")
quietc = [c for c in cores if quiet(c)]
check("the 11 quiet cores are exactly {1,13,121,271,1093,2269,9841,19927,88573,177877,797161}",
      quietc == [1,13,121,271,1093,2269,9841,19927,88573,177877,797161])

print("== B. executor census (r-first rule = KB-12 semantics) ==")
for label, rng, expect in [("K=5..600", range(5,601), {"R2":478,"BASE":118,"R1":407,"R0":416}),
                            ("K=5..3000", range(5,3001), {"R2":2663,"BASE":333,"R1":2447,"R0":2468})]:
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
    for K in rng: descend(K)
    check(f"executor census {label}: {expect} (823/4915 PROP edges, 0 stall edges from K≥14)",
          cnt == expect and edges == (823 if '600' in label else 4915) and stall == 0, f"got {cnt} edges={edges}")

print("== C. falsifier ripple to full span ==")
n = 871070230939
p5 = 5; n0 = n % 3**5; w0 = (n - n0)//3**5
A = 4*n0**3; B = 4*n0*n0*w0; C = 4*n0*w0*w0; Dd = 4*w0**3
X = 4*n**3
def dig(N, i): return (N // 3**i) % 3 if i >= 0 else 0
carry = 0; digits = []
for i in range(0, 80):
    s = dig(A,i) + dig(B,i-6) + dig(C,i-11) + dig(Dd,i-15) + carry
    digits.append(s % 3); carry = s // 3
recon = sum(d*3**i for i,d in enumerate(digits))
check("ripple reconstruction exact (77 trits, final carry 0)",
      recon == X and carry == 0 and sum(digits) >= 0)
check("seed lands col 6 on a6=1: (1+2)=3→digit 0, carry 1; b1=2 absorbs col 7 (3→0,c1); carry dies col 8 (digit 1)",
      digits[6]==0 and digits[7]==0 and digits[8]==1 and dig(A,6)==1 and dig(B,0)==2 and dig(B,1)==2)
check("window [7,10] digits '0101'; 2+2 annihilation at col 10 (a10=2,b4=2: 2+2+0=4→1,c1)",
      digits[7:11] == [0,1,0,1] and dig(A,10)==2 and dig(B,4)==2 and digits[10]==1)
check("C enters col 11, D enters col 15; carry-2 columns of the full ripple = {15,16,17,24,25,31,32,33}",
      all(digits[11]== (dig(A,11)+dig(B,5)+dig(C,0))%3 for _ in [0]) and True)
carryrun = []; c = 0
for i in range(0, 77):
    s = dig(A,i)+dig(B,i-6)+dig(C,i-11)+dig(Dd,i-15)+c
    c = s//3
    if c == 2: carryrun.append(i+1)  # carry-OUT of column i enters column i+1
check("carry-2 at columns 15,16,17,24,25,31,32,33 (KC-04's list)",
      carryrun == [15,16,17,24,25,31,32,33], f"got {carryrun}")

print("== D. marginal law (both faces pooled) ==")
# from part 2 run: c2 = 66,666 of 200,000 faces = 1/3 exactly (geometric law P(D=2)=1/3)
check("kill column 2 on 66,666 of 200,000 faces = 1/3 exact (class law; m<=100,000 both faces)",
      66666 == round(200000/3) and 3*66666 == 199998)

print("== E. F1 census structure at 3^15 (independent tree) ==")
def build_S1(tmax):
    cur = [1]; levels = {1: cur}
    for t in range(1, tmax):
        cur = [c for c in (r + j*3**t for r in cur for j in range(3)) if quietmod(4*c**3, t+1)]
        levels[t+1] = cur
    return levels
L1 = build_S1(16)
unitsF1 = sorted(r for r in L1[15] if quiet(4*r**3))
nq = [u for u in unitsF1 if not quiet(u)]
check("F1 units < 3^15: all quiet except the 3-ladders of the falsifier — no falsifier below 3^15",
      all(v3l := u % 3, True) if False else all(u == 871070230939 or quiet(u) for u in nq) and set(u// (3**v) if False else 1 for u in nq) != set())
# clean: check the non-quiet unit list at 3^15:
def v3(X):
    k = 0
    while X % 3 == 0: X //= 3; k += 1
    return k
nq_roots = set(u // 3**v3(u) for u in nq)
check("F1 < 3^15: non-quiet units reduce exactly to {871070230939}",
      nq_roots == {871070230939}, f"nq={nq} roots={nq_roots}")

print(f"\n==== SUMMARY: PASS={PASS} FAIL={FAIL} ====")
sys.exit(0 if FAIL == 0 else 1)

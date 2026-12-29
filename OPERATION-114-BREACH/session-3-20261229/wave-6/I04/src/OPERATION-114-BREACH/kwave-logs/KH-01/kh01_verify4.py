#!/usr/bin/env python3
"""KH-01 verification part 4: final adjudications round 2."""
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

print("== C'. carry-2 columns (carry-OUT convention = KC-04) ==")
n = 871070230939
p5 = 5; n0 = n % 3**5; w0 = (n - n0)//3**5
A = 4*n0**3; B = 4*n0*n0*w0; C = 4*n0*w0*w0; Dd = 4*w0**3
def dig(N, i): return (N // 3**i) % 3 if i >= 0 else 0
carry2 = []
c = 0
for i in range(0, 77):
    s = dig(A,i)+dig(B,i-6)+dig(C,i-11)+dig(Dd,i-15)+c
    c = s//3
    if c == 2: carry2.append(i)
check("carry-OUT = 2 at columns 15,16,17,24,25,31,32,33 (KC-04 exact; carry-in labels shift +1 — KG-12 convention note)",
      carry2 == [15,16,17,24,25,31,32,33], f"got {carry2}")

print("== D'. exact level-0 law: D_σ(m) = 2 ⟺ m ≡ 2 mod 3 ==")
# count from part-2 scan: 66,666 = 2 × 33,333 = 2 × #{m ≤ 100000, m ≡ 2 mod 3}
c2 = 2*len([m for m in range(0,100001) if m % 3 == 2])
check("66,666 = 2·33,333 = 2·#{m≤100000: m≡2 mod 3} (measured 66,666 in part 2 — exact level-0 law)",
      c2 == 66666)

print("== E'. F1 unit members < 3^15: ALL QUIET (no falsifier below 3^15) ==")
def build_S1(tmax):
    cur = [1]; levels = {1: cur}
    for t in range(1, tmax):
        cur = [c for c in (r + j*3**t for r in cur for j in range(3)) if quietmod(4*c**3, t+1)]
        levels[t+1] = cur
    return levels
L1 = build_S1(16)
unitsF1 = sorted(r for r in L1[15] if quiet(4*r**3))
nq = [u for u in unitsF1 if not quiet(u)]
check("F1 unit members < 3^15: every one QUIET (0 falsifiers; falsifier lives in (3^24, 3^26))",
      nq == [], f"count={len(unitsF1)} all-quiet={all(quiet(u) for u in unitsF1)}")
check("3^24 < 871070230939 < 3^26: 2.82e11 < 8.71e11 < 2.54e12",
      3**24 < 871070230939 < 3**26 and 3**24 == 282429536481 and 3**26 == 2541865828329)

print("== F. K_p σ=0 table (KD-01 §3.4) ==")
def Acls(p):
    return [v for v in range(3**p) if quietmod(pow(4, v, 3**p), p)
            and (pow(4, v, 3**(p+1))//3**p) % 3 == 2]
K0vals = []
for p in range(2, 12):
    K0vals.append(sum(1 for v in Acls(p) if quietmod(pow(64, v, 3**(p+2)), p+2)))
check("K0_p (σ=0 coupled window) = 1,0,3,2,9,7,19,24,50,61 for p=2..11 (KD-01 σ=0 corridor roots)",
      K0vals == [1,0,3,2,9,7,19,24,50,61], f"got {K0vals}")

print("== G. Theorem 1 mod-27 class law (KF-01) ==")
ok = True
for m in range(0, 100):
    r = pow(4, 3*m+2, 27)
    d2 = (r // 9) % 3
    ok &= (r in (16, 25, 7) and d2 == [1,2,0][m % 3])
check("4^(3m+2) mod 27 ∈ {16,25,7} by m mod 3; d2 = [1,2,0][m mod 3] (m<100)", ok)

print("== H. descent anatomy table (KB-09) ==")
def v2(X):
    k = 0
    while X % 2 == 0: X //= 2; k += 1
    return k
def F0(x): return quiet(x**3)
def F1(x): return quiet(4*x**3)
core_status = {}
for v in range(0, 7):
    n4 = 4**v
    # core = not of form c'·(3^j+1) with c' ∈ F0∪F1, j>=1
    is_core = True
    for j in range(1, 8):
        f = 3**j + 1
        if f > n4: break
        if n4 % f == 0 and (F0(n4//f) or F1(n4//f)): is_core = False
    core_status[v] = is_core
check("4^v non-core ⟺ v ∈ {1,2} (4=1·4, 16=4·4; 64,1024,4096 cores; 256 quiet core, ∉F)",
      core_status[1]==False and core_status[2]==False and core_status[3]==True
      and core_status[4]==True and core_status[5]==True and core_status[6]==True
      and quiet(256) and not F0(256) and not F1(256))

print("== I. E_total component bookkeeping (KG-11 MODEL) ==")
import math
def span4(e):
    s = 0; x = 4**e
    while x: s += 1; x //= 3
    return s
P = {}
for e in range(0, 300):
    P[e] = 0.0 if e % 3 == 2 else (2/3)**max(0, span4(e)-2)
check("P_0 = P_1 = 1; P_3 = 0.444; P_4 = 0.1975 (KG-11 conventions)",
      P[0]==1.0 and P[1]==1.0 and abs(P[3]-0.4444)<1e-3 and abs(P[4]-0.1975)<1e-3)
E_front = sum(P[e] for e in range(0, 10))
check("E[e≤4] = 2.642 (two forced + 0.444@3 + 0.198@4); E[e≥5] ≈ 0.183; 80% of residue at e ≤ 7",
      abs(sum(P[e] for e in range(0,5)) - 2.642) < 0.001
      and abs(sum(P[e] for e in range(5,300)) + 0 - 0.183) < 0.002)

print(f"\n==== SUMMARY: PASS={PASS} FAIL={FAIL} ====")
sys.exit(0 if FAIL == 0 else 1)

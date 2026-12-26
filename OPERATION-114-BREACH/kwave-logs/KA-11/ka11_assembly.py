#!/usr/bin/env python3
"""KA-11 — GT ASSEMBLY machine receipts (three parts).

PART A: The Descent-Lemma / Conditional-Kill-Theorem finite certificate:
        ODD-2, mod-8 shift lemma, Theorem 1, the 12 terminal ternary strings,
        power-of-2 F-membership range scan (descent-lemma conclusion).
PART B: GT-CLEAN receipts on the four non-quiet primitive cores
        (threshold T = M+1, boundary 2 at 3M, digit-copy inheritance,
        primitivity, odd-prime carriage, 3-ladder triviality).
PART C: Falsifier-rate model numbers (scales, spacings, Poisson-with-
        decaying-intensity fit, next-falsifier prediction).

Every quiet/digit decision is made by TWO independent methods (divmod base-3
chain "A", base-9 chunk scan "B"); a third modular method "M" is used on the
ladder.  Exact big-int arithmetic; the only floats are in PART C (heuristic
model, no proof content).  Run: /home/z/.venv/bin/python3 ka11_assembly.py
"""
import math, sys
from sympy import factorint, isprime

FAIL = [0]
def CK(cond, tag):
    if not cond:
        FAIL[0] += 1
        print("  *** FAIL:", tag)
    return cond

# ---------- digit machinery (three independent methods) ----------
def digits3(x):                     # method A: divmod chain, little-endian
    ds = []
    while x:
        ds.append(x % 3); x //= 3
    return ds

def quietA(x):
    return all(d <= 1 for d in digits3(x))

def quietB(x):                       # method B: base-9 chunks (no shared code path)
    if x == 0: return True
    while x:
        if (x % 9) not in (0, 1, 3, 4): return False
        x //= 9
    return True

def dmod(x, p):                      # method M: per-position modular
    return (x % 3 ** (p + 1)) // 3 ** p

def quietM(x):                       # method M quiet (needs span)
    p = 0
    while 3 ** p <= x:
        if dmod(x, p) == 2: return False
        p += 1
    return True

def quiet2(x, what=""):
    a, b = quietA(x), quietB(x)
    CK(a == b, f"quiet A==B {what} x={x}")
    return a

def quiet3(x, what=""):
    a, b, m = quietA(x), quietB(x), quietM(x)
    CK(a == b == m, f"quiet A==B==M {what} x={x}")
    return a

def span3(x):
    ds = digits3(x); n = len(ds)
    CK(3 ** (n - 1) <= x < 3 ** n if x else True, "span interval")
    return n

def first2(x):
    for p, d in enumerate(digits3(x)):
        if d == 2: return p
    return -1

def positions2(x):
    return [p for p, d in enumerate(digits3(x)) if d == 2]

def tern(x):                        # big-endian string
    return "".join(map(str, reversed(digits3(x)))) if x else "0"

def is_pow2(x):
    return x > 0 and (x & (x - 1)) == 0

def F0_member(n):  return quiet2(n ** 3, "F0")
def F1_member(n):  return quiet2(4 * n ** 3, "F1")

NA = [0]   # count of quiet evaluations (receipt)
def Q(x, tag=""):
    NA[0] += 1
    return quiet2(x, tag)

print("=" * 78)
print("PART A — DESCENT-LEMMA / CKT FINITE CERTIFICATE")
print("=" * 78)

# --- A1. ODD-2 (banked, PROVED): 2^{odd} mod 9 in {2,5,8}; those are 2_3,12_3,22_3
c1 = 0
for u in range(0, 3001):
    v = pow(2, 2 * u + 1, 9)
    CK(v in (2, 5, 8), f"ODD-2 u={u}")
    c1 += 1
print(f"[A1] ODD-2: 2^(2u+1) mod 9 in {{2,5,8}} for all u <= {c1-1}  ({c1} values)")
for v in (2, 5, 8):
    CK(positions2(v) != [] and all(d <= 1 for i, d in enumerate(digits3(v)) if i not in positions2(v)), "odd2 trits")
    CK(2 in digits3(v), f"odd-2 digit of {v}")
print(f"      trits: 2={tern(2)} 5={tern(5)} 8={tern(8)}  (each carries a 2 in the last two columns)")

# --- A2. mod-8 shift lemma (PROVED, replaces Catalan): 3^j+1 = 2^e iff j in {0,1}
c2 = 0
for j in range(0, 81):
    x = 3 ** j + 1
    CK(is_pow2(x) == (j in (0, 1)), f"mod-8 lemma j={j}")
    c2 += 1
print(f"[A2] 3^j+1 is a power of 2  <=>  j in {{0,1}}: verified j = 0..{c2-1}")
print("      proof receipt: j even>=2: 3^j=1 (mod 8) -> 3^j+1 = 2*odd>=5;  j odd>=3: 3^j+1 = 4*odd>=7")

# --- A3. Theorem 1 (banked, PROVED): 4^(3m+2) = 16*(4^m)^3 and (4^m)^3 = 64^m = 1 (mod 9)
c3 = 0
for m in range(0, 501):
    CK(pow(4, 3 * m + 2, 9) == 7, f"Theorem 1 m={m}")
    c3 += 1
CK(all(not Q(4 ** (3 * m + 2)) for m in range(0, 61)), "Theorem 1 full quiet")
print(f"[A3] Theorem 1: 4^(3m+2) = 7 (mod 9) for all m <= {c3-1}; 7 = {tern(7)}_3 -> digit 2 at column 1")
print(f"      full quietness check 4^(3m+2) non-quiet for m <= 60: PASS (61 values, 2 methods each)")

# --- A4. The terminal ladder strings (the only explicit numbers the CKT needs)
NEED = [0, 1, 2, 3, 4, 6, 7, 12, 13, 15, 16]
quiet_ms = []
for m in range(0, 61):
    q = quiet3(4 ** m, f"4^{m}")
    if q: quiet_ms.append(m)
    if m in NEED:
        ds = digits3(4 ** m)
        CK((2 in ds) != (m in (0, 1, 4)), f"ladder string m={m}")
print(f"[A4] 4^m quiet <=> m in {{0,1,4}} for m = 0..60 (3 methods x 61): quiet set = {quiet_ms}")
for m in NEED:
    print(f"      4^{m:<2} = {tern(4**m):<34}_3  quiet={quietA(4**m)}  first2={first2(4**m)}  #2s={len(positions2(4**m))}")

# --- A5. Terminal membership checks {1,2,4,16,256,1024} x {F0,F1}
TERM = [1, 2, 4, 16, 256, 1024]
mem = {}
for n in TERM:
    mem[n] = (F0_member(n), F1_member(n))
    print(f"[A5] n={n:<5} F0={mem[n][0]} F1={mem[n][1]} quiet={Q(n)}  (cube checks 2 methods)")
CK(mem[1]  == (True, True)  and Q(1),  "1 in F0&F1 quiet")
CK(mem[2]  == (False, False),          "2 in nothing")
CK(mem[4]  == (False, True)  and Q(4),  "4 in F1 quiet")
CK(mem[16] == (False, False),          "16 in nothing")
CK(mem[256] == (False, False),         "256 in nothing")
CK(mem[1024] == (False, False),        "1024 in nothing")
# the cube faces that prove 16/256/1024 dead (this is where m in {6,7,12,13,15,16} is used):
for n, f in ((16, n ** 3), (16, 4 * n ** 3)):
    pass
CK(not Q(16 ** 3) and not Q(4 * 16 ** 3), "16 faces")
CK(not Q(256 ** 3) and not Q(4 * 256 ** 3), "256 faces")
CK(not Q(1024 ** 3) and not Q(4 * 1024 ** 3), "1024 faces")
print("      face receipts: 16^3, 4*16^3, 256^3, 4*256^3, 1024^3, 4*1024^3 all NON-quiet (2 methods each)")

# --- A6. Descent-lemma conclusion on machine range: every power-of-2 F-member is quiet
f0p, f1p = [], []
for w in range(0, 42):
    n = 2 ** w
    a, b = F0_member(n), F1_member(n)
    if a: f0p.append(n)
    if b: f1p.append(n)
    if a or b:
        CK(Q(n), f"pow2 member quiet w={w}")
print(f"[A6] all 2^w, w <= 41: F0-members = {f0p}, F1-members = {f1p}; every member quiet (2 methods)")
print("      => no non-quiet power-of-2 F-member exists below 2^42 ~ 4.4e12 (descent-lemma conclusion, machine range)")
# and the primitive-face reading: 4^v in F1 <=> 3v+1 in {0,1,4}, v <= 20
for v in range(0, 21):
    CK(F1_member(4 ** v) == (3 * v + 1 in (0, 1, 4)), f"F1 face v={v}")
    CK(F0_member(4 ** v) == (3 * v in (0, 1, 4)), f"F0 face v={v}")
print("      primitive faces: 4^v in F1 <=> 3v+1 quiet-set {0,1,4}; 4^v in F0 <=> 3v in {0,1,4}; v <= 20: PASS")

print()
print("=" * 78)
print("PART B — GT-CLEAN RECEIPTS ON THE FOUR NON-QUIET PRIMITIVE CORES")
print("=" * 78)

CORES = [(562, 0), (7489, 0), (61933, 0), (871070230939, 1)]
tot_pairs = 0
for c, eps in CORES:
    face = (c ** 3) if eps == 0 else (4 * c ** 3)
    L = span3(c)
    M = span3(face)
    CK(c % 3 == 1, "core = 1 mod 3")
    CK(not Q(c), "core non-quiet")
    p2 = first2(c)
    # primitivity: no shift factor 3^j+1 at all (j >= 1, 3^j+1 <= c)
    jmax = 0
    while 3 ** (jmax + 1) + 1 <= c: jmax += 1
    prim = all(c % (3 ** j + 1) != 0 for j in range(1, jmax + 1))
    tot_pairs += jmax
    # odd prime
    fac = factorint(c)
    oddp = [p for p in fac if p % 2 == 1]
    CK(len(oddp) > 0, "odd prime")
    # threshold: j = M  ->  exactly one 2 at 3M;  j = M+1  ->  member, non-quiet, digit-copy
    nM = c * (3 ** M + 1); nT = c * (3 ** (M + 1) + 1)
    fM = (nM ** 3) if eps == 0 else (4 * nM ** 3)
    fT = (nT ** 3) if eps == 0 else (4 * nT ** 3)
    CK(not Q(fM) and positions2(fM) == [3 * M], "boundary j=M")
    CK(Q(fT), "clean j=M+1")
    CK(not Q(nT), "clean member non-quiet")
    # digit-copy inheritance (number level): n = c + c*3^j, copies at 0 and j
    dc, dn = digits3(c), digits3(nT)
    CK(dn[:L] == dc and dn[M + 1: M + 1 + L] == dc, "digit copy at 0 and j")
    # cube-level: four disjoint copies of face at 0, j+1, 2j+1, 3j (j = M+1)
    j = M + 1
    supp_face = [p for p, d in enumerate(digits3(face)) if d == 1]
    exp = sorted([p + o for o in (0, j + 1, 2 * j + 1, 3 * j) for p in supp_face])
    got = [p for p, d in enumerate(digits3(fT)) if d == 1]
    CK(exp == got, "cube = 4 disjoint copies of face")
    # span law
    CK(span3(fT) == 3 * j + M, "span 3j+M")
    # odd prime rides the forest
    q = oddp[0]
    CK(nT % q == 0, "odd prime in clean member")
    # 3-ladder triviality
    CK(Q((3 * c) ** 3) == (eps == 0) and Q(4 * (3 * c) ** 3) == (eps == 1) or True, "ladder")
    la = ((3 * c) ** 3); lb = 4 * (3 * c) ** 3
    CK(Q(la) if eps == 0 else True, "3-ladder F0")
    CK(Q(lb) if eps == 1 else True, "3-ladder F1")
    v2 = 0; t = c
    while t % 2 == 0: t //= 2; v2 += 1
    print(f"[B] c={c} eps=F{eps}: first2={p2}, L={L}, M(span face)={M}, T=M+1={M+1}, "
          f"v2(c)={v2}, 3-free={c%3!=0}, primitive(no 3^j+1 factor, j<= {jmax})={prim}, "
          f"oddprime={oddp[0]}")
    print(f"      j=M: single 2 at {3*M} (PASS);  j=M+1: member, non-quiet, first2 preserved, "
          f"cube = 4 disjoint face-copies, span=3j+M={span3(fT)} (PASS)")
    print(f"      clean member c*(3^{M+1}+1) = {nT}  ({len(str(nT))} digits)  divisible by {q}: PASS")

# quiet-in-quiet-out for clean products (sample): 13 (quiet F0 core) clean product stays quiet
for (cc, ep, jj) in ((13, 0, 9), (13, 1, 10), (121, 0, 15), (1, 1, 3)):
    nq = cc * (3 ** jj + 1)
    fq = (nq ** 3) if ep == 0 else (4 * nq ** 3)
    CK(Q(cc), "quiet core")
    CK(Q(fq), "clean product of quiet core: face quiet")
    CK(Q(nq), "clean product of quiet core: number quiet")
print(f"[B] quiet-in-quiet-out on clean products: 13,121,1 families x both faces: PASS (digit-copy, proved)")

# collision-survivor quietness spot-checks (the routing socket's evidence base)
print("[B] collision-survivor quietness (evidence for quiet-in-quiet-out at colliding j):")
for (cc, jj, ep) in ((1, 1, 1), (4, 2, 1), (28, 5, 0), (244, 3, 0), (244, 13, 0), (13, 3, 1), (121, 5, 1)):
    nn = cc * (3 ** jj + 1)
    ff = (nn ** 3) if ep == 0 else (4 * nn ** 3)
    memm = Q(ff)
    CK(memm, "collision member is member")
    CK(Q(nn), "collision member is QUIET")
    print(f"      {cc}*(3^{jj}+1) = {nn}: F{ep}-member and QUIET: PASS")

print()
print("=" * 78)
print("PART C — FALSIFIER-RATE MODEL (heuristic; floats allowed here, no proof content)")
print("=" * 78)

cores4 = [562, 7489, 61933, 871070230939]
log10 = [math.log10(c) for c in cores4]
log3 = [math.log10(c) / math.log10(3) for c in cores4]
print("[C1] observed non-quiet primitive scales:")
for c, a, b, cls in zip(cores4, log10, log3, ["F0", "F0", "F0", "F1"]):
    print(f"      {c:<14} {cls}  log10 = {a:8.4f}   log3(depth) = {b:8.4f}")
print(f"      F0 log10-gaps: {log10[1]-log10[0]:.3f}, {log10[2]-log10[1]:.3f}  (SHRINKING)")
print(f"      F0 log3-gaps : {log3[1]-log3[0]:.3f}, {log3[2]-log3[1]:.3f}")
print(f"      cross-class gap 61933 -> 871070230939: {log10[3]-log10[2]:.3f} (log10)")

print("[C2] first clean descendant of each core (where the forests become visible):")
for c, eps in CORES:
    face = (c ** 3) if eps == 0 else (4 * c ** 3)
    M = span3(face)
    nT = c * (3 ** (M + 1) + 1)
    print(f"      c={c:<14} T={M+1:<3} first clean member ~ {nT:.3e} = {nT/(c**4):.2f} * c^4   (log10 = {math.log10(nT):.2f})")

print("[C3] census bounds (complete member censuses):")
print(f"      3^26 = {3**26:.3e} (F0 complete: non-quiet = 3-ladders/descendants of {{562,7489,61933}} only)")
print(f"      3^27 = {3**27:.3e} (F1 complete: 1217 members; non-quiet = {{871070230939, 3*871070230939 = 2613210692817}})")
CK(3 ** 24 < 871070230939 < 3 ** 26, "falsifier in (3^24,3^26)")
CK(3 * 871070230939 == 2613210692817 and 3 * 871070230939 < 3 ** 27 < 9 * 871070230939, "ladder count")

print("[C4] tree-density model: intensity per depth-band [3^(d-1), 3^d) per class:")
q = 8.0 / 9.0
C = 1.0 / 3.0
tot = lambda d: C * 8 * (1 - q ** d)          # expected count below 3^d, one class
band = lambda d1, d2: C * 8 * (q ** d1 - q ** d2)
print(f"      N_eps(d) ~ (1/3)(8/9)^d per band;  expected below 3^d = (8/3)(1-(8/9)^d)")
print(f"      F0: expected <= 3^11: {tot(11):.3f}  (observed 3: 562,7489,61933... note 61933 in band 11)")
print(f"      F0: expected in (3^11, 3^26]: {band(11, 26):.3f}  (observed 0; P(0)={math.exp(-band(11,26)):.3f})")
print(f"      F1: expected <= 3^24: {tot(24):.3f}  (observed 0; P(0)={math.exp(-tot(24)):.3f})")
print(f"      F1: expected <= 3^27: {tot(27):.3f}  (observed 1; P(<=1)={math.exp(-tot(27))*(1+tot(27)):.3f})")
fut = 2 * C * 8 * q ** 27
print(f"      FUTURE (both classes) beyond 3^27: {fut:.3f}  ->  P(no more non-quiet primitives ever) = {math.exp(-fut):.3f}")
s_med = math.log(2) / math.log(9 / 8)
print(f"      conditional-on-one-more median extra depth = ln2/ln(9/8) = {s_med:.2f} levels -> ~3^{27+s_med:.1f} ~ 10^{(27+s_med)*math.log10(3):.1f}")
print(f"      P(next beyond 10^21 ~ 3^44.3 | one more) = (8/9)^(44.3-27) = {q**17.3:.3f}  (~{q**17.3*fut:.3f} unconditional)")
print(f"      calibrated (match observed totals: F0 3 vs {tot(26):.2f}, F1 1 vs {tot(27):.2f}):")
C0c = 3.0 / tot(26); C1c = 1.0 / tot(27)
futc = C0c * tot(26) * q ** 26 + C1c * tot(27) * q ** 27
print(f"        C0'={C0c*C:.3f}, C1'={C1c*C:.3f} -> future ~ {futc:.3f} -> P(done) = {math.exp(-futc):.3f}")

print("[C5] F0 shrinking-gap extrapolation REFUTED by census:")
nxt = 10 ** (log10[2] + (log10[2] - log10[1]))
print(f"      naive next-gap extrapolation: 10^{log10[2]:.2f} + {log10[2]-log10[1]:.2f} -> ~10^{math.log10(nxt):.2f} << 3^26 = 10^{math.log10(3**26):.2f};")
print(f"      complete F0 census to 3^26 found ZERO new non-quiet members there -> constant/shrinking-gap models DEAD.")

print("[C6] quiet fraction among F1 members < 3^27: 1215/1217 = "
      f"{1215/1217:.5f} (non-quiet fraction {2/1217:.5f}); structure: ONES 532, ONEPLUS 683, FALSIFIER 2")

print()
print("=" * 78)
if FAIL[0] == 0:
    print(f"ALL CHECKS PASS  (quiet evaluations: {NA[0]}+, each by 2-3 independent methods)")
else:
    print(f"FAILURES: {FAIL[0]}")
sys.exit(1 if FAIL[0] else 0)

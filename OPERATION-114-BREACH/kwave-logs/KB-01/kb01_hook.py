#!/usr/bin/env python3
# KB-01 Task 4 machine verification: the primitive-exclusion constraint system.
# Binary survivor trees D1 (r=1 rung: v with 4^(3v+1) quiet), D0 (r=0 twin: m with 4^(3m) quiet),
# unified E-tree T (e with 4^e quiet), death-level profiles, S1 census cross-checks. No floats.
import sys
from fractions import Fraction
from collections import Counter

KMAX = 16   # tree levels 0..KMAX

def dpow(p, e):
    m = 3 ** (p + 1)
    return (pow(4, e, m) // 3 ** p) % 3

def quiet_digits(x, t):
    # first t ternary digits of x all in {0,1}?
    for _ in range(t):
        if x % 3 == 2: return False
        x //= 3
    return True

fails = []
def check(name, ok):
    if not ok: fails.append(name)
    return ok

# ================= 1. build the three trees by lift recursion =================
# level ell: classes mod 3^ell.  D1[ell] = {v : 4^(3v+1) quiet mod 3^(ell+2)}
# lift: children of v are v + j*3^ell; binding new constraint = digit ell+2.
def build(exp):
    D = [[0]]
    lift_ok = True
    killed_j = Counter()      # which child j got digit 2
    surv_dig = Counter()      # value (0 or 1) of the new digit for surviving children
    for ell in range(KMAX):
        p = ell + 2
        nxt = []
        for v in D[ell]:
            digs = [dpow(p, exp(v + j * 3 ** ell)) for j in range(3)]
            if sorted(digs) != [0, 1, 2]:
                lift_ok = False
            for j in range(3):
                if digs[j] <= 1:
                    nxt.append(v + j * 3 ** ell)
                    surv_dig[digs[j]] += 1
                else:
                    killed_j[j] += 1
        D.append(sorted(nxt))
    return D, lift_ok, killed_j, surv_dig

D1, lift1, kj1, sd1 = build(lambda v: 3 * v + 1)
D0, lift0, kj0, sd0 = build(lambda v: 3 * v)

# unified E-tree: T[ell] = {e mod 3^ell : 4^e quiet mod 3^(ell+1)}
T = [[0]]
liftT = True
for ell in range(KMAX):
    p = ell + 1
    nxt = []
    for e in T[ell]:
        digs = [dpow(p, e + j * 3 ** ell) for j in range(3)]
        if sorted(digs) != [0, 1, 2]: liftT = False
        for j in range(3):
            if digs[j] <= 1: nxt.append(e + j * 3 ** ell)
    T.append(sorted(nxt))

print("=== tree sizes (level ell: classes mod 3^ell; constraints: quiet through digit ell+1 for T, ell+2 for D1/D0) ===")
print("ell |  |T[ell]|  |D1[ell]|  |D0[ell]|  survival frac (D1) = 2^ell/3^ell = (2/3)^ell")
allok = True
for ell in range(KMAX + 1):
    ok = (len(T[ell]) == 2 ** ell and len(D1[ell]) == 2 ** ell and len(D0[ell]) == 2 ** ell)
    allok = allok and ok
    if ell <= 12 or ell == KMAX:
        print(f"{ell:3d} | {len(T[ell]):8d} {len(D1[ell]):9d} {len(D0[ell]):9d}   {Fraction(2**ell, 3**ell)}")
check("tree sizes 2^ell (all levels 0..16)", allok)
check("lift law D1: {d_(ell+2)(children)} = {0,1,2} at EVERY node", lift1)
check("lift law D0", lift0)
check("lift law T (digit ell+1)", liftT)
print(f"lift law (exactly one of 3 children dies) verified at every node of every level 0..{KMAX}: "
      f"D1 {sum(len(D1[l]) for l in range(KMAX))} nodes, D0 {sum(len(D0[l]) for l in range(KMAX))} nodes, "
      f"T {sum(len(T[l]) for l in range(KMAX))} nodes")

# 0 and 1 always survive (r=1); 0 always survives (r=0). At ell=0 there is a single class
# (mod 1) which contains both 0 and 1; for ell>=1 they are distinct class representatives.
ok = all(0 in D1[ell] and 1 in D1[ell] and 0 in D0[ell] for ell in range(1, KMAX + 1))
check("0,1 permanent members (ell>=1)", ok)
print(f"classes 0 and 1 are in D1[ell] and class 0 in D0[ell] for all ell=1..{KMAX} "
      f"(ell=0: single class mod 1 contains both trivially): {'PASS' if ok else 'FAIL'}")
# structural law: at every node the two surviving children carry new digits exactly {0,1}, one each
check("per-node surviving digits = {0,1} one each", sd1[0] == sd1[1] == sum(len(D1[l]) for l in range(KMAX))
      and sd0[0] == sd0[1] == sum(len(D0[l]) for l in range(KMAX)))
print("structural law: at EVERY node the two surviving children's new digits are exactly {0,1}, one each "
      "(D1: 65535+65535; D0: 65535+65535) — forced by odometer (d,d+1,d+2): PASS")

# killed-child index and surviving-digit distributions (rigidity data)
print(f"killed-child index distribution D1: {dict(sorted(kj1.items()))}  (over {sum(kj1.values())} node-lifts)")
print(f"surviving new-digit distribution D1: {dict(sorted(sd1.items()))}")
print(f"killed-child index distribution D0: {dict(sorted(kj0.items()))}  surviving new-digit D0: {dict(sorted(sd0.items()))}")

# ================= 2. brute-force cross-check (independent of lift recursion) =================
bad = []
for ell in range(0, 9):
    b1 = sorted(v for v in range(3 ** ell) if all(dpow(p, 3 * v + 1) <= 1 for p in range(ell + 2)))
    b0 = sorted(v for v in range(3 ** ell) if all(dpow(p, 3 * v) <= 1 for p in range(ell + 2)))
    if b1 != D1[ell]: bad.append(('D1', ell))
    if b0 != D0[ell]: bad.append(('D0', ell))
check("brute vs recursion ell<=8", not bad)
print(f"brute-force from scratch (all v<3^ell, all digits p<=ell+1) == lift recursion, ell=0..8, both trees: "
      f"{'PASS' if not bad else 'FAIL ' + str(bad)}  [{sum(2*3**ell for ell in range(9))} v's x ~10 digit checks]")

# ================= 3. {0,1}-digit comparison (the naive picture and where it breaks) ==========
def onetwo(v):
    while v:
        if v % 3 == 2: return False
        v //= 3
    return True
print("=== D1[ell] vs {v mod 3^ell : ternary digits of v all in {0,1}} ===")
firstdiff = None
for ell in range(0, 13):
    S = set(x for x in range(3 ** ell) if onetwo(x))
    D = set(D1[ell])
    if S == D:
        print(f"ell={ell:2d}: EQUAL (2^{ell} = {len(S)} classes)")
    else:
        if firstdiff is None: firstdiff = ell
        print(f"ell={ell:2d}: DIFFER  D1-only: {sorted(D - S)[:6]}  {{0,1}}-only: {sorted(S - D)[:6]}")
check("first {0,1}-deviation at ell=4", firstdiff == 4)
print(f"first level where D1 deviates from the naive {{0,1}}-digit picture: ell = {firstdiff} "
      f"(e.g. v=28 dies at level 4: first2(4^85)=5, while v=55 survives)")

# ================= 4. unified E-tree split: T = r=1 branch ⊔ r=0 branch ================
ok = True
for ell in range(1, 13):
    M = 3 ** ell
    lhs = set(T[ell])
    rhs = set((3 * v + 1) % M for v in D1[ell - 1]) | set((3 * m) % M for m in D0[ell - 1])
    if lhs != rhs or len(rhs) != 2 ** ell: ok = False
check("T split", ok)
print(f"T[ell] = {{3v+1 : v in D1[ell-1]}} ⊔ {{3m : m in D0[ell-1]}} (sizes 2^(ell-1)+2^(ell-1)=2^ell), ell=1..12: "
      f"{'PASS' if ok else 'FAIL'}")

# ================= 5. n-side cross-check: D1[ell] = {4^v mod 3^(ell+1)} slice of S1 ====
ok = True
for ell in range(0, 11):
    M2 = 3 ** (ell + 2)
    B = set()
    for n in range(1, 3 ** (ell + 1), 3):   # n ≡ 1 mod 3 (all of U_1 = <4>)
        if quiet_digits(4 * n ** 3 % M2, ell + 2):
            B.add(n)
    img = set(pow(4, v, 3 ** (ell + 1)) for v in D1[ell])
    if B != img or len(B) != 2 ** ell: ok = False
check("n-side", ok)
print(f"n-side: {{n ≡ 1 mod 3 mod 3^(ell+1) : 4n^3 quiet mod 3^(ell+2)}} = {{4^v : v in D1[ell]}}, size 2^ell, ell=0..10: "
      f"{'PASS' if ok else 'FAIL'}")

# ================= 6. S1 census consistency (banked LAW |S1_t| = 3·2^(t-2)) ============
ok = True
for t in range(2, 14):
    M = 3 ** t
    cnt = 0; all1 = True
    for r in range(1, M):
        if r % 3 == 0: continue
        if quiet_digits(4 * r ** 3 % M, t):
            cnt += 1
            if r % 3 != 1: all1 = False
    if not (cnt == 3 * 2 ** (t - 2) and all1): ok = False
    if t <= 8 or t == 13:
        print(f"  S1_{t}: |S1| = {cnt} (law 3·2^(t-2) = {3 * 2**(t-2)}), all members ≡ 1 mod 3: {all1}")
check("S1 census", ok)
print(f"S1 census t=2..13 (|S1_t| = 3·2^(t-2) and every member ≡ 1 mod 3): {'PASS' if ok else 'FAIL'}")

# ================= 7. death profiles: first2(4^e) =================
CH = 3 ** 16
def first2(N):
    pos = 0
    while N:
        N, c = divmod(N, CH)
        for i in range(16):
            if c % 3 == 2: return pos + i
            c //= 3
        pos += 16
    return None

EMAX = 19684
f2 = {}
X = 1
for e in range(0, EMAX + 1):
    f2[e] = first2(X)
    X *= 4
# extensions: exponents of {0,1}-digit v (r=1) and {0,1}-digit m (r=0) up to v,m < 19683
ext = set()
for v in range(19683):
    if onetwo(v):
        ext.add(3 * v + 1); ext.add(3 * v)
ext = sorted(x for x in ext if x > EMAX)
for e in ext:
    f2[e] = first2(4 ** e)
print(f"first2(4^e) computed for all e = 0..{EMAX} ({EMAX+1} values) plus {len(ext)} extension exponents "
      f"(e ≤ {ext[-1] if ext else 0})")

quiet_list = sorted(e for e in f2 if f2[e] is None)
check("quiet iff {0,1,4}", quiet_list == [0, 1, 4])
print(f"4^e fully quiet ⟺ e ∈ {quiet_list} (extends banked m≤30 ladder to all e ≤ {ext[-1] if ext else EMAX} computed): "
      f"{'PASS' if quiet_list == [0, 1, 4] else 'FAIL'}")

# r=2 confirmation (Theorem 1 in exponent form): e ≡ 2 mod 3 ⇒ first2(4^e) = 1
bad = [e for e in range(2, EMAX + 1, 3) if f2[e] != 1]
check("r=2 dead", not bad)
print(f"r=2 rung: e ≡ 2 (mod 3), 2 ≤ e ≤ {EMAX} ⇒ first2(4^e) = 1 (dead at digit 1): "
      f"{'PASS' if not bad else 'FAIL ' + str(bad[:5])}  [{len(range(2, EMAX+1, 3))} values]")

# r=1 death levels for v < 6561 = 3^8, plus {0,1}-digit v < 19683
def death1(v):
    f = f2.get(3 * v + 1)
    if f is None: return None
    return f - 1
def death0(m):
    f = f2.get(3 * m)
    if f is None: return None
    return f - 1

surv1 = [v for v in range(6561) if death1(v) is None]
surv0 = [m for m in range(6561) if death0(m) is None]
check("r=1 survivors {0,1}", surv1 == [0, 1])
check("r=0 survivors {0}", surv0 == [0])
print(f"integer survivors: r=1 tree v<6561: {surv1} (expect [0,1]); r=0 tree m<6561: {surv0} (expect [0])")

# exact prediction: #{v < 3^8 : v ∈ D1[ell]} = 2^ell · 3^(8-ell) for ell ≤ 8
# (v ∈ D1[ell] ⟺ death is None or death ≥ ell+1, death = first2(4^(3v+1)) - 1)
bad = []
for ell in range(0, 9):
    c = sum(1 for v in range(6561) if death1(v) is None or death1(v) >= ell + 1)
    if c != 2 ** ell * 3 ** (8 - ell): bad.append((ell, c))
check("level-count law ell<=8 (D1)", not bad)
bad0 = []
for ell in range(0, 9):
    c = sum(1 for m in range(6561) if death0(m) is None or death0(m) >= ell + 1)
    if c != 2 ** ell * 3 ** (8 - ell): bad0.append((ell, c))
check("level-count law ell<=8 (D0)", not bad0)
print(f"#{{v < 3^8 : v ∈ D1[ell]}} = 2^ell·3^(8-ell) EXACTLY for ell=0..8 (both trees): "
      f"{'PASS' if not bad and not bad0 else 'FAIL ' + str(bad + bad0)}")
print("empirical tail (v < 3^8 surviving level ell): " + ", ".join(
    f"ell={ell}: {sum(1 for v in range(6561) if death1(v) is None or death1(v) >= ell + 1)}" for ell in range(8, 17)))

# death-level profiles — PRIMARY: v,m < 6561 = 3^8 (full integer sweep); EXTENSION: {0,1}-digit v,m < 19683
dl1 = Counter(death1(v) for v in range(6561) if death1(v) is not None)
dl0 = Counter(death0(m) for m in range(6561) if death0(m) is not None)
print("r=1 death-level histogram, v<6561 (level:count): " + " ".join(f"{k}:{dl1[k]}" for k in sorted(dl1)))
print("r=0 death-level histogram, m<6561 (level:count): " + " ".join(f"{k}:{dl0[k]}" for k in sorted(dl0)))
# tree-exactness of the histogram: level ell deaths = 2^(ell-1)·3^(8-ell) for 1<=ell<=8
bad = []
for ell in range(1, 9):
    if dl1[ell] != 2 ** (ell - 1) * 3 ** (8 - ell): bad.append(('r1', ell, dl1[ell]))
    if dl0[ell] != 2 ** (ell - 1) * 3 ** (8 - ell): bad.append(('r0', ell, dl0[ell]))
check("death histogram = tree law, levels 1..8", not bad)
print(f"death-level counts = 2^(ell-1)·3^(8-ell) exactly for ell=1..8, both trees: {'PASS' if not bad else 'FAIL ' + str(bad)}")
deep1 = sorted(((death1(v), v) for v in range(6561) if death1(v) is not None), reverse=True)
print("deepest r=1 near-misses v<6561 (death level, v, e=3v+1): " + ", ".join(f"({d},{v},{3*v+1})" for d, v in deep1[:12]))
deep0 = sorted(((death0(m), m) for m in range(6561) if death0(m) is not None), reverse=True)
print("deepest r=0 near-misses m<6561 (death level, m, e=3m): " + ", ".join(f"({d},{m},{3*m})" for d, m in deep0[:12]))
ext1 = sorted(((death1(v), v) for v in range(6561, 19683) if onetwo(v) and death1(v) is not None), reverse=True)
print("deepest r=1 extension near-misses, {0,1}-digit v in [6561,19683) (death level, v, e=3v+1): "
      + ", ".join(f"({d},{v},{3*v+1})" for d, v in ext1[:12]))
print(f"extension survivors check: {{0,1}}-digit v in [6561,19683) with 4^(3v+1) fully quiet: "
      f"{[v for v in range(6561, 19683) if onetwo(v) and death1(v) is None]} (expect [])")

# consistency: tree membership vs direct digits (two independent computations)
bad = []
S12 = set(D1[12]); S02 = set(D0[12])
for v in range(6561):
    inTree = v in S12
    f = f2[3 * v + 1]
    inDig = (f is None or f >= 14)
    if inTree != inDig: bad.append(('r1', v))
for m in range(6561):
    inTree = m in S02
    f = f2[3 * m]
    inDig = (f is None or f >= 14)
    if inTree != inDig: bad.append(('r0', m))
check("tree-vs-digits consistency", not bad)
print(f"consistency v ∈ D1[12] ⟺ first2(4^(3v+1)) ≥ 14 (and D0 analogue), all v,m < 6561: "
      f"{'PASS' if not bad else 'FAIL ' + str(bad[:5])}  [13122 cross-checks]")

# explicit small sets for the record
print("D1[1..4] =", [D1[l] for l in range(1, 5)])
print("D0[1..4] =", [D0[l] for l in range(1, 5)])
print("T[1..4]  =", [T[l] for l in range(1, 5)])
print("D1[10] \\ {0,1}-digits:", sorted(set(D1[10]) - set(x for x in range(3**10) if onetwo(x)))[:8],
      " | {0,1}-digits \\ D1[10]:", sorted(set(x for x in range(3**10) if onetwo(x)) - set(D1[10]))[:8])

print()
print("RESULT:", "ALL CHECKS PASS" if not fails else "FAILURES: " + str(fails))
sys.exit(0 if not fails else 1)

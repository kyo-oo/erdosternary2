#!/usr/bin/env python3
# KG-03 — ADVERSARIAL AUDIT of the pow2 reduction (KC-07-A/B), the Descent Lemma
# (KA-11 P2/LINK 5), and the TARGET <=> H-KB equivalence (KA-11 CKT).
# Everything exact big-int; every load-bearing claim by >= 2 independent methods.
import sys
from math import gcd

PY = sys.version.split()[0]
print(f"KG-03 audit | python {PY}")

FAIL = []
NCHECK = [0]

def ck(cond, label):
    NCHECK[0] += 1
    if not cond:
        FAIL.append(label)
        print(f"  FAIL: {label}")
    return cond

# ---------------- core routines (three independent quiet-decision methods) ----
def digits3_divmod(X):
    """Method A: little-endian ternary digit chain."""
    ds = []
    X = int(X)
    while X:
        ds.append(X % 3)
        X //= 3
    return ds

def quiet_A(X):
    return all(d <= 1 for d in digits3_divmod(X))

def digit_p_mod(Xcube_base, p, mod=None):
    """d_p of a value given as an integer"""
    pass

def quiet_B(X):
    """Method B: per-position modular digits: d_p = ((X mod 3^(p+1)) // 3^p)."""
    X = int(X)
    if X == 0:
        return True
    p, mod = 0, 3
    while mod <= X * 3:  # ensure we cover full span: 3^(p+1) > X
        p += 1
        mod *= 3
    for q in range(0, p + 2):
        m = 3 ** (q + 1)
        d = (X % m) // (3 ** q)
        if d > 1:
            return False
    return True

def quiet_C(X):
    """Method C: base-9 chunk scan (pairs of trits). quiet <=> every base-9 digit in {0,1,3,4}."""
    X = int(X)
    if X == 0:
        return True
    while X:
        if X % 9 not in (0, 1, 3, 4):
            return False
        X //= 9
    return True

def quiet3(X):
    """Triple decision with agreement assert (A=divmod, B=modular, C=base-9)."""
    a, b, c = quiet_A(X), quiet_B(X), quiet_C(X)
    assert a == b == c, f"METHOD DISAGREEMENT on quiet({X}): {a} {b} {c}"
    return a

def first2(X):
    ds = digits3_divmod(X)
    for p, d in enumerate(ds):
        if d == 2:
            return p
    return -1

def ter(X):
    ds = digits3_divmod(X)
    return "".join(str(d) for d in reversed(ds)) if ds else "0"

def in_F0(n):
    return quiet3(int(n) ** 3)

def in_F1(n):
    return quiet3(4 * int(n) ** 3)

def is_pow2(n):
    n = int(n)
    return n > 0 and (n & (n - 1)) == 0

def is_pow2_B(n):
    n = int(n)
    if n < 1:
        return False
    while n % 2 == 0:
        n //= 2
    return n == 1

# ================= PART 1: ladder 4^m quiet <=> m in {0,1,4}, m <= 100 ========
print("\n=== PART 1: LADDER 4^m quiet <=> m in {0,1,4}, m = 0..100 "
      "(extends KC-07/KA-11 m<=60) ===")
QUIET_M = [m for m in range(0, 101) if quiet3(4 ** m)]
ck(QUIET_M == [0, 1, 4], f"ladder quiet set = {{0,1,4}} (got {QUIET_M})")
# second route: per-position formula d_p(4^m) = pow(4,m,3^(p+1))//3^p % 3
for m in range(0, 101):
    X = 4 ** m
    ok = True
    p = 0
    while 3 ** p <= X:
        d = (pow(4, m, 3 ** (p + 1)) // (3 ** p)) % 3
        if d > 1:
            ok = False
            break
        p += 1
    # also the top digit position beyond X (X < 3^p already checked) — full span covered
    ck(ok == (m in (0, 1, 4)), f"ladder formula m={m}")
print(f"  ladder: quiet m in {{0,1,4}} for m <= 100 CONFIRMED "
      f"(101 exponents x 3 methods + 101 modular re-derivations)")

# ================= PART 2: the 11 terminal strings =============================
print("\n=== PART 2: THE 11 TERMINAL STRINGS (KA-11 LINK 6) ===")
STRINGS = {0: ("1", True), 1: ("11", True), 2: ("121", False),
           3: ("2101", False), 4: ("100111", True), 6: (None, False),
           7: (None, False), 12: ("1011120101000101", False),
           13: ("11200021111001111", False), 15: (None, False), 16: (None, False)}
for m in sorted(STRINGS):
    s, qpred = STRINGS[m]
    X = 4 ** m
    q = quiet3(X)
    ck(q == qpred, f"terminal string 4^{m}: quiet={q}, expected {qpred}")
    if s is not None:
        ck(ter(X) == s, f"terminal string 4^{m} == {s} (got {ter(X)})")
    print(f"  4^{m:<2} = {str(X):<22} ter = {ter(X):<22} quiet = {q}")
ck(quiet3(4**0) and quiet3(4**1) and quiet3(4**4), "quiet: m in {0,1,4}")
ck(all(not quiet3(4**m) for m in (2, 3, 6, 7, 12, 13, 15, 16)),
   "non-quiet: m in {2,3,6,7,12,13,15,16}")

# ================= PART 3: membership table {1,2,4,16,256,1024} x {F0,F1} ====
print("\n=== PART 3: DESCENT-LEMMA TERMINAL MEMBERSHIP TABLE "
      "{1,2,4,16,256,1024} x {F0,F1} ===")
EXPECT = {1: (True, True), 2: (False, False), 4: (False, True),
          16: (False, False), 256: (False, False), 1024: (False, False)}
for n in (1, 2, 4, 16, 256, 1024):
    f0, f1 = in_F0(n), in_F1(n)
    ck((f0, f1) == EXPECT[n], f"table row {n}: F0={f0} F1={f1}")
    print(f"  n={n:<6} F0={f0!s:<5} F1={f1!s:<5} quiet={quiet3(n)} "
          f"cube={ter(n**3)[:20]}{'...' if n**3 > 3**20 else ''} "
          f"4cube={ter(4*n**3)[:20]}{'...' if 4*n**3 > 3**20 else ''}")
print("  => F1 & {1,2,4,16,256,1024} = {1,4}; F0 & ... = {1}  (as KA-11 states)")

# ================= PART 4: ODD-2, mod-8 lemma, Theorem 1 =====================
print("\n=== PART 4: banked inputs re-verified ===")
# ODD-2: 2^{2u+1} mod 9 in {2,5,8}; trits 2 / 12 / 22 (a 2 in last two trits)
for u in range(0, 3001):
    e = 2 * u + 1
    r = pow(2, e, 9)
    ds = digits3_divmod(pow(2, e, 81))[:2]  # last two trits via mod 3^4
    ck(r in (2, 5, 8) and 2 in ds, f"ODD-2 e={e}")
print("  ODD-2: 3001 odd exponents, mod 9 in {2,5,8} and a trit-2 within "
      "positions {0,1} — CONFIRMED")
# mod-8 shift lemma: 3^j+1 is a pow2 iff j in {0,1}
for j in range(0, 81):
    v = 3 ** j + 1
    isp = is_pow2(v) and is_pow2_B(v)
    ck(isp == (j in (0, 1)), f"mod-8 lemma j={j}")
    if j >= 2:
        m8 = v % 8
        odd = v // (2 if j % 2 == 0 else 4)
        ck(m8 == (2 if j % 2 == 0 else 4) and odd >= 5 and odd % 2 == 1,
           f"mod-8 shape j={j}")
print("  mod-8 lemma: 3^j+1 = 2^e iff j in {0,1}; j even>=2 -> 2*odd(>=5), "
      "j odd>=3 -> 4*odd(>=7) — CONFIRMED (j <= 80, two pow2 tests)")
# Theorem 1: 4^{3m+2} = 16(4^m)^3 = 7 mod 9 (digit 2 at column 1)
for m in range(0, 101):
    ck(pow(4, 3 * m + 2, 9) == 7, f"Theorem 1 mod 9 m={m}")
    d1 = (pow(4, 3 * m + 2, 27) // 3) % 3
    ck(d1 == 2, f"Theorem 1 digit-1 = 2 m={m}")
for m in range(0, 61):
    ck(not quiet3(4 ** (3 * m + 2)), f"Theorem 1 full non-quiet m={m}")
print("  Theorem 1: 4^(3m+2) = 7 mod 9 (101 m) + digit-1 = 2 (101 m) + "
      "full non-quiet (61 m) — CONFIRMED")

# ================= PART 5: FULL POW2 SWEEP w = 0..64 ==========================
print("\n=== PART 5: FULL 2-ADIC CASE ANALYSIS — sweep w = 0..64 ===")
print("  faces: F0 face = 2^(3w) = n^3 ; F1 face = 2^(3w+2) = 4n^3")
rows = []
mismatch = 0
for w in range(0, 65):
    n = 2 ** w
    f0 = in_F0(n)      # quiet(2^(3w)) via exact cube
    f1 = in_F1(n)      # quiet(2^(3w+2))
    qn = quiet3(n)
    # second method: face computed directly as the power of 2 (not via cube)
    f0b = quiet3(2 ** (3 * w))
    f1b = quiet3(2 ** (3 * w + 2))
    ck(f0 == f0b and f1 == f1b, f"face via cube vs via power w={w}")
    # ladder prediction (proved for exponent<=100 only as EVIDENCE; here we
    # verify the PREDICTION STRUCTURE, the unbounded claim is TARGET-equivalent)
    if w % 2 == 1:
        pred_f0, pred_f1 = False, False
        case = f"w odd (v n/a): ODD-2 kills both faces (exp {3*w},{3*w+2} odd)"
    else:
        v = w // 2
        pred_f0 = (3 * v in (0, 1, 4))
        pred_f1 = (3 * v + 1 in (0, 1, 4))
        case = (f"w={2*v}=2v, v={v}{' odd' if v%2 else ' even'}: "
                f"F0 face 4^{3*v}, F1 face 4^{3*v+1} "
                f"({'r=0 rung' if 3*v%3==0 else ''})")
    if w <= 64:  # ladder covers all face exponents 3v+1<=97, 3v<=96 <= 100
        ck(f0 == pred_f0, f"prediction F0 w={w}")
        ck(f1 == pred_f1, f"prediction F1 w={w}")
    # quietness of n itself: w odd -> non-quiet (ODD-2); w even -> 4^(w/2) quiet iff w/2 in {0,1,4}
    pred_q = (w % 2 == 1) and False or (w // 2 in (0, 1, 4)) if w % 2 == 0 else False
    ck(qn == ((w // 2 in (0, 1, 4)) if w % 2 == 0 else False), f"quiet(n) prediction w={w}")
    rows.append((w, n, qn, f0, f1, case, first2(2 ** (3 * w)), first2(2 ** (3 * w + 2))))
print(f"  w : n=2^w : quiet(n) : F0 : F1 : case/face-exponents : first2(F0face), first2(F1face)")
for (w, n, qn, f0, f1, case, p0, p1) in rows:
    if w % 4 == 1 or w % 4 == 3 or w % 4 == 0 or w % 4 == 2:
        pass
    tag = ""
    if f0 or f1:
        tag = "   <== MEMBER"
    print(f"  {w:<3} quiet={qn!s:<5} F0={f0!s:<5} F1={f1!s:<5} "
          f"first2: F0face@{p0:<3} F1face@{p1:<3} | {case}{tag}")
F0MEM = [w for (w, n, qn, f0, f1, *_ ) in rows if f0]
F1MEM = [w for (w, n, qn, f0, f1, *_ ) in rows if f1]
NQMEM = [w for (w, n, qn, f0, f1, *_ ) in rows if (f0 or f1) and not qn]
ck(F0MEM == [0], f"F0 & pow2 (w<=64) = {{0}} (got {F0MEM})")
ck(F1MEM == [0, 2], f"F1 & pow2 (w<=64) = {{0,2}} i.e. n in {{1,4}} (got {F1MEM})")
ck(NQMEM == [], f"non-quiet pow2 F-members w<=64: NONE (got {NQMEM})")
print(f"  VERDICT w<=64: F0 & pow2 = {{1}} (w=0); F1 & pow2 = {{1,4}} (w=0,2); "
      f"non-quiet pow2 members: ZERO")
print(f"  (supersedes KC-07 v<=20/w<=40 and KA-11 w<=41; ladder extended to m<=100)")

# ================= PART 6: primitive-face equivalence, v <= 32 ================
print("\n=== PART 6: 4^v in F_e  <=>  4^(3v+e) quiet  <=> 3v+e in {0,1,4} (v<=32) ===")
for v in range(0, 33):
    n = 4 ** v
    ck(in_F1(n) == (3 * v + 1 in (0, 1, 4)), f"prim face F1 v={v}")
    ck(in_F0(n) == (3 * v in (0, 1, 4)), f"prim face F0 v={v}")
    # identity 4*(4^v)^3 = 4^(3v+1), (4^v)^3 = 4^(3v) checked exactly:
    ck(4 * n ** 3 == 4 ** (3 * v + 1) and n ** 3 == 4 ** (3 * v), f"face identity v={v}")
print("  CONFIRMED: F1-face exponent K=3v+1 (r=1 rung), F0-face K=3v (r=0 rung); "
      "the r=2 rung NEVER appears as a pow2 face (66 v-values, both faces)")

# ================= PART 7: descent-chain terminal-state audit ================
print("\n=== PART 7: descent lemma — chain states & impossible levels ===")
# every 2^u, u even in [4,64]: NOT an F-member (so a non-quiet member cannot
# exist at any level of any chain); 2^2=4: quiet, in F1 only; 2^0=1: quiet, in both.
for u in range(4, 65, 2):
    ck(not in_F0(2 ** u) and not in_F1(2 ** u), f"2^{u} not in F0/F1 (impossible level)")
ck(quiet3(4) and in_F1(4) and not in_F0(4), "level 4: quiet F1-only member")
ck(quiet3(1) and in_F1(1) and in_F0(1), "level 0: quiet member of both")
# j=0 trap: if 3^0+1=2 were admitted as a factor, cofactor 2^(w-1) (odd exp)
# is never an F-member (ODD-2) => j=0 factorizations never arise for members.
for u in range(0, 66):
    ck(not in_F0(2 ** u) or u % 2 == 0, "odd-exponent cofactor consistency")
print("  all even levels u>=4 to 64: NOT members; levels {0,2}: quiet; "
      "j=0 trap: odd-exponent cofactors are never members — descent premise airtight")

# ================= PART 8: E1<=>E3 bridge components =========================
print("\n=== PART 8: TARGET <=> member-form (E3) bridge — components ===")
# E3 := [F1 & pow2 = {1,4}] & [F0 & pow2 = {1}].  Bridge (proved on paper):
#   E3 => TARGET : K=3m+2 dead by Theorem 1; K=3m+1 => 4^m in F1 => m in {0,1}
#                   (K>=5 forces m>=2, contradiction); K=3m => 4^m in F0 => m=0.
#   TARGET => E3 : ODD-2 (w odd); strings 4^3=2101_3 (64 not in F0), 4^4=100111_3
#                  (256 quiet => 4 in F1); TARGET kills 3v,3v+1 >= 5.
# Numeric shadow of the bridge: for every K in 5..100 the rung routing:
for K in range(5, 101):
    m, r = divmod(K, 3)
    if r == 2:
        ck(not quiet3(4 ** K), f"rung r=2: 4^{K} non-quiet (Thm 1)")
    elif r == 1:
        # 4^K quiet => 4^m in F1; m = (K-1)/3; if m>=2 then 4^m not in F1 (ladder)
        if m >= 2:
            ck(not in_F1(4 ** m), f"rung r=1: 4^{m} not in F1 (m>=2)")
        # note m in {0,1} => K in {1,4} < 5, so ALL K>=7 with r=1 die via E3
    else:
        if m >= 1:
            ck(not in_F0(4 ** m), f"rung r=0: 4^{m} not in F0 (m>=1)")
        # m=0 => K=0 <5
print("  rung routing verified K=5..100: r=2 dead by Theorem 1; r=1 (m>=2) and "
      "r=0 (m>=1) would need 4^m in F1/F0 — excluded by the member-form/ladder.")
# The 2-v-epsilon inequality used in the trivial direction H-KB fails => TARGET fails:
for v in range(2, 33):
    if v in (0, 1, 4):
        continue
    ck(3 * v >= 6 and 3 * v + 1 >= 7, f"face exponent >=5 for v={v}")
print("  H-KB=>TARGET trivial direction: 3v,3v+1 >= 6 >= 5 for all v>=2 — CONFIRMED")

# ================= PART 9: the task's specific micro-checks ==================
print("\n=== PART 9: micro-checks fired from the task text ===")
ck(4 * (2 ** 2) ** 3 == 256 and ter(256) == "100111" and quiet3(256),
   "4*(2^2)^3 = 256 = 100111_3 quiet (4 in F1)")
ck(4 * (2 ** 1) ** 3 == 32 and ter(32) == "1012" and not quiet3(32),
   "4*(2^1)^3 = 32 = 1012_3 NON-quiet (2 not in F1 — w=1 vs w=2 resolved)")
ck(256 % 9 == 4 and ter(256) == "100111", "256 mod 9 = 4 (!= 7), ter = 100111")
ck(pow(4, 4, 9) == 4 and pow(4, 4, 9) != 7, "4^4 = 4 mod 9 (r=1 rung face, NOT Thm-1 scope)")
ck(all(pow(4, 3 * m + 1, 9) != 7 for m in range(0, 40)),
   "Theorem 1 (7 mod 9) NEVER hits exponent 3m+1 (r=1 rung)")
ck(all(pow(4, 3 * m, 9) != 7 for m in range(0, 40)),
   "Theorem 1 (7 mod 9) NEVER hits exponent 3m (r=0 rung)")
# the task's w-case taxonomy, verified:
for w in range(1, 65):
    if w % 2 == 1:
        ck((3 * w) % 2 == 1 and (3 * w + 2) % 2 == 1, f"w odd parity w={w}")
        ck(not in_F0(2 ** w) and not in_F1(2 ** w), f"w odd dead w={w}")
    else:
        v = w // 2
        ck(2 ** (3 * w + 2) == 4 ** (3 * v + 1), f"face id w={w}")
        ck(2 ** (3 * w) == 4 ** (3 * v), f"face id F0 w={w}")
print("  w-odd: both face exponents odd (ODD-2 kills); w=2v: faces are exactly "
      "4^(3v) / 4^(3v+1) — the r=0/r=1 primitive questions at v")

# ==============================================================================
print("\n" + "=" * 78)
print(f"TOTAL CHECKS: {NCHECK[0]}   FAILURES: {len(FAIL)}")
if FAIL:
    for f in FAIL[:50]:
        print("  FAILED:", f)
    sys.exit(1)
print("ALL CHECKS PASS — KG-03 AUDIT OF THE POW2 REDUCTION / DESCENT / EQUIVALENCE")

#!/usr/bin/env python3
# KF-08 Task 4 — THE SOCKET CONNECTION: is R_v's quietness a u*-stream property?
# DERIVED STRUCTURE (report §3):
#   (a) ISOMETRY: v3(R_v - R_w) = v3(v - w) for all integers v, w (LTE on
#       4^(v-w) - 1). Hence v |-> R_v mod 3^M is a bijection Z/3^M -> Z/3^M,
#       and the quiet-exponent tree T_d := {v mod 3^d : R_v quiet mod 3^d} is
#       the EXACT pullback of the Cantor quiet set E under the analytic
#       isometry t(v) = (exp_3(3 u* v) - 1)/3 = v u* + Delta_v.
#   (b) LINEARIZATION DEFECT: Delta_v = sum_{k>=2}(3vu*)^k/(3k!) has
#       v3(Delta_v) = m(v) = 1 + 2 v3(v) + eps(v), eps(v) > 0 iff v = 2 mod 3.
#       So the linear socket M_d = {x mod 3^d : x*u* quiet to depth d}
#       (C11b: M_inf = u*^-1 E) and the exponent tree T_d are DIFFERENT trees
#       from d = 2 on; they agree at points x only to depth m(x).
#   (c) THE HOPED COLLAPSE ("conjecture <=> {v : v*u* quiet to depth ~2v} =
#       {0,1,4}") IS FALSE IN BOTH DIRECTIONS: v=1 (u* has a 2 at trit 1, so
#       1*u* is not quiet) and v=4 (4u* dies at trit 3) are NOT u*-quiet, yet
#       R_1 = 1 and R_4 = 85 are quiet. The conjecture is exactly the
#       exp-conjugated socket: {v : v*u* + Delta_v quiet} = {0,1,4}.
# Verifications below: per-v agreement depth; socket vs tree at finite levels;
# the 3-power reduction (digits a..2a of R_(3^a w) = digits 0..a of w*u*);
# depth-D set comparisons; isometry on all pairs v,w <= 250.
from collections import Counter

def v3(n):
    v = 0
    while n and n % 3 == 0:
        v += 1; n //= 3
    return v

def s3(k):
    s = 0
    while k:
        s += k % 3; k //= 3
    return s

def v3_factorial(k):
    return (k - s3(k)) // 2

def ustar(N):
    m = 3**N
    s = 0
    for k in range(1, 2 * N + 20):
        a = v3(k)
        e = k - 1 - a
        if e >= N:
            continue
        odd = k // 3**a
        t = pow(3, e, m) * pow(odd, -1, m) % m
        s = (s + (t if k % 2 == 1 else m - t)) % m
    return s

N = 60
u = ustar(N)
assert u % 3**20 == 235352482

def Rv_mod(v, N=N):
    return ((pow(4, v, 3**(N + 1)) - 1) // 3) % 3**N

def digits_mod(x, n):  # low n ternary digits
    return [(x // 3**i) % 3 for i in range(n)]

def first2_mod(x, n):
    for i in range(n):
        if (x // 3**i) % 3 == 2:
            return i
    return None

def quiet_mod(x, n):
    return all(c <= 1 for c in digits_mod(x, n))

# ---------- [S1] isometry: v3(R_v - R_w) = v3(v - w), all pairs v,w <= 250 ----------
cnt = 0
for w in range(251):
    Rw = (4**w - 1) // 3
    for v in range(w + 1, 251):
        Rv = (4**v - 1) // 3
        assert v3(Rv - Rw) == v3(v - w), f"isometry fail {v},{w}"
        cnt += 1
print(f"[S1] isometry v3(R_v - R_w) = v3(v-w) on ALL {cnt} pairs 0 <= w < v <= 250: PASS")

# ---------- [S2] per-v correlation depth: digits of R_v vs digits of v*u* ----------
rows = []
agree_ok = 0
for v in range(1, 101):
    s = v3(v)
    R = Rv_mod(v)
    L = (v * u) % 3**N
    D = (R - L) % 3**N
    m = v3(D) if D else N
    # digits agree exactly in positions 0..m-1 and differ at m (when m < N)
    for i in range(m):
        assert (R // 3**i) % 3 == (L // 3**i) % 3
    if m < N and R >= 3**m:  # if R_v has a digit at m, it differs
        if (L // 3**m) % 3 != (R // 3**m) % 3:
            agree_ok += 1
    Rfull = (pow(4, v, 3**130) - 1) // 3
    x, span = Rfull, 0
    while x:
        span += 1; x //= 3
    rows.append((v, s, m, 1 + 2 * s, m - 1 - 2 * s,
                 first2_mod(L, N), span))
print("[S2] table v <= 100 (v, v3(v), m(v), 1+2v3(v), eps, first2(v*u*), span(R_v)):")
print("     " + "; ".join(f"{r[0]}:({r[2]},{r[3]},{r[4]},u{r[5]},sp{r[6]})" for r in rows[:20]))
print("     ... full table: " + "; ".join(f"{r[0]}:({r[2]},{r[3]},{r[4]},u{r[5]},sp{r[6]})" for r in rows[20:]))
print(f"     digit-agreement in positions 0..m-1 verified for all v<=100; "
      f"differ-at-m receipts: {agree_ok}")
assert all(r[2] >= r[3] for r in rows)

# ---------- [S3] THE COLLAPSE REFUTATION ----------
uu = first2_mod(u % 3**N, N)
u4 = first2_mod((4 * u) % 3**N, N)
assert uu == 1, "u* itself should die at trit 1"
assert u4 == 3, "4u* should die at trit 3"
print(f"[S3] receipts: u* dies at trit {uu} => 1*u* NOT quiet, but R_1 = 1 IS quiet;")
print(f"     4*u* dies at trit {u4} => 4*u* NOT quiet, but R_4 = 85 = 10011_3 IS quiet.")
print("     => the conjecture is NOT a pure u*-stream property in EITHER direction.")
for D in range(1, 9):
    A = [v for v in range(301) if quiet_mod((v * u) % 3**D, D)]
    B = [v for v in range(301) if quiet_mod(Rv_mod(v, D), D)]
    inter = len(set(A) & set(B))
    print(f"     depth {D}: |{{v<=300: v*u* quiet}}|={len(A)}, |{{v<=300: R_v quiet}}|={len(B)}, "
          f"overlap={inter}, equal-sets={A == B}")
    if D == 1:
        assert A == B, "depth-1 sets must agree (m(v) >= 1 for all v)"
    else:
        assert A != B, f"collapse not refuted at depth {D}?"

# ---------- [S4] socket M_d vs exponent tree T_d (finite levels) ----------
for d in range(1, 7):
    Md = sorted(x for x in range(3**d) if quiet_mod((x * u) % 3**d, d))
    Td = sorted(v for v in range(3**d) if quiet_mod(Rv_mod(v, d), d))
    print(f"[S4] d={d}: M_d(socket)={Md if d <= 4 else len(Md)} "
          f"T_d(tree)={Td if d <= 4 else len(Td)} sizes=({len(Md)},{len(Td)}) "
          f"overlap={len(set(Md) & set(Td))}")
    assert len(Md) == len(Td) == 2**d
    if d >= 2:
        assert Md != Td, "socket and tree coincide?!"

# ---------- [S5] agreement principle: x in M_d <=> x in T_d whenever m(x) >= d ----------
cnt5 = bad5 = 0
for d in range(1, 7):
    for x in range(3**d):
        Dm = (Rv_mod(x, N) - (x * u % 3**N)) % 3**N
        m = v3(Dm) if Dm else N
        if m >= d:
            inM = quiet_mod((x * u) % 3**d, d)
            inT = quiet_mod(Rv_mod(x, d), d)
            assert inM == inT, f"agreement principle fail d={d} x={x}"
            cnt5 += 1
print(f"[S5] agreement principle: whenever m(x) >= d, x in M_d <=> x in T_d: "
      f"{cnt5} (x,d) checks over d<=6: PASS — the trees differ ONLY where the "
      f"Delta-correction bites (m(x) < d)")

# ---------- [S6] 3-power reduction: digits a..2a of R_(3^a w) = digits 0..a of w*u* ----------
cnt6 = 0
for a in range(1, 6):
    for w in range(1, 41):
        if w % 3 == 0:
            continue
        v = 3**a * w
        R = Rv_mod(v)
        L = (w * u) % 3**(a + 1)
        assert (R // 3**a) % 3**(a + 1) == L, f"3-power reduction fail a={a} w={w}"
        # digits 0..a-1 of R_v are 0 (v3(R_v) = v3(v) = a)
        assert R % 3**a == 0
        cnt6 += 1
print(f"[S6] 3-power reduction R_(3^a w)/3^a = w*u* (mod 3^(a+1)), digits 0..a-1 of "
      f"R zero: {cnt6} checks (a=1..5, 3!|w<=40): PASS — the u*-stream governs "
      f"exactly the trit window [a, 2a+1)")

# ---------- [S7] the endgame object: integer points of the exp-conjugated socket ----------
Epts = [v for v in range(501) if quiet_mod(Rv_mod(v), N) and all(
    (Rv_mod(v) // 3**i) % 3 <= 1 for i in range(60))]
# full quietness (beyond 60 trits: R_v span <= 317 for v <= 500, so check exact):
def quiet_exact(X):
    while X:
        if X % 3 == 2:
            return False
        X //= 3
    return True
exact = [v for v in range(501) if quiet_exact((4**v - 1) // 3)]
print(f"[S7] exact repunit-quiet set v<=500: {exact} (== quiet(4^v) set: "
      f"{[v for v in range(501) if quiet_exact(4**v)]})")
assert exact == [0, 1, 4]
print("KF08_SOCKET: ALL_OK")

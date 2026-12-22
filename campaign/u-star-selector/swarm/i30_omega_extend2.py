#!/usr/bin/env python3
# I30 part 2: residual depth, u*-lane (binomial second zone), Lambda=log(4)/3, final tables
import itertools, collections
def tpow(n): return 3**n
def lte_mod(a, L):
    M = tpow(a + 1 + L)
    v = (pow(4, tpow(a), M) - 1) % M
    return (v // tpow(a + 1)) % tpow(L)
def Lam(L): return lte_mod(L - 1, L)
def trits(x, L):
    t = []
    for _ in range(L): t.append(x % 3); x //= 3
    return t
def digit3(x, p): return (x % tpow(p + 1)) // tpow(p)
def inv(a, L): return pow(a % tpow(L), -1, tpow(L))

def padic_term(sign, k, Lm):
    """sign * 3^k / k  mod 3^Lm, as a 3-adic integer (k>=1)."""
    v = 0; kp = k
    while kp % 3 == 0: kp //= 3; v += 1
    e = k - v
    if e >= Lm: return 0
    return (sign * tpow(e) * inv(kp, Lm)) % tpow(Lm)

# ---- A. Lambda = log(4)/3 in Q_3 :  log(4)=log(1+3)=sum (-1)^(k+1) 3^k / k ; 3*Lambda == log(4)
print("=== A. Lambda*3 == 3-adic log(4) == 2*log(-2) ; Lambda = 2*log(-2)/3 ===")
for L in range(2, 12):
    M = tpow(L + 1)
    lf = sum(padic_term((-1) ** (k + 1), k, L + 1) for k in range(1, 2 * L + 4)) % M
    l2 = sum(padic_term(-1, k, L + 1) for k in range(1, 2 * L + 4)) % M
    ok1 = (3 * Lam(L)) % M == lf % M
    ok2 = (2 * l2) % M == (3 * Lam(L)) % M
    print(f"  L={L}: 3*Lambda == log(4): {ok1}   Lambda == 2*log(-2)/3: {ok2}")

# ---- B. the (head, core mod 27) / mod 81 dispatch table
print("\n=== B. DISPATCH TABLE (s-independent read trit_j(Lambda*core)) ===")
print("  core%27 | head%9 | pos1(row s+2) pos2(row s+3) pos3(row s+4) | verdict")
L4 = 4; lam4 = Lam(L4); M4 = tpow(L4)
for c in range(27):
    if c % 3 != 1: continue
    # positions 1,2 read mod 27; position 3 read for the 3 lifts mod 81
    t1 = trits((Lam(3) * c) % 27, 3)[1]
    t2 = trits((Lam(3) * c) % 27, 3)[2]
    lifts = []
    for hi in range(3):
        c4 = c + 27 * hi
        t3 = trits((lam4 * c4) % M4, 4)[3]
        lifts.append(f"{t3}")
    verdict = "FIRE pos1" if t1 == 2 else ("FIRE pos2" if t2 == 2 else "survives pos1-2; pos3 lifts: " + "/".join(lifts))
    print(f"   {c:5d}   |  {c%9}    |     {t1}         {t2}        {'/'.join(lifts)}      | {verdict}")

# ---- C. window survivor classes mod 81 with heads; and their s=2 sheet status
print("\n=== C. window survivors mod 81 (K=27*core, rows 4..7 clean) ===")
S4 = [c for c in range(81) if c % 3 == 1 and all(t in (0,1) for t in trits((Lam(4)*c) % 81, 4))]
print(f"  |S_4| = {len(S4)}: {S4}")
print(f"  heads: " + str(collections.Counter(c % 9 for c in S4)))

# ---- D. residual depth: s=1 survivors (exact integers) first-fire rows
print("\n=== D. s=1 members surviving window+sheet+2nd sheet through row 7: exact first-fire ===")
for c in [4, 31, 40, 79, 4 + 81, 31 + 81, 40 + 81, 79 + 81, 4 + 2*81, 31 + 2*81, 40 + 2*81, 79 + 2*81]:
    K = 3 * c
    N = pow(4, K, tpow(34))
    f = next((p for p in range(2, 34) if digit3(N, p) == 2), None)
    print(f"  core={c:4d}  K=3*core={K:5d}  first digit-2 row: {f}")

# ---- E. Mahler classes: death rows for s=1..7 (rows to 3s+8)
print("\n=== E. the two 3-adic points c4*=-7/(2L), c7*=-1/(2L): member death rows ===")
for s in range(1, 8):
    L = s + 5; M = tpow(L); lam = Lam(L); i2 = inv(2 * lam, L)
    for nm, cs in (("c4*", (-7 * i2) % M), ("c7*", (-1 * i2) % M)):
        K = tpow(s) * cs
        R = 3 * s + 9
        N = pow(4, K, tpow(R + 1))
        f = next((p for p in range(s + 1, R) if digit3(N, p) == 2), None)
        print(f"  s={s} {nm} core={cs} (mod 3^{L}): first fire row {f}  (window+sheet rows {s+1}..{2*s+2} clean by construction)")

# ---- F. zone-2 = u*-lane: W mod 3^(2s+2) = Lambda*core + 3^(s+1)*Lambda^2*C2(core) exact?
print("\n=== F. u*-lane (binomial zone 2): W_{s,core} mod 3^(2s+2) == L_s*core + 3^(s+1)*L_s^2*core(core-1)/2 ===")
for s in range(1, 5):
    Lz = 2 * s + 2; Mz = tpow(Lz); Ls = lte_mod(s, Lz)
    ok = True
    for core in range(1, 200, 7):
        if core % 3 != 1: continue
        # W = (4^(3^s*core)-1)/3^(s+1) mod 3^(2s+2)
        K = tpow(s) * core
        W = (pow(4, K, tpow(Lz + s + 1)) - 1) // tpow(s + 1)
        pred = (Ls * core + tpow(s + 1) * Ls * Ls * (core * (core - 1) // 2)) % Mz
        if W % Mz != pred: ok = False; print(f"   MISMATCH s={s} core={core}")
    print(f"  s={s}: zone-1+2 word == L_s*core + 3^(s+1)*L_s^2*C2(core) mod 3^{Lz}: {ok}")

# ---- G. c4*,c7* in every window-survivor set S_L; and their heads
print("\n=== G. two points are THE all-generation window+sheet survivors ===")
for L in range(2, 11):
    M = tpow(L); lam = Lam(L); i2 = inv(2 * lam, L)
    c4, c7 = (-7 * i2) % M, (-1 * i2) % M
    inS = all(all(t in (0,1) for t in trits((lam*c) % M, L)) for c in (c4, c7))
    print(f"  L={L}: c4*={c4} c7*={c7}  both window-survivors: {inS}")

# ---- H. exhaustive: does every member die by row 3s+C? max first-fire over all classes
print("\n=== H. exhaustive max first-fire row (cores mod 3^(s+3), s=1..3; rows to 3s+8) ===")
for s in range(1, 4):
    M = tpow(s + 3); R = 3 * s + 8
    mx, mxc, clean = 0, None, []
    for c in range(M):
        if c % 3 != 1: continue
        N = pow(4, tpow(s) * c, tpow(R + 1))
        f = next((p for p in range(s + 1, R) if digit3(N, p) == 2), None)
        if f is None: clean.append(c)
        elif f > mx: mx, mxc = f, c
    print(f"  s={s}: max first-fire = row {mx} (core {mxc}); clean-through-{R-1}: {len(clean)} classes {clean[:10]}{'...' if len(clean)>10 else ''}")

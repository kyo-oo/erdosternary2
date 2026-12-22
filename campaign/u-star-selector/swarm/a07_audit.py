#!/usr/bin/env python3
# A07 — ADVERSARIAL AUDIT of I30's TWO-CLASS COLLAPSE (omega-lane dispatch).
# Independent re-derivation: Lambda from the 3-adic log series AND from lteCoeff;
# every claim re-checked against ground truth = direct digits of 4^K.
import sys

def tpow(n): return 3**n

# ---------------- foundations (independent) ----------------
def lte_coeff(a, L):
    """lteCoeff a mod 3^L ; lteCoeff a = (4^(3^a)-1)/3^(a+1)."""
    M = tpow(a+1+L)
    v = (pow(4, tpow(a), M) - 1) % M
    assert v % tpow(a+1) == 0
    return (v // tpow(a+1)) % tpow(L)

def Lam(L, check=True):
    val = lte_coeff(L-1, L)
    if check:  # stability: const for a >= L-1
        for a in range(L-1, L+3):
            assert lte_coeff(a, L) == val, ("stability fail", L, a)
    return val

def pterm(sign, k, Lm):
    """sign * 3^k / k  mod 3^Lm (3-adic)."""
    v, kp = 0, k
    while kp % 3 == 0: kp //= 3; v += 1
    e = k - v
    if e >= Lm: return 0
    return (sign * tpow(e) * pow(kp, -1, tpow(Lm))) % tpow(Lm)

def log_minus2(Lm):   # log(1-3) = -sum 3^k/k
    return sum(pterm(-1, k, Lm) for k in range(1, 2*Lm+6)) % tpow(Lm)

def trit(x, j): return (x % tpow(j+1)) // tpow(j)
def trits(x, L): return [trit(x, j) for j in range(L)]
def digit3(x, p): return (x % tpow(p+1)) // tpow(p)
def inv(a, L): return pow(a % tpow(L), -1, tpow(L))

print("="*78)
print("F0. LAMBDA independently: log-series vs lteCoeff-stable; banked values")
ok = True
for L in range(2, 16):
    M1 = tpow(L+1)
    l4 = sum(pterm(1 if k % 2 == 1 else -1, k, L+1) for k in range(1, 2*L+6)) % M1
    lm = log_minus2(L+1)
    a1 = (3*Lam(L)) % M1 == l4 % M1          # 3*Lambda == log(4)
    a2 = (2*lm) % M1 == l4 % M1              # 2*log(-2) == log(4)
    ok &= a1 and a2
    if L <= 11 or L == 15:
        print(f"  L={L:2d}  Lambda={Lam(L):<22d} 3Lam==log4:{a1}  2log(-2)==log4:{a2}")
assert ok
assert [Lam(L) for L in range(2, 8)] == [7, 16, 16, 178, 664, 664]
print("  Lambda trits (lo->hi), L=10:", trits(Lam(10), 10), " (banked: 7,16,16,178,664,664 OK)")

# sheet-assembly identity: lteCoeff s == Lambda - 3^(s+1) mod 3^(s+2)
print("  sheet assembly lteCoeff s == Lam - 3^(s+1) (mod 3^(s+2)), s=1..12:",
      all((lte_coeff(s, s+2) - (Lam(s+2) - tpow(s+1))) % tpow(s+2) == 0 for s in range(1, 13)))

# ---------------- PART 1: trit-dichotomy table, s<=7, ALL cores ----------------
print("\n" + "="*78)
print("P1. TRIT DICHOTOMY (window: fire iff trit=2 | sheet: fire iff trit=0), s=1..7")
print("    exhaustive over ALL cores c=1 mod 3, c mod 3^(s+2); ground truth 4^(3^s c)")
mm = tot = 0
for s in range(1, 8):
    L = s+2; M = tpow(L); lam = Lam(L); bad = 0; n = 0
    wf = [0]*(s+1); sf = 0; surv = 0
    for c in range(1, M, 3):
        n += 1
        N = pow(4, tpow(s)*c, tpow(2*s+3))
        clean = True
        for k in range(s+1):                      # window rows s+1..2s+1 = positions 0..s
            d = digit3(N, s+1+k); pred = (trit(lam*c, k) == 2)
            if d == 2: wf[k] += 1; clean = False
            if (d == 2) != pred: bad += 1
        d = digit3(N, 2*s+2); pred = (trit(lam*c, s+1) == 0)   # sheet row 2s+2
        if d == 2: sf += 1; clean = False
        if (d == 2) != pred: bad += 1
        if clean: surv += 1
    mm += bad; tot += n
    print(f"  s={s}: cores={n:<6d} window-fires/pos={wf} sheet-fires={sf:<5d}"
          f" survivors={surv} (2^(s+1)={2**(s+1)})  MISMATCHES={bad}")
    assert surv == 2**(s+1), (s, surv)
print(f"  TOTAL mismatches over {tot} cores x ({'all window+sheet rows'}): {mm}  ->",
      "DICHOTOMY CONFIRMED" if mm == 0 else "DICHOTOMY ***BROKEN***")
# core=2 mod 3 dies at row s+1 (banked omega_cut_certificate), s=1..3
bad2 = sum(1 for s in (1,2,3) for c in range(2, tpow(s+3), 3)
           if digit3(pow(4, tpow(s)*c, tpow(s+2)), s+1) != 2)
print(f"  core=2 mod 3 fires at row s+1 (s=1..3, all cores): violations={bad2}")

# ---------------- PART 2: pinned classes' death rows, s<=15 ----------------
print("\n" + "="*78)
print("P2. PINNED CLASSES c4*=-7/(2Lam), c7*=-1/(2Lam): TRUE death rows s=1..15")
print("    (core precision L=4s+12 => rows p<=L+s exact; I30 used L=s+5 => p<=2s+5 only)")
res = {}
for s in range(1, 16):
    L = 4*s+12; M = tpow(L); lam = Lam(L); i2 = inv(2*lam % M, L)
    for nm, num in (("c4*", -7), ("c7*", -1)):
        cstar = (num*i2) % M
        K = tpow(s)*cstar
        R = 5*s+12                       # <= L+s = 5s+12 exactly
        N = pow(4, K, tpow(R+1))
        f = next((p for p in range(s+1, R+1) if digit3(N, p) == 2), None)
        assert all(digit3(N, p) != 2 for p in range(s+1, 2*s+3)), "window/sheet dirty?!"
        res[(s, nm)] = f
        r = f"{f/s:.2f}" if f else ">%.2f" % (R/s)
        print(f"  s={s:2d} {nm}: death row {f}  ratio {r}")
print("  ratios death/s:", {nm: [ (res[(s,nm)]/s if res[(s,nm)] else None) for s in range(1,16)]
                             for nm in ("c4*","c7*")})

# reproduce I30's (under-precise L=s+5) table to diagnose the artifact
print("  --- I30 reproduction: truncation L=s+5 (rows >2s+5 belong to the TRUNCATED")
print("      integer, not the 3-adic class) ---")
for s in range(1, 8):
    L = s+5; M = tpow(L); lam = Lam(L); i2 = inv(2*lam % M, L); row = []
    for num in (-7, -1):
        cs = (num*i2) % M; K = tpow(s)*cs
        N = pow(4, K, tpow(3*s+10))
        f = next((p for p in range(s+1, 3*s+9) if digit3(N, p) == 2), None)
        row.append(f"{f}" if f else f">={3*s+9}")
    print(f"    s={s}: truncated-int first-fire = {row}   vs TRUE class = {res[(s,'c4*')]},{res[(s,'c7*')]}"
          f"   (safe rows of truncation: p<= {2*s+5})")

# ---------------- PART 3: K_J family, J=7..20 ----------------
print("\n" + "="*78)
print("P3. K_J = 858 + sum_{j=7..J} 3^j : class membership + death rows")
lam6 = Lam(6); c7s729 = (-1*inv(2*lam6 % 729, 6)) % 729
assert (2*lam6*286 + 1) % 729 == 0
print(f"  c7* mod 729 = {c7s729} ; 2*Lam*286 == -1 (mod 729): True  (286 = -1/(2Lam) mod 729)")
Lb = 26; Mb = tpow(Lb); lamb = Lam(Lb)
c7s_full = (-1*inv(2*lamb % Mb, Lb)) % Mb
print(f"  c7* trits at positions 5..12: {trits(c7s_full, 13)[5:]}")
print("   J | K_J/3 mod 729 | agree-level with c7* | death row of 4^K_J | row-J")
for J in range(7, 21):
    KJ = 858 + sum(tpow(j) for j in range(7, J+1))
    core = KJ // 3
    assert KJ == 3*core and core % 729 == 286 == c7s729
    v = max(l for l in range(0, 30) if core % tpow(l) == c7s_full % tpow(l)) if core < Mb else 0
    v = 0
    for l in range(1, 30):
        if core % tpow(l) == c7s_full % tpow(l): v = l
        else: break
    R = 90
    N = pow(4, KJ, tpow(R+1))
    f = next((p for p in range(2, R+1) if digit3(N, p) == 2), None)
    print(f"  {J:3d} | {core%729:<12d} | lev={v} | {f} | {f-J if f else '>?'}")

# ---------------- PART 4: rows 5/6 at s=1, exact ----------------
print("\n" + "="*78)
print("P4. s=1 members die at rows 5/6 — exact verification")
L = 20; M = tpow(L); lam = Lam(L); i2 = inv(2*lam % M, L)
c4s = (-7*i2) % M; c7s = (-1*i2) % M
assert c4s % 243 == 58 and c7s % 243 == 43
print(f"  level-5 slice: c4* mod 243 = {c4s%243}, c7* mod 243 = {c7s%243}  (Bézout pins 58/43 OK)")
print(f"  2*Lam mod 243 = {(2*lam)%243} (Bézout modulus 113); 113*58+7={(113*58+7)%243}, 113*43+1={(113*43+1)%243} (0=Bézout pins)")
for nm, cs, want in (("c4*", c4s, 5), ("c7*", c7s, 6)):
    K = 3*cs
    N = pow(4, K, tpow(30))
    digs = [digit3(N, p) for p in range(0, 13)]
    f = next(p for p in range(2, 30) if digit3(N, p) == 2)
    print(f"  {nm} member K=3*core: rows 0..12 digits = {digs}")
    print(f"      first fire row = {f} (claim {want}); rows 2,3,4 clean = "
          f"{all(digit3(N,p) in (0,1) for p in (2,3,4))}; match = {f == want}")
    assert f == want
# banked kernels
assert pow(4, 174, 729) == 496 and digit3(496, 5) == 2 and 174 == 3*58
assert pow(4, 129, 2187) == 1495 and digit3(1495, 6) == 2 and 129 == 3*43
print("  banked kernels: 4^174=496 mod 729 (row5=2), 4^129=1495 mod 2187 (row6=2) OK")

# ---------------- PART 5: all-generation? survivor sets s<=10 ----------------
print("\n" + "="*78)
print("P5. SURVIVOR SETS of the full trit table, s=1..10; third class?")
for s in range(1, 11):
    L = s+2; M = tpow(L); lam = Lam(L)
    WSS = [c for c in range(1, M, 3)
           if all(trit(lam*c, j) in (0, 1) for j in range(1, s+1))
           and trit(lam*c, s+1) in (1, 2)]
    assert len(WSS) == 2**(s+1)
    i2 = inv(2*lam % M, L)
    pins = [(-7*i2) % M, (-1*i2) % M]
    inpins = all(p in WSS for p in pins)
    # classes surviving generations 1..s (window+sheet of EVERY g<=s)
    SURV = [c for c in WSS if all(trit(lam*c, j) == 1 for j in range(2, s+1))
            and trit(lam*c, 1) in (0, 1)]
    # ground truth: every WSS class really clean at gen s; every SURV class clean at all g<=s
    gt_wss = all(all(digit3(pow(4, tpow(s)*c, tpow(2*s+3)), p) != 2
                     for p in range(s+1, 2*s+3)) for c in WSS[:64]) if len(WSS) > 64 else \
              all(all(digit3(pow(4, tpow(s)*c, tpow(2*s+3)), p) != 2
                     for p in range(s+1, 2*s+3)) for c in WSS)
    gt_surv = all(all(digit3(pow(4, tpow(g)*c, tpow(2*g+3)), p) != 2
                      for p in range(g+1, 2*g+3)) for c in SURV for g in range(1, s+1))
    doomed = [c for c in SURV if trit(lam*c, s+1) == 2]
    gt_doom = all(digit3(pow(4, tpow(s+1)*c, tpow(2*s+4)), 2*s+3) == 2 for c in doomed)
    red = sorted(set(c % tpow(s+1) for c in SURV))
    print(f"  s={s:2d}: |WSS|={len(WSS)}=2^{s+1} pins-in:{inpins} |SURV[1..s]|={len(SURV)}"
          f" (pins+{len(SURV)-2} doomed)  SURV red mod 3^{s+1} == pins mod 3^{s+1}: "
          f"{red == sorted(p % tpow(s+1) for p in [(-7*inv(2*lam%tpow(s+1),s+1))%tpow(s+1), (-1*inv(2*lam%tpow(s+1),s+1))%tpow(s+1)])}"
          f"  GT-clean(WSS):{gt_wss} GT-clean(SURV all g):{gt_surv} GT-doomed-die@s+1:{gt_doom}")
    assert len(SURV) == 4 and inpins and gt_wss and gt_surv and gt_doom
# 2-of-3 branching (Lean omega_survivor_two_children): window-only tree S_L
print("  2-of-3 branching check (window-only survivor tree):")
for L in range(2, 9):
    lam = Lam(L+1); M = tpow(L)
    S = [c for c in range(1, M, 3) if all(trit(lam*c, j) in (0, 1) for j in range(1, L))]
    br = []
    for c in S:
        br.append(sum(1 for t in range(3)
                      if all(trit(lam*(c+t*M), j) in (0, 1) for j in range(1, L+1))))
    print(f"    L={L}: |S_L|={len(S)} branching histogram = "
          f"{ {b: br.count(b) for b in set(br)} } (claim: every class has exactly 2)")

print("\nAUDIT COMPLETE")

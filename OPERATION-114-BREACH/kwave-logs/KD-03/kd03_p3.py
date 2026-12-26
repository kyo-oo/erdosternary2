# KD-03 Task 3: SHIFT THEOREM (dual streams) + ANCHOR COLLAPSE + C11b SOCKET CONNECTION
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kd03_lib import *

log = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "kd03_p3.log"), "w")
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); log.write(s + "\n"); log.flush()

U = ustar(60)

# --- S1: SHIFT THEOREM: the cube exponent's atlas = base atlas shifted one scale ---
P("== S1: SHIFT THEOREM: e = 3v+eps: a_t(e) = 3a_(t-1)(v)+eps ; j_t(e) = j_(t-1)(v) EXACTLY (no edge case) ==")
cnt = edge = spine = bnd = 0
for v in range(2, 201):
    Te = 0
    while 3**(Te + 1) <= 3 * v + 1:
        Te += 1
    for t in range(1, Te + 1):
        for eps in (0, 1):
            e = 3 * v + eps
            a, j = v % 3**t, v // 3**t          # base scale t
            ae, je = e % 3**(t + 1), e // 3**(t + 1)   # face scale t+1
            assert ae == 3 * a + eps             # anchor: tripled + eps
            assert je == j                        # THE SOURCE IS SHIFT-INVARIANT (NO edge case:
            cnt += 1                              #  floor((3v+1)/3^(t+1)) = floor(v/3^t) always)
            # face chart legal => spine + boundary theorems on the face window
            if je % 3 != 0 and 4**ae < 3**(t + 2):
                prec = t + 26
                Mp = 3**prec
                Lin = pow(4, ae, Mp) * (je % Mp) % Mp * U % Mp
                for i in range(0, t + 1):
                    assert dg(4**e, t + 2 + i) == dg(Lin, i)
                assert dg(4**e, 2 * t + 4) == (dg(Lin, t + 2) + 2) % 3
                spine += t + 1; bnd += 1
P("checked", cnt, "(v,t,eps) triples: a_t(3v+eps) = 3a+eps, j_t(3v+eps) = j (source invariant, NO edge case:",
  "floor((3v+1)/3^(t+1)) = floor(v/3^t) always). PASS")
P("   face-window spine (Thm I on the cube):", spine, "digit checks +", bnd,
  "boundary checks (Thm II on the cube) at legal face charts. PASS")

# --- S2: the unit-multiplier law: Lin(e,t+1) = 4^(2a+eps) * Lin(v,t) -----------------
P("== S2: DUAL-STREAM UNIT LAW: 4^(3a+eps) j u* = 4^(2a+eps) * (4^a j u*) : same source, explicit unit ==")
P("   (x = 4^a -> 4^eps x^3 on anchors; stream of face at scale t+1 = unit-multiple of stream of base at scale t)")
cnt = 0
for v in range(2, 201):
    for t in range(1, 8):
        a, j = v % 3**t, v // 3**t
        if j == 0:
            break
        if j % 3 == 0:
            continue
        prec = t + 24
        Mp = 3**prec
        for eps in (0, 1):
            Xb = pow(4, a, Mp) * (j % Mp) % Mp * U % Mp          # base linear model
            Xf = pow(4, 3 * a + eps, Mp) * (j % Mp) % Mp * U % Mp  # face linear model
            assert Xf == pow(4, 2 * a + eps, Mp) * Xb % Mp        # EXACT unit scaling
            assert pow(4, 2 * a + eps, 3) == 1                    # the multiplier is a unit == 1 mod 3
            cnt += 1
P("checked", cnt, "cases: LinModel(3v+eps, scale t+1) = 4^(2a+eps) * LinModel(v, scale t), exact. PASS")

# --- S3: u*-stream shift-equivariance (the 'does u* commute with 3-shifts' question) --
P("== S3: u*-stream equivariance: digit_i((3j)u*) = digit_(i-1)(j u*) (i>=1), d_0 = 0; D(3j) = D(j)+1 ==")
cnt = 0
for j in list(range(1, 60)) + [189, 4243 // 3, 7 * 3**4, 5215, 15645]:
    prec = 40
    Mp = 3**prec
    X = (j % Mp) * U % Mp
    X3 = (3 * j % Mp) * U % Mp
    assert dg(X3, 0) == 0
    for i in range(1, 16):
        assert dg(X3, i) == dg(X, i - 1)
    cnt += 1
P("checked", cnt, "sources: stream(3j) = stream(j) shifted down one trit (u*-multiplication IS 3-equivariant). PASS")
P("   champions re-verified: D(7) =", next((i for i in range(60) if dg((7*U) % 3**60, i) == 2), None),
  "; D(21) =", next((i for i in range(60) if dg((21*U) % 3**60, i) == 2), None),
  "; D(63) =", next((i for i in range(60) if dg((63*U) % 3**60, i) == 2), None),
  "; D(189) =", next((i for i in range(60) if dg((189*U) % 3**60, i) == 2), None),
  "; D(567) =", next((i for i in range(60) if dg((567*U) % 3**60, i) == 2), None),
  " (banked: 14, 15, 16, 18, 19 -> div3_chain D(3j)=D(j)+1)")

# --- S4: ANCHOR COLLAPSE (Thm F): rows 0..t+1 of 4^(3v+eps) = rows of 4^(3a+eps), a = v mod 3^t
P("== S4: ANCHOR COLLAPSE: rows 0..t+1 of 4^(3v+eps) == rows 0..t+1 of 4^(3(v mod 3^t)+eps) ==")
cnt = kill = 0
surv = {0: [], 1: []}
for v in range(2, 251):
    T = 0
    while 3**(T + 1) <= v:
        T += 1
    dead = {0: False, 1: False}
    for t in range(1, T + 1):
        a = v % 3**t
        for eps in (0, 1):
            M = 3**(t + 2)
            X = pow(4, 3 * v + eps, M)
            Y = pow(4, 3 * a + eps, M)
            for p in range(0, t + 2):
                assert dg(X, p) == dg(Y, p)      # unconditional Bridge-A copy
            if first2(Y) is not None and first2(Y) <= t + 1:
                # the anchor cube shows a 2 INSIDE the window => 4^(3v+eps) dead at row <= t+1
                assert first2(X) == first2(Y) <= t + 1
                dead[eps] = True
                kill += 1
            cnt += 1
    for eps in (0, 1):
        if not dead[eps]:
            surv[eps].append(v)
P("checked", cnt, "(v,t,eps) triples: the anchor-block copy law holds unconditionally. PASS")
P("   anchor-block deaths observed:", kill, "(v,t,eps) events; e.g. v=2: a=2, 4^6=12121201_3 row 2 = 2 at t=1).")
P("   F0 survivors v in [2,250] (no t <= log3(v) with anchor-cube 2 visible):", len(surv[0]), "values:",
  surv[0][:24], "...")
P("   F1 survivors:", len(surv[1]), "values:", surv[1][:24], "...")
# ladder consistency: all survivors still have non-quiet cubes (die higher)
bad = [v for v in surv[0] if quiet(4**(3 * v))] + [v for v in surv[1] if quiet(4**(3 * v + 1))]
assert bad == []
P("   ladder consistency: every survivor's cube 4^(3v)/4^(3v+1) is still NON-QUIET (dies above the",
  "anchor window) — consistent with quiet(4^K) iff K in {0,1,4}, K<=750. PASS")

# --- S5: dead-band table (the gap law on the residue path) --------------------------
P("== S5: DEAD-BAND TABLE: dead_eps(t) = {a in [0,3^t): first2(4^(3a+eps)) <= t+1}; v must avoid v mod 3^t in dead_eps(t) ==")
P("   (in-context: 3a+eps >= 5 uses minimality '4^c non-quiet for 5<=c<K0'; 4^3=64, 4^12, 4^13 finite banked)")
for t in range(1, 9):
    M = 3**(t + 2)
    d0 = [a for a in range(0, 3**t) if (lambda Y: first2(Y) is not None and first2(Y) <= t + 1)(pow(4, 3 * a, M))]
    d1 = [a for a in range(0, 3**t) if (lambda Y: first2(Y) is not None and first2(Y) <= t + 1)(pow(4, 3 * a + 1, M))]
    P("   t=%d: |dead_F0| = %d / 3^%d ; |dead_F1| = %d ; F0 dead set: %s%s" %
      (t, len(d0), t, len(d1), str(d0[:12]), " ..." if len(d0) > 12 else ""))
# verify the in-context F0/F1 anchor-collapse consequence (a=1 dies for F0 at t>=2; a=1 lives for F1)
P("   checks: 4^3 = 64 = 2101_3 (F0 anchor a=1 dead, row 3); 4^4 = 256 = 100111_3 (F1 anchor a=1 ALIVE);",
  " 4^12, 4^13 non-quiet (anchor a=4 dead both faces, rows 10/10,14):",
  digits3(64), quiet(256), first2(4**12), first2(4**13))

# --- S6: THE SOCKET C11b: M_inf = u*^-1 E, IFS, window membership --------------------
P("== S6: SOCKET C11b: M_d = {x mod 3^d : x*u* clean to depth d}; IFS M_d = 3M_(d-1) ⊔ (u*^-1 + 3M_(d-1)) ==")
uinv1 = pow(U % 3, -1, 3)                  # u*^-1 mod 3 = 1 (u* = 1 mod 3)
Md_prev = {0}                              # M_0 (mod 1)
for d in range(1, 15):
    M = 3**d
    # direct: M_d = {x in [0,3^d): digits of x*u* mod 3^d all <= 1}
    Md_d = set(x for x in range(3**d) if all(dg((x * U) % M, i) <= 1 for i in range(d)))
    # IFS: M_d = {3m : m in M_(d-1)} ∪ {u*^-1 + 3m : m in M_(d-1)}   (u*^-1 at depth d)
    uinv_d = pow(U % M, -1, M)
    ifs = set(3 * m % M for m in Md_prev)
    for m in Md_prev:
        ifs.add((uinv_d + 3 * m) % M)
    assert ifs == Md_d, d
    assert len(Md_d) == 2**d, (d, len(Md_d))
    Md_prev = Md_d
P("verified d = 1..14: M_d by direct enumeration == IFS construction M_d = 3M_(d-1) ⊔ (u*^-1 + 3M_(d-1)),",
  "|M_d| = 2^d exactly (14/14). PASS  [banked: d <= 20]")
P("   u*^-1 mod 3 =", uinv1, "; M_3 =", sorted(x for x in range(27) if all(dg((x*U)%27,i)<=1 for i in range(3))))

# window-socket sets W_d and the chart membership
P("-- window-socket set W_d = {x mod 3^d : d_i(x u*) <= 1 (i <= d-2), d_(d-1)(x u*) != 0}; window-clean <=> member --")
for d in range(2, 13):
    M = 3**d
    Wd = set(x for x in range(M)
             if all(dg((x * U) % M, i) <= 1 for i in range(d - 1)) and dg((x * U) % M, d - 1) != 0)
    assert len(Wd) == 2**d, (d, len(Wd))
P("verified |W_d| = 2^d for d = 2..12 (12/12). PASS")
cnt = 0
for m in range(5, 201):
    for (a, s, j) in charts(m):
        M = 3**(s + 1)
        x = (pow(4, a, M) * (j % M)) % M
        member = all(dg((x * U) % M, i) <= 1 for i in range(s + 1))
        spine_clean = all(dg(4**m, s + 1 + i) <= 1 for i in range(s + 1))
        assert member == spine_clean
        M2 = 3**(s + 2)
        x2 = (pow(4, a, M2) * (j % M2)) % M2
        memb2 = (all(dg((x2 * U) % M2, i) <= 1 for i in range(s + 1)) and dg((x2 * U) % M2, s + 1) != 0)
        win_clean = all(dg(4**m, s + 1 + i) <= 1 for i in range(s + 2))
        assert memb2 == win_clean
        cnt += 1
P("checked", cnt, "legal charts (m=5..200): spine-clean(4^m rows s+1..2s+1) <=> 4^a j in M_(s+1);",
  "window-clean(through row 2s+2) <=> 4^a j in W_(s+2). PASS")
P("   => THE PRIMITIVE EXCLUSION IN SOCKET LANGUAGE: 4^(3v+eps) quiet requires, at every scale t,")
P("      the ANCHOR-SCALED source 4^eps (4^(v mod 3^(t-1)))^3 * j_(t-1)(v)  to be a W-socket member,")
P("      i.e. an M_-member with nonzero boundary digit — while v's own atlas fires somewhere.")

# --- S7: deep witnesses: the roof residual on the primitive slice -------------------
P("== S7: roof residual on the primitive slice: v = 189 (e = 567 = 3^4*7+... ), v = 4243 (e = 12729) ==")
for v, e in [(189, 567), (4243, 12729)]:
    S = 0
    while 3**(S + 1) <= e:
        S += 1
    allclean = True
    for t in range(0, S + 1):
        Nt = pow(4, e, 3**(t + 2)) // 3**(t + 1)   # N_t mod-sufficient: rows t+1..2t+1 of 4^e
        # exact N_t needs full 4^e; use modular: digits of N_t to depth t = digits of H_t
        Ht = H_mod(e, t, U, t + 2)
        for i in range(t + 1):
            assert dg(Ht, i) == dg(pow(4, e, 3**(2 * t + 3)), t + 1 + i)  # window exactness again
            if dg(Ht, i) == 2:
                allclean = False
    f2 = None
    for p in range(0, 2 * S + 6):
        if dg(pow(4, e, 3**(2 * S + 8)), p) == 2:
            f2 = p
            break
    # true first2 by ladder knowledge (banked A08): 567 -> 21, 12729 -> 27; verify beyond windows:
    P("   v = %d, e = %d: all %d windows clean = %s; first 2 at row %s (roof zone: rows > %d = 2log3(e)+1)" %
      (v, e, S + 1, allclean, f2, 2 * S + 1))
P("   [both are F0-face primitive-shaped: 4^v non-quiet, all cube WINDOWS clean, kill lands in the roof]")

log.close()

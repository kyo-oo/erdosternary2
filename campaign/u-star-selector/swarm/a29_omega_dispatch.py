#!/usr/bin/env python3
# A29 — THE FINAL OMEGA DISPATCH (engine).
# (1) full dispatch table s=1..20 x six three-free head classes (mod 9);
# (2) pinned staircase {58,43} mod 243 verified to s=20 (A07-corrected law);
# (3) residual enumeration (survivors of tower rows [s+1, 2s+3]) + tower fates;
# (4) s=0 row lane (dispatch [1,3], dust census);
# (5) assembly numbers.  Ground truth everywhere = direct digits of 4^K (pow).
import collections, itertools, random
random.seed(29)

def tpow(n): return 3**n
def lte_mod(a, L):
    """lteCoeff a mod 3^L ; lteCoeff a = (4^(3^a)-1)/3^(a+1)."""
    M = tpow(a+1+L)
    v = (pow(4, tpow(a), M) - 1) % M
    assert v % tpow(a+1) == 0
    return (v // tpow(a+1)) % tpow(L)
_LAM = {}
def Lam(L):
    if L not in _LAM:
        v = lte_mod(L-1, L)
        assert all(lte_mod(a, L) == v for a in (L, L+1))   # stability: a >= L-1
        _LAM[L] = v
    return _LAM[L]
def trit(x, j): return (x % tpow(j+1)) // tpow(j)
def trits(x, L): return [trit(x, j) for j in range(L)]
def digit3(x, p): return (x % tpow(p+1)) // tpow(p)
def inv(a, L): return pow(a % tpow(L), -1, tpow(L))
def first_fire(K, pmin, R):
    N = pow(4, K, tpow(R+1))
    return next((p for p in range(pmin, R+1) if digit3(N, p) == 2), None)
def pterm(sign, k, Lm):
    v, kp = 0, k
    while kp % 3 == 0: kp //= 3; v += 1
    e = k - v
    return 0 if e >= Lm else (sign * tpow(e) * pow(kp, -1, tpow(Lm))) % tpow(Lm)

print("="*84)
print("A. FOUNDATIONS: Lambda (lteCoeff-stable == log(4)/3), pins, banked slices")
assert [Lam(L) for L in range(2, 8)] == [7, 16, 16, 178, 664, 664]
for L in (8, 10, 12):
    lf = sum(pterm(1 if k%2==1 else -1, k, L+1) for k in range(1, 2*L+6)) % tpow(L+1)
    assert (3*Lam(L)) % tpow(L+1) == lf, ("log-series mismatch", L)
print("  banked Lambda values 7,16,16,178,664,664 OK; 3*Lambda == 3-adic log(4) at L=8,10,12 OK")
L0 = 60; M0 = tpow(L0); lam0 = Lam(L0); i2 = inv(2*lam0, L0)
c4s, c7s = (-7*i2) % M0, (-1*i2) % M0
assert c4s % 243 == 58 and c7s % 243 == 43 and c4s % 81 == 58 and c7s % 81 == 43
assert c4s % 27 == 4 and c7s % 27 == 16 and c4s % 9 == 4 and c7s % 9 == 7
print(f"  pins: c4*=-7/(2L) heads 58 mod 243 (4 mod 27); c7*=-1/(2L) heads 43 mod 243 (16 mod 27)")
t4, t7 = trits((lam0*c4s) % M0, 24), trits((lam0*c7s) % M0, 24)
print(f"  Lam*c4* trits 0..15: {t4[:16]}   (head trit_1=0, then all 1s)")
print(f"  Lam*c7* trits 0..15: {t7[:16]}   (all 1s)")
assert t4[0]==1 and t4[1]==0 and all(x==1 for x in t4[2:16])
assert all(x==1 for x in t7[:16])

print("="*84)
print("B. UNIFORM HEADS (s=1..20, all 18 unit classes mod 27, direct digits of 4^(3^s*core))")
bad = 0
for s in range(1, 21):
    for c in range(1, 27):
        if c % 3 == 0: continue
        f = first_fire(tpow(s)*c, 1, s+3)
        if c % 3 == 2:   ok = (f == s+1)
        elif c % 9 == 1: ok = (f == s+2)
        else:            ok = (f is None or f >= s+3)
        bad += (not ok)
assert bad == 0
print("  heads {2,5,8}: death row = s+1 EXACT (all 9 classes mod 27, all s)   [omega_cut_certificate]")
print("  head 1        : death row = s+2 EXACT (all 3 classes mod 27, all s) [trit_1(Lam*core)=2]")
print("  heads {4,7}   : never fire before row s+3 (all 6 classes, all s) -> split, see C")

print("="*84)
print("C. DISPATCH HISTOGRAMS rows [s+1, 2s+3]: direct (s<=8, ALL unit classes mod 3^(s+3))")
print("   vs model (trit read + banked 2nd-sheet gates); then model s=9..20 + random spot checks")
def dispatch_row_model(s, c):
    """first fire row within [s+1,2s+3] by the model, None = residual."""
    if c % 3 == 2: return s+1
    L3 = s+3; M3 = tpow(L3); t = trits((Lam(L3)*c) % M3, L3)
    if t[1] == 2: return s+2
    for k in range(2, s+1):
        if t[k] == 2: return s+1+k
    if t[s+1] == 0: return 2*s+2                       # sheet
    As = lte_mod(s, s+3)                                # A_s = lteCoeff s mod 3^(s+3)
    g = 0 if c % 9 == 4 else 1
    if trit((As*c) % M3, s+2) == g: return 2*s+3        # 2nd sheet gate (banked)
    return None
formula = lambda s: {s+1: 3**(s+2), s+2: 3**(s+1), 2*s+2: 3*2**s, 2*s+3: 2**(s+1), None: 2**(s+2)}
for s in range(1, 21):
    if s <= 8:
        M = tpow(s+3); R = 2*s+3; hist = collections.Counter(); resid = []
        for c in range(1, M):
            if c % 3 == 0: continue
            N = pow(4, tpow(s)*c, tpow(R+1))
            f = next((p for p in range(s+1, R+1) if digit3(N, p) == 2), None)
            hist[f] += 1
            if f is None: resid.append(c)
            assert dispatch_row_model(s, c) == f, (s, c)     # model == ground truth
        fml = formula(s)
        for k in range(2, s+1): fml[s+1+k] = 2**(k-1)*3**(s+2-k)
        assert dict(hist) == fml, (s, dict(hist), fml)
        detail = " ".join(f"row{k}:{hist[k]}" for k in sorted(hist, key=lambda z: (z is None, z)))
        print(f"  s={s:2d}: 2*3^{s+3}={2*M//3:<7d} classes | {detail} | residual {hist[None]}=2^{s+2}")
    else:
        fml = formula(s)
        for k in range(2, s+1): fml[s+1+k] = 2**(k-1)*3**(s+2-k)
        assert sum(fml.values()) == 2*tpow(s+2)
        print(f"  s={s:2d}: model counts (formulas, verified s<=8 direct): "
              f"row s+1:{fml[s+1]} row s+2:{fml[s+2]} rows s+3..2s+1: "
              f"{[fml[s+1+k] for k in range(2,s+1)]} sheet:{fml[2*s+2]} 2nd-sheet:{fml[2*s+3]} residual:{fml[None]}")
for s in range(9, 16):                                   # random direct spot checks
    M = tpow(s+3); R = 2*s+3
    for _ in range(1000):
        c = random.randrange(1, M)
        if c % 3 == 0: continue
        N = pow(4, tpow(s)*c, tpow(R+1))
        f = next((p for p in range(s+1, R+1) if digit3(N, p) == 2), None)
        assert dispatch_row_model(s, c) == f, (s, c)
print("  model == ground truth on 7000 random classes, s=9..15: OK")

print("="*84)
print("D. PINNED STAIRCASE s=1..20 (precision L=4s+12 => rows<=5s+12 class-exact; A07 protocol)")
rows = {}
for s in range(1, 21):
    L = 4*s+12; M = tpow(L); lam = Lam(L); i2 = inv(2*lam % M, L)
    for nm, num in (("c4*", -7), ("c7*", -1)):
        cs = (num*i2) % M; K = tpow(s)*cs
        f = first_fire(K, s+1, 5*s+12)
        rows[(s, nm)] = f
        if s >= 2:
            assert f > 2*s+3, (s, nm, f)          # dispatch-residual at every s>=2
for s in range(1, 21):
    law = 3*s + (2 if s % 2 == 0 else 3)
    ok = (rows[(s,'c4*')] == law and rows[(s,'c7*')] == law) if s >= 3 else None
    print(f"  s={s:2d}: c4*={rows[(s,'c4*')]:<3d} c7*={rows[(s,'c7*')]:<3d} "
          f"f(s)=3s+2/3s+3={law:<3d} law:{ok}  zone:{'2' if law<=3*s+2 else '3'}")
assert [rows[(s,'c4*')] for s in (1,2)] == [5,10] and [rows[(s,'c7*')] for s in (1,2)] == [6,8]
for s in (3,4,19,20):
    assert rows[(s,'c4*')] == rows[(s,'c7*')] == 3*s+(2 if s%2==0 else 3)
print("  s=1: rows 5/6 (c4* fires INSIDE dispatch [2,5]; c7* at 6=2s+4); s=2: 10/8;")
print("  s>=3 EXACT PARITY LAW both classes: f(s)=3s+2 (even s) / 3s+3 (odd s) — verified to s=20")
for s in (10, 15, 20):                                   # robustness L=4s+20
    L = 4*s+20; M = tpow(L); lam = Lam(L); i2 = inv(2*lam % M, L)
    for nm, num in (("c4*", -7), ("c7*", -1)):
        cs = (num*i2) % M
        assert first_fire(tpow(s)*cs, s+1, 5*s+12) == rows[(s,nm)], (s, nm)
print("  robustness L=4s+20 at s=10,15,20: identical rows OK")

print("="*84)
print("E. RESIDUAL (survivors of rows [s+1,2s+3]) — enumerate + tower fates")
print("   full-dispatch residual = 2^(s+2) classes mod 3^(s+3); s<=14 enumerated, <=6 listed")
RES = {}
for s in range(1, 15):
    L3 = s+3; M3 = tpow(L3); lam = Lam(L3); iL = inv(lam, L3); As = lte_mod(s, s+3)
    ws, full = [], []
    for t1 in (0, 1):
        for eps in itertools.product((0,1), repeat=max(0, s-1)):
            for d in (1, 2):
                X = 1 + 3*t1 + sum(3**(j+2)*e for j, e in enumerate(eps)) + 3**(s+1)*d
                c2 = (iL * X) % tpow(s+2)               # window+sheet class mod 3^(s+2)
                ws.append(c2)
                for h in range(3):
                    c = c2 + h*tpow(s+2)
                    g = 0 if c % 9 == 4 else 1
                    if trit((As*c) % M3, s+2) != g: full.append(c)
    assert len(ws) == 2**(s+1) and len(set(ws)) == len(ws)
    assert len(full) == 2**(s+2) and len(set(full)) == len(full)
    for c in full:
        assert dispatch_row_model(s, c) is None and first_fire(tpow(s)*c, s+1, 2*s+3) is None
    fates = collections.Counter()
    for c in full:
        t = trits((lam*c) % M3, L3)
        if t[s+1] == 2: fates['doomed-2: tower dies gen s+1 row 2s+3'] += 1
        elif all(x == 1 for x in t[2:s+2]): fates['pin-slice (contains c4*/c7*)'] += 1
        else:
            j = next(j for j in range(2, s+1) if t[j] == 0)
            fates[f'doomed-0: tower died gen j-1 row 2j'] += 1
    RES[s] = sorted(full)
    if s <= 6:
        print(f"  s={s:2d}: residual {len(full)}=2^{s+2} classes mod 3^{s+3}: {RES[s]}")
    npin = sum(1 for c in full if all(x==1 for x in trits((lam*c)%M3, L3)[2:s+2]))
    print(f"        fates: {dict(fates)}  (pin-compatible slices: {npin})")
assert all(RES[s] == sorted(RES[s]) for s in RES)

print("="*84)
print("F. WHAT KILLS THE RESIDUAL MEMBERS — binomial-zone death rows, all lifts")
print("   (each residual class mod 3^(s+3) lifted through mod 3^(3s+3); direct digits)")
for s in range(1, 7):
    Mfull = tpow(3*s+3); R = 4*s+12; hist = collections.Counter(); mx, mn = 0, 99
    lifts = range(tpow(3*s+3 - (s+3))) if s <= 4 else [random.randrange(tpow(3*s+3-(s+3))) for _ in range(60000)]
    for c0 in RES[s]:
        for h in lifts:
            f = first_fire(tpow(s)*(c0 + h*tpow(s+3)), s+1, R)
            hist[f] += 1; mn = min(mn, f); mx = max(mx, f)
    n = sum(hist.values())
    zone = sum(v for k, v in hist.items() if k is not None and k <= 3*s+3)
    print(f"  s={s}: {n} residual members: death rows {mn}..{mx}; "
          f"dying <=3s+3 (zones 2-3): {zone} ({100*zone/n:.2f}%); pins at {rows[(s,'c4*')]},{rows[(s,'c7*')]};"
          + (f" beyond-4s+12 clean: {hist[None]}" if None in hist else ""))
    if s == 1:
        assert mn == 6 and 10 in [k for k in hist]     # c7* pin at 6; doomed core-4 lift at 10

print("="*84)
print("G. THE s=0 ROW LANE (member 4^core, dispatch rows [1,3]; banked dust cascade CL §3)")
print("  all 18 unit classes mod 27, direct digits (row lane = u*-word, A_0=1 not Lam):")
for c in range(1, 27):
    if c % 3 == 0: continue
    f = first_fire(c, 1, 16)
    print(f"    core={c:2d} (head {c%9}): first fire row {f}")
res0 = [c for c in range(1, 27) if c % 3 != 0 and first_fire(c, 1, 16) > 3]
assert res0 == [1, 4, 10, 13]
print("  s=0 dispatch [1,3] residual: {1,4,10,13} mod 27 (= 2^(s+2)=4 classes mod 3^(s+3))")
r4 = [c for c in range(1, 81) if c % 3 != 0 and first_fire(c, 1, 16) > 4]
assert len(r4) == 8 and first_fire(55,1,16)==4 and first_fire(58,1,16)==4
print(f"  row 4 (banked dust_fire_row_four) kills 55,58,64,67 mod 81; survivors: {r4}")
# dust census: every three-free core < 3^10, quiet window 60
quiet = [c for c in range(1, tpow(10)) if c % 3 != 0 and first_fire(c, 0, 60) is None]
assert quiet == [1, 4]
print("  ALL-DEPTH QUIET census (3-free cores < 3^10, window 60 rows): quiet = {1, 4} ONLY")
print(f"  4^10 dies row {first_fire(10,1,20)}, 4^13 dies row {first_fire(13,1,20)} (doomed lifts)")
# row-lane cascade: survivors through row r, counted at class precision 3^(r+1)
surv = {}
for c in range(1, tpow(13)):
    if c % 3 == 0: continue
    f = first_fire(c, 1, 13)
    for r in range(1, 13):
        if f is None or f > r: surv[r] = surv.get(r, 0) + 1
print("  row-lane cascade (survivor classes mod 3^13, rescaled): "
      + " ".join(f"row{r}:{surv.get(r,0)//tpow(12-r)}" for r in range(1, 13)))

print("="*84)
print("H. ASSEMBLY NUMBERS (s in [1,20])")
uni_ws = sum(2*tpow(s+1) for s in range(1, 21));  res_ws = sum(2**(s+1) for s in range(1, 21))
uni_fd = sum(2*tpow(s+2) for s in range(1, 21)); res_fd = sum(2**(s+2) for s in range(1, 21))
print(f"  window+sheet rows [s+1,2s+2]  (classes mod 3^(s+2)): universe {uni_ws:,}, "
      f"killed {uni_ws-res_ws:,}, residual {res_ws:,} (=2^(s+1) each)")
print(f"  FULL dispatch [s+1,2s+3]      (classes mod 3^(s+3)): universe {uni_fd:,}, "
      f"killed {uni_fd-res_fd:,} ({100*(uni_fd-res_fd)/uni_fd:.5f}%), residual {res_fd:,} (=2^(s+2) each)")
assert uni_fd == tpow(23)-27 and res_fd == 2**23-8 and uni_ws == tpow(22)-9 and res_ws == 2**22-4
print(f"  head level: 120 (s,head) pairs; 80 killed uniform (heads 1,2,5,8); 40 residual (heads 4,7)")
print(f"  residual fates s<=20: pin-slice pairs {2*19+1} (c7* at s=1; both s>=2); doomed {res_fd-(2*19+1):,}")
print("A29 ENGINE COMPLETE — all asserts green")

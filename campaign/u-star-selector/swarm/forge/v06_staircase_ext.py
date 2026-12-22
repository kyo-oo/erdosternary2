#!/usr/bin/env python3
# V06 (Wave V quick seat, A29 compact relaunch) — extend A07's two omega-residual laws:
#   (1) pinned-class parity staircase f(s) = 3s+2+(s mod 2), cores ≡ 58/43 mod 243
#       (A07/a07_audit2.py: s=1..17) -> s=1..28, law checked s>=3
#   (2) the two doomed lifts of the all-gen-s survivor pair die at generation s+1,
#       window row 2s+3 (A07/a07_audit.py P5: s<=10, enumerated) -> s=1..28, closed form.
# Conventions copied verbatim from a07_audit.py / a07_audit2.py (Lam=lteCoeff stable,
# row p = 3-adic digit position p of 4^(3^s*core), fire = digit 2).
def tpow(n): return 3**n
def lte_coeff(a, L):
    M = tpow(a+1+L); v = (pow(4, tpow(a), M)-1) % M
    return (v // tpow(a+1)) % tpow(L)
def Lam(L): return lte_coeff(L-1, L)
def Lam_series(L):
    # independent derivation (A07 F0): Lambda = log(4)/3 = sum (-1)^(n+1) 3^(n-1)/n
    M = tpow(L); t = 0
    for n in range(1, 2*L+30):
        m, v = n, 0
        while m % 3 == 0: m //= 3; v += 1
        e = n-1-v
        if e < L:
            term = (tpow(e) % M) * pow(m, -1, M) % M
            t = (t - term if n % 2 == 0 else t + term) % M
    return t
def trit(x, j): return (x % tpow(j+1)) // tpow(j)
def digit3(x, p): return (x % tpow(p+1)) // tpow(p)
def inv(a, L): return pow(a % tpow(L), -1, tpow(L))

# ---------- anchors (A07.md receipts) ----------
banked = [7,16,16,178,664,664,2851,2851,42217,101266]          # Lam mod 3^L, L=2..11
assert [Lam(L) for L in range(2, 12)] == banked, "Lam banked mismatch"
assert all(Lam(L) == Lam_series(L) for L in list(range(2, 13))+[30]), "Lam dual-derivation mismatch"
assert 2*Lam(5) % 243 == 113                                    # Bezout pin modulus
L5 = 5; M5 = tpow(L5); lam5 = Lam(5); i25 = inv(2*lam5 % M5, L5)
assert (-7*i25) % M5 == 58 and (-1*i25) % M5 == 43              # pins mod 243
assert pow(4, 174, 729) == 496 and digit3(496, 5) == 2           # banked kernels
assert pow(4, 129, 2187) == 1495 and digit3(1495, 6) == 2
print("ANCHORS OK: Lam banked L=2..11; series==lteCoeff (L<=13,30); 2Lam=113 (mod 243);",
      "pins 58/43; kernels 496/1495 rows 5/6")

SMAX = 28   # task asks 25; margin to 28

# ---------- I. pinned-class death-row staircase, s=1..28 (L=4s+12, rows<=5s+12 exact) ----------
print("\nI. STAIRCASE f(s) = first digit-2 row of 4^(3^s*core*), L=4s+12 (A07 protocol)")
res = {}
for s in range(1, SMAX+1):
    L = 4*s+12; M = tpow(L); lam = Lam(L); i2 = inv(2*lam % M, L)
    for nm, num in (("c4*", -7), ("c7*", -1)):
        cstar = (num*i2) % M; K = tpow(s)*cstar
        N = pow(4, K, tpow(5*s+13))
        f = next((p for p in range(s+1, 5*s+12) if digit3(N, p) == 2), None)
        assert f is not None, (s, nm)
        res[(s, nm)] = f
A07_TAB = {"c4*": [5,10,12,14,18,20,24,26,30,32,36,38,42,44,48,50,54],
           "c7*": [6, 8,12,14,18,20,24,26,30,32,36,38,42,44,48,50,54]}  # A07.md s=1..17
reg = all(res[(s, nm)] == A07_TAB[nm][s-1] for s in range(1, 18) for nm in ("c4*", "c7*"))
law_bad = [(s, nm, res[(s, nm)]) for s in range(3, SMAX+1) for nm in ("c4*", "c7*")
           if res[(s, nm)] != 3*s+2+(s % 2)]
for s in range(1, SMAX+1):
    pred = 3*s+2+(s % 2)
    tag = "LAW-OK" if s >= 3 and res[(s, "c4*")] == pred == res[(s, "c7*")] else \
          ("(s<3, outside law)" if s < 3 else "***MISMATCH***")
    print(f"  s={s:2d}: c4*={res[(s,'c4*')]:<3d} c7*={res[(s,'c7*')]:<3d} "
          f"pred(3s+2+(s mod 2))={pred:<3d} ratio={res[(s,'c4*')]/s:.3f}  {tag}")
print(f"  regression vs A07 table s=1..17: {reg}")
print(f"  law 3s+2+(s mod 2), s=3..{SMAX}: {'HOLDS EXACTLY (both classes)' if not law_bad else 'FAILURES: '+str(law_bad)}")

# precision robustness: L=4s+12 vs 4s+20 vs minimal L=2s+8 at s=17,20,25,28
print("  robustness (L=4s+12 vs 4s+20 vs 2s+8), s=17,20,25,28:")
for s in (17, 20, 25, 28):
    out = []
    for L in (4*s+12, 4*s+20, 2*s+8):
        M = tpow(L); lam = Lam(L); i2 = inv(2*lam % M, L)
        r = []
        for num in (-7, -1):
            K = tpow(s)*((num*i2) % M)
            N = pow(4, K, tpow(min(5*s+12, L+s)+1))
            r.append(next(p for p in range(s+1, min(5*s+12, L+s)+1) if digit3(N, p) == 2))
        out.append(tuple(r))
    print(f"    s={s}: {out[0]} / {out[1]} / {out[2]}  -> {'IDENTICAL' if len(set(out))==1 else '***DIVERGENT***'}")

# ---------- II. doomed lifts die at generation s+1, window row 2s+3 ----------
print("\nII. DOOMED LIFTS: core_d = pin + 3^(s+1)*Lam^-1 (mod 3^(s+2)) [trits 1..s = pin's, trit_(s+1)=2]")
print("   check per s: (a) survives gens 1..s (rows g+1..2g+2 of 4^(3^g*c) clean, g<=s, direct digits)")
print("                (b) dies at gen s+1: FIRST digit-2 row of 4^(3^(s+1)*c) is exactly 2s+3")
# anchor: closed form == A07's enumerated doomed sets, s<=8 (also re-proves |SURV|=4)
anch = []
for s in range(1, 9):
    L = s+2; M = tpow(L); lam = Lam(L)
    WSS = [c for c in range(1, M, 3) if all(trit(lam*c, j) in (0, 1) for j in range(1, s+1))
           and trit(lam*c, s+1) in (1, 2)]
    SURV = [c for c in WSS if all(trit(lam*c, j) == 1 for j in range(2, s+1))
            and trit(lam*c, 1) in (0, 1)]
    enum = sorted(c for c in SURV if trit(lam*c, s+1) == 2)
    il = inv(lam % M, L); i2 = inv(2*lam % M, L)
    cf = sorted(((num*i2) % M + tpow(s+1)*il) % M for num in (-7, -1))
    anch.append(len(SURV) == 4 and enum == cf)
print(f"  anchor vs A07-P5 enumeration s=1..8 (|SURV|=4, doomed sets match closed form): {all(anch)}")
bad = []
for s in range(1, SMAX+1):
    L = s+2; M = tpow(L); lam = Lam(L); il = inv(lam % M, L); i2 = inv(2*lam % M, L)
    doomed = [((num*i2) % M + tpow(s+1)*il) % M for num in (-7, -1)]
    struct = all(trit(lam*c, s+1) == 2 and trit(lam*c, 1) in (0, 1)
                 and all(trit(lam*c, j) == 1 for j in range(2, s+1)) for c in doomed)
    surv = all(digit3(pow(4, tpow(g)*c, tpow(2*g+3)), p) != 2
               for c in doomed for g in range(1, s+1) for p in range(g+1, 2*g+3))
    fire = all(next((p for p in range(1, 2*s+4)
                     if digit3(pow(4, tpow(s+1)*c, tpow(2*s+4)), p) == 2), None) == 2*s+3
               for c in doomed)
    if not (struct and surv and fire):
        bad.append((s, struct, surv, fire))
    if s in (1, 2, 3, 10, 17, 20, 25, 28):
        print(f"  s={s:2d}: struct={struct} survives-1..{s}={surv} first-fire(gen {s+1})=row {2*s+3}={fire}")
print(f"  DOOMED-LIFT LAW s=1..{SMAX}: {'HOLDS (2 lifts/level, all die at gen s+1 row 2s+3)' if not bad else 'FAILURES: '+str(bad)}")
print("\nV06 VERDICT:", "STAIRCASE + DOOMED LAW BOTH EXTENDED AND EXACT" if (reg and not law_bad and not bad and all(anch)) else "***PROBLEM***")

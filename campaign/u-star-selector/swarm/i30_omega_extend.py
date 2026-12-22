#!/usr/bin/env python3
# I30 — EXTEND THE UNCONDITIONAL OMEGA CUT FAMILY
# Banked: omega_cut_certificate kills core%3=2 at row s+1 (K=3^s*core, s>=1).
# This engine: the FULL dispatch table for the survivors (core=1 mod 3) via the
# LINEAR observer Lambda = lim_s lteCoeff s in Z_3  (Lambda_L = lteCoeff(L-1) mod 3^L).
#
# omega_observed_digit : digit3(4^(3^s*core))(s+k) = trit_{k-1}(lteCoeff s * core), 1<=k<=s+1
# omega_lteCoeff_stable: lteCoeff a mod 3^L const for a >= L-1  =>  position-j read is
#                        s-INDEPENDENT (j <= s):  trit_j(Lambda * core).
# omega_sheet_digit    : digit3(4^(3^s*core))(2s+2) = trit_{s+1}(lteCoeff s * core)   [core=1 mod 3]

import sys
from math import gcd

def tpow(n): return 3**n

# ---- lteCoeff a mod 3^L :  lteCoeff a = (4^(3^a)-1)/3^(a+1); need 4^(3^a) mod 3^(a+1+L)
def lte_mod(a, L):
    M = tpow(a + 1 + L)
    v = (pow(4, tpow(a), M) - 1) % M
    assert v % tpow(a + 1) == 0
    return (v // tpow(a + 1)) % tpow(L)

# ---- Lambda mod 3^L (stable value at level L)
def Lam(L): return lte_mod(L - 1, L)

def trits(x, L):  # trits 0..L-1 of x mod 3^L (little-endian)
    t = []
    for _ in range(L):
        t.append(x % 3); x //= 3
    return t

def digit3(x, p):  # digit p of integer x (row p)
    return (x % tpow(p + 1)) // tpow(p)

def inv(a, L):
    M = tpow(L); a %= M
    assert gcd(a, 3) == 1
    return pow(a, -1, M)

print("=== Lambda stable values (Lambda_L = lteCoeff(L-1) mod 3^L) ===")
for L in range(2, 13):
    vals = set(lte_mod(a, L) for a in range(L - 1, L + 4))   # stability check
    assert len(vals) == 1, (L, vals)
    print(f"  L={L:2d}  mod 3^{L} = {Lam(L)}   trits(low->hi): {trits(Lam(L), L)}")

# sanity vs banked: %9=7, %27=16, %81=16, %243=178, %729=664, %2187=664
assert (Lam(2), Lam(3), Lam(4), Lam(5), Lam(6), Lam(7)) == (7, 16, 16, 178, 664, 664)
print("  banked stable values reproduced: 7,16,16,178,664,664  OK")

# ---- 1. TOWER DISPATCH: position j read = trit_j(Lambda*core); fire iff trit==2.
#      window of generation s covers positions 0..s  (rows s+1..2s+1)
print("\n=== firing classes per position j (core mod 3^(j+1), core=1 mod 3) ===")
for j in range(0, 7):
    L = j + 1; M = tpow(L); lam = Lam(L)
    fire, surv = [], []
    for c in range(M):
        if c % 3 != 1: continue
        t = (lam * c) % M // tpow(j)
        (fire if t == 2 else surv).append(c)
    print(f"  position j={j} (row s+{j+1}, any s>={j}): fire {len(fire)}/{2*M//3} classes"
          + (f"  e.g. {sorted(fire)[:8]}" if fire else "  NONE — all survive"))
    if j == 1: print(f"    head split mod 9: head 1 fires at j=1 -> row s+2 (heads 4,7 survive)")

# ---- 2. WINDOW-SURVIVOR SETS S_L (core=1 mod 3, all trits 0..L-1 of Lambda*core in {0,1})
print("\n=== window-survivor sets S_L (survive rows s+1..2s+1 at every generation) ===")
S = {}
for L in range(2, 9):
    M = tpow(L); lam = Lam(L)
    S[L] = [c for c in range(M) if c % 3 == 1 and all(t in (0, 1) for t in trits((lam * c) % M, L))]
    print(f"  L={L} (mod 3^{L}={M}): |S_L| = {len(S[L])} = 2^{L-1}?" +
          f"   S = {sorted(S[L])[:16]}{'...' if len(S[L])>16 else ''}")
    assert len(S[L]) == 2**(L-1)

# nesting check
for L in range(2, 8):
    assert all((c % tpow(L)) in S[L] for c in S[L + 1])
print("  nesting S_{L+1} -> S_L verified (inverse limit = 3-adic Cantor core set)")

# ---- 3. SHEET ROW 2s+2: digit = trit_{s+1}(lteCoeff s * core);  CLAIM: = (trit_{s+1}(Lam*core)-1)%3
#      => sheet FIRES iff trit_{s+1}(Lambda*core) == 0.
print("\n=== sheet row 2s+2 check (s=1..5, all core=1 mod 3 mod 3^(s+2)) ===")
ok = True
for s in range(1, 6):
    L2 = s + 2; M = tpow(L2); lam = Lam(L2)
    for c in range(M):
        if c % 3 != 1: continue
        # banked form
        d_banked = (lte_mod(s, L2) * c) % M // tpow(s + 1)
        # claimed Lambda form
        d_lam = (trits((lam * c) % M, L2)[s + 1] - 1) % 3
        # ground truth
        K = tpow(s) * c
        d_true = digit3(pow(4, K, tpow(2 * s + 3)), 2 * s + 2)
        if not (d_banked == d_lam == d_true):
            ok = False; print(f"  MISMATCH s={s} core={c}: {d_banked},{d_lam},{d_true}")
print("  sheet digit == (trit_{s+1}(Lam*core) - 1) % 3 == ground truth for s=1..5:", ok)
print("  => sheet row 2s+2 FIRES iff trit_{s+1}(Lambda*core) = 0")

# ---- 4. WINDOW+SHEET survivor sets per generation s: trits 1..s in {0,1}, trit_{s+1} in {1,2}
print("\n=== per-generation window+sheet survivors (K=3^s*core survives rows s+1..2s+2) ===")
WS = {}
for s in range(1, 7):
    L2 = s + 2; M = tpow(L2); lam = Lam(L2)
    ws = []
    for c in range(M):
        if c % 3 != 1: continue
        t = trits((lam * c) % M, L2)
        if all(x in (0, 1) for x in t[1:s + 1]) and t[s + 1] in (1, 2):
            ws.append(c)
    WS[s] = ws
    print(f"  s={s}: {len(ws)} = 2^{s+1} classes mod 3^{s+2}={M}")
    assert len(ws) == 2**(s + 1)
print(f"  ** s=2 (K=9*core): {len(WS[2])} classes mod 81  -> the '<=9 mod 81' target HIT **")
print(f"     S82 = {sorted(WS[2])}")

# ---- 5. THE TWO-POINT COLLAPSE: all-generation (window+sheet) survivor needs
#      trit_j = 1 for all j>=2, trit_1 in {0,1}  =>  Lambda*core in {-7/2, -1/2} (3-adic)
#      (X = 1 + 3*t1 + sum_{j>=2} 3^j = 1 + 3*t1 - 9/2, t1 in {0,1})
print("\n=== two-point collapse: core* = -7/(2*Lambda), -1/(2*Lambda) ===")
for L in range(2, 11):
    lam = Lam(L); M = tpow(L); i2 = inv((2 * lam) % M, L)
    c4 = (-7 * i2) % M; c7 = (-1 * i2) % M
    # verify: window+sheet clean at every generation s <= L-2 for core=c4,c7 mod 3^(s+2)
    good = True
    for s in range(1, L - 1):
        for c in (c4, c7):
            t = trits((lam * c) % tpow(s + 2), s + 2)
            if not (all(x in (0, 1) for x in t[1:s + 1]) and t[s + 1] in (1, 2)): good = False
    print(f"  L={L}: core4* = {c4} (mod 3^{L}, head {c4%9}), core7* = {c7} (head {c7%9})"
          + ("" if good else "  <-- window+sheet NOT clean?!"))
    assert good

# ---- 6. FULL DIGIT SWEEP for the two Mahler classes + survivors: where do they die?
#      rows s+1 .. 2s+6 of 4^(3^s*core), core = core4*, core7* mod 3^(s+4)
print("\n=== where do the Mahler-class members die? (rows s+1..2s+6, s=1..5) ===")
for s in range(1, 6):
    L4 = s + 4; M = tpow(L4); lam = Lam(L4); i = inv(lam, L4)
    for name, cstar in (("core*(-7/2L)", (-7 * inv((2*lam)%M, L)) % M), ("core*(-1/2L)", (-1 * inv((2*lam)%M, L)) % M)):
        K = tpow(s) * cstar
        N = pow(4, K, tpow(2 * s + 8))
        digs = [digit3(N, p) for p in range(s + 1, 2 * s + 7)]
        fired = [s + 1 + q for q, d in enumerate(digs) if d == 2]
        print(f"  s={s} core={cstar} (mod 3^{L4}) rows {s+1}..{2*s+6}: {digs}"
              + (f"  FIRE at row {fired}" if fired else "  all clean (deep residual)"))

# ---- 7. second sheet + deeper: survivor dispatch at generation s (all classes mod 3^(s+3))
#      for each window+sheet survivor class: does row 2s+3 (2nd sheet) fire? row 2s+4?
print("\n=== survivor dispatch: window+sheet survivors -> rows 2s+3, 2s+4, 2s+5 ===")
for s in range(1, 5):
    L3 = s + 3; M3 = tpow(L3)
    surv2 = [c for c in WS[s] ]  # classes mod 3^(s+2)
    cnt = {2*s+3: 0, 2*s+4: 0, 2*s+5: 0, 0: 0}
    for c2 in surv2:
        for hi in range(3):  # lift mod 3^(s+3)
            c = c2 + hi * tpow(s + 2)
            K = tpow(s) * c
            N = pow(4, K, tpow(2 * s + 6))
            row = 0
            for p in (2*s+3, 2*s+4, 2*s+5):
                if digit3(N, p) == 2: row = p; break
            cnt[row if row else 0] += 1
    tot = 3 * len(surv2)
    print(f"  s={s}: of {tot} lifts mod 3^{s+3}: row 2s+3 kills {cnt[2*s+3]},"
          f" 2s+4 kills {cnt[2*s+4]}, 2s+5 kills {cnt[2*s+5]}, survive: {cnt[0]}")

# ---- 8. exhaustive ground-truth sweep: EVERY K = 3^s*core, s=1..4, all core=1 mod 3
#      mod 3^(s+3): first firing row in s+1..2s+5 (direct 4^K computation)
print("\n=== exhaustive ground truth: first firing row, all cores mod 3^(s+3), s=1..3 ===")
import collections
for s in range(1, 4):
    M = tpow(s + 3); R = 2 * s + 6
    hist = collections.Counter(); survivors = []
    for c in range(M):
        if c % 3 != 1: continue
        N = pow(4, tpow(s) * c, tpow(R))
        f = next((p for p in range(s + 1, R) if digit3(N, p) == 2), None)
        if f is None: survivors.append(c)
        hist[f if f is not None else 'clean'] += 1
    print(f"  s={s}: cores mod 3^{s+3} (={2*M//3} classes) first-fire histogram {dict(hist)}")
    print(f"        survivors through row {R-1}: {survivors}")

# ---- 9. verify the Lambda-linear window prediction vs ground truth, mass check
print("\n=== mass check: window+sheet prediction == ground truth (s=1..4) ===")
bad = 0
for s in range(1, 5):
    L = s + 2; M = tpow(L); lam = Lam(L)
    for c in range(M):
        if c % 3 != 1: continue
        t = trits((lam * c) % M, L)
        pred_surv = all(x in (0,1) for x in t[1:s+1]) and t[s+1] in (1,2)
        N = pow(4, tpow(s) * c, tpow(2*s+3))
        true_surv = all(digit3(N, p) != 2 for p in range(s+1, 2*s+3))
        if pred_surv != true_surv: bad += 1
print(f"  mismatches: {bad} (must be 0)")

# ---- 10. the two 3-adic points vs PT survivor7 (shadow exponent classes mod 2187)
print("\n=== cross-check: are the two Mahler cores' heads/tails PT-survivor-like? ===")
# exponent m = 3^s*core for core = c4* mod 3^L; m mod 2187 for small s
L = 7; lam = Lam(L); i2 = inv((2*lam)%tpow(L), L)
for nm, cs in (("c4*", (-7*i2)%tpow(L)), ("c7*", (-1*i2)%tpow(L))):
    print(f"  {nm} mod 3^7 = {cs}  (trits hi->lo: {trits(cs,L)[::-1]})")
    for s in (1,2,3):
        m = (tpow(s)*cs) % tpow(7)
        print(f"     m = 3^{s}*{nm} mod 2187 = {m}")

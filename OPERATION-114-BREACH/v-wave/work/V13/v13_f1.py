# v13_f1.py — SEAT V13: the sigma=1 (F1) descent variant.
# F1 face of v: X = 4^(3v+1) = 4·(4^v)^3; chart (1, s, w), a = v3(v), w 3-free, s = a+1:
#   X = 4 + 3^{s+1} T, T = 4·w·u*·E_s(w); X-rows 0,1 = (1,1); rows 2..s = 0;
#   X-row s+1+i = T-row i; T-rows 0..s = rows 0..s of L := 4·w·u* (Theorem I, anchor 1);
#   T-row s+1 = (L_{s+1} + 2) mod 3 (Theorem II, anchor 1: d_0(B) = 4·(wu*)²·2^-1 ≡ 2).
# Stratification identical in form (K1..K4 with L = 4wu*).
#
# (F0) F1 EXCLUSION: v ≡ 2 (mod 3) => 3v+1 ≡ 7 (mod 9) => 4^(3v+1) ≡ 4^7 ≡ 22 = 211_3
#      (mod 27): dead at row 2. All 9 classes mod 27 + ord_27(4) = 9 + census level 1 = {0,1}.
# (F1) F1 CENSUS t <= 12: |F1_t| = 2^t; ladder structural check on every member
#      (window = 4·w·u*).
# (F2) COMPLETE CLASS SCANS s = 1..8: exponent 1 + 3^s·w quiet mod 3^(2s+2) <=> 4wu*
#      rows 0..s clean; counts 2^s; II-row battery s = 1..5 (all classes).
# (F3) F1 STRATIFICATION census v = 2..20000 (+ exceptions v ∈ {0,1} quiet).
# (F4) w = 1 and w = 4 chains (socket kills at anchor 1); F1-RDI <=> L1-EXCL receipts.
import sys, time
from collections import Counter
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V11')
from v3common import *

T0 = time.time()
def el(): return f"[{time.time()-T0:7.1f}s]"
PASS = [0]; FAIL = [0]
def chk(name, cond, detail=""):
    if cond: PASS[0] += 1
    else: FAIL[0] += 1; print(f"  FAIL {name} {detail}")
    return cond

# ---------------- F0: the v ≡ 2 mod 3 exclusion ----------------
chk("F0 ord_27(4) = 9 (period of 4 mod 27)", 
    pow(4, 9, 27) == 1 and all(pow(4, k, 27) != 1 for k in range(1, 9)))
for v in range(0, 27):
    if v % 3 != 2: continue
    X = pow(4, 3 * v + 1, 27)
    chk(f"F0 exclusion v={v} (mod 27): X = 22 = 211_3", X == 22, str(X))
lev1 = [v for v in range(3)
        if all(d in (0, 1) for d in digs(pow(4, 3 * v + 1, 27), 3))]
chk("F0 census level 1 = {0,1}", lev1 == [0, 1], str(lev1))
print(el(), f"F0 exclusion done, fails={FAIL[0]}")

# ---------------- F1: census t <= 12 ----------------
cens = face_census(1, 12)
print(el(), f"F1 census sizes t=1..12: {[len(cens[t]) for t in range(1, 13)]}")
for t in range(1, 13):
    chk(f"F1 |F1_{t}| = 2^{t}", len(cens[t]) == 2 ** t, f"{len(cens[t])} vs {2**t}")
nF1 = 0
for t in range(1, 13):
    for v in cens[t]:
        if v == 0:
            # exception: exponent 1, X = 4 = 11_3: anchor only, no window rows visible
            X = pow(4, 1, 27)
            chk("F1 v=0 exception X=4 quiet mod 27", X == 4)
            nF1 += 1
            continue
        a = v3i(v); w = v // 3 ** a; s = a + 1
        P = t + 1                          # rows 0..t+1 verified by census convention
        X = pow(4, 3 * v + 1, 3 ** (P + 1))
        Xd = [(X // 3 ** p) % 3 for p in range(P + 1)]
        Ld = Ldig(4, w, s + 2)
        imax = min(s, t + 1 - (s + 1))     # visible window rows
        ok = Xd[0] == 1 and Xd[1] == 1 and all(Xd[p] == 0 for p in range(2, min(s, P) + 1))
        if imax >= 0:
            ok = ok and all(Xd[s + 1 + i] == Ld[i] for i in range(imax + 1))
        chk(f"F1 ladder v={v} t={t}", ok, f"{Xd} L={Ld} s={s}")
        nF1 += 1
print(el(), f"F1 ladder structural checks: {nF1}, fails={FAIL[0]}")

# ---------------- F2: complete class scans + II-row battery ----------------
nF2 = 0
for s in range(1, 9):
    m = 3 ** (s + 1)
    uW = U(s + 1)
    tree = 0; win = 0
    for w in range(1, m):
        if w % 3 == 0: continue
        E = 1 + 3 ** s * w
        X = pow(4, E, 3 ** (2 * s + 3))
        member = all(d in (0, 1) for d in digs(X, 2 * s + 2))
        L = 4 * w % m * uW % m
        clean = all(d in (0, 1) for d in digs(L, s + 1))
        chk(f"F2 s={s} w={w} membership<=>window", member == clean,
            f"tree={member} win={clean}")
        tree += member; win += clean
        nF2 += 1
    chk(f"F2 s={s} counts: tree=window=2^{s}", tree == win == 2 ** s,
        f"{tree} vs {win} vs {2**s}")
    print(el(), f"  F2 s={s}: members={tree}=2^{s}, cumulative {nF2} checks, fails={FAIL[0]}")
for s in range(1, 6):
    m = 3 ** (s + 2)
    uW = U(s + 2)
    for w in range(1, m):
        if w % 3 == 0: continue
        E = 1 + 3 ** s * w
        X = pow(4, E, 3 ** (2 * s + 3))
        dII = (X // 3 ** (2 * s + 2)) % 3
        Ld = digs(4 * w % m * uW % m, s + 2)
        chk(f"F2 II-row s={s} w={w}", dII == (Ld[s + 1] + 2) % 3,
            f"{dII} vs {(Ld[s+1]+2)%3}")
        nF2 += 1
print(el(), f"F2 complete: {nF2} class checks, fails={FAIL[0]}")

# ---------------- F3: F1 stratification census ----------------
chk("F3 exception v=0: 4^(3·0+1) = 4 quiet", quiet_int(4))
chk("F3 exception v=1: 4^4 = 256 quiet", quiet_int(4 ** 4))
cases = Counter(); cake = Counter(); cake_max = (0, None)
for v in range(2, 20001):
    st = strat(v, 1)
    cases[st['case']] += 1
    act = first2_pow4(3 * v + 1)
    if st['case'] in ('K1', 'K3'):
        chk(f"F3 pred v={v} {st['case']}", act == st['pred'], f"{st} act={act}")
    else:
        chk(f"F3 cake v={v} {st['case']}", act is not None and act >= 2 * st['s'] + 3,
            f"{st} act={act}")
        d = act - (2 * st['s'] + 2)
        cake[d] += 1
        if d > cake_max[0]: cake_max = (d, v)
chk("F3 census all resolved", cases['UNRES'] == 0)
print(el(), f"F3 census v=2..20000: cases={dict(cases)}, deepest cake excess={cake_max}, "
            f"fails={FAIL[0]}")
print(f"  cake depth histogram: {dict(sorted(cake.items()))}")

# ---------------- F4: anchor chains w = 1, w = 4 ----------------
for w, note in ((1, "repunit/exception family"), (4, "anchor-4 family")):
    print(f"  chain w={w} ({note}): v = 3^a, exponent 3v+1 = 3^(a+1)·w + 1")
    for a in range(0, 7):
        v = 3 ** a * w
        if v == 0: continue
        st = strat(v, 1)
        act = first2_pow4(3 * v + 1)
        print(f"    a={a} v={v} s={st['s']} D(4wu*)={st['D']} case={st['case']} "
              f"pred={st['pred']} actual first2={act}")
        if st['case'] in ('K1', 'K3'):
            chk(f"F4 chain w={w} a={a} prediction", act == st['pred'])
        elif v not in (0, 1):
            chk(f"F4 chain w={w} a={a} cake/loud", act is None or act >= 2 * st['s'] + 3)
chk("F4 w=1 a=0 (v=1): X = 256 QUIET (the F1 exception)", first2_pow4(4) is None)
chk("F4 D(4·u*) = 3", D_lin(4) == 3, str(D_lin(4)))
chk("F4 w=1 a=2 (v=9, X=4^28): window kill at row 7", first2_pow4(28) == 7,
    str(first2_pow4(28)))
chk("F4 w=1 a=3 (v=27, X=4^82): window kill at row 8", first2_pow4(82) == 8,
    str(first2_pow4(82)))
print(el(), f"F4 chains done, fails={FAIL[0]}")

print("=" * 60)
print(f"V13 TOTAL: {PASS[0]} pass, {FAIL[0]} fail")

#!/usr/bin/env python3
# A09 — WAVE A ADVERSARIAL AUDIT of the REPAIRED QUIET LAWS (I24's repairs of I08).
# (1) S9/S8a counterexamples + repaired forms   (2) mod-9 second route
# (3) x4 mirror tile map on 1e5 random clean words   (4) Fibonacci subtree k<=19
# (5) least-shadow fire-interval pincer, m = 5..5000 (+ synthetic candidates)
import random, time
T0 = time.time()
def el(): return "%6.1fs" % (time.time() - T0)
FAILS = []
def check(name, cond, info=""):
    if not cond:
        FAILS.append((name, info)); print("  !! FAIL:", name, info)
    return cond

# ---------- core definitions, mirroring the Lean statements exactly ----------
def digit3(x, p): return (x // 3**p) % 3
def digits3(x):
    if x == 0: return [0]
    ds = []
    while x:
        x, r = divmod(x, 3); ds.append(r)
    return ds
def quiet(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True
def noadj_ds(ds): return all(not (ds[i] == 1 and ds[i+1] == 1) for i in range(len(ds)-1))
def noadj(x): return noadj_ds(digits3(x))
def states_direct(x):                      # passState X p = (X / 3^p) % 4, p = 0..roof
    sts = []; q = x
    while q: sts.append(q % 4); q //= 3
    return sts or [0]
def states_S1(ds):                         # S1 recurrence (roof-down)
    st = 0; out = [0]*len(ds)
    for p in range(len(ds)-1, -1, -1):
        st = (3*st + ds[p]) % 4; out[p] = st
    return out
def accepted(x): return max(states_direct(x)) <= 1   # passAccepted
def word_val(ds): return sum(d*3**p for p, d in enumerate(ds))
def first_pair(ds):
    for p in range(len(ds)-1):
        if ds[p] == 1 and ds[p+1] == 1: return p
    return None
FIB = [1, 1]
for _ in range(30): FIB.append(FIB[-1] + FIB[-2])   # FIB[n] = F_{n+1} (F_1=F_2=1)

# ---------- chunked utilities for the 4^m scan (base 3^8) ----------
BB = 3**8
QUIET8 = [True]*BB; NOADJ8 = [True]*BB; LOW1 = [False]*BB; HIGH1 = [False]*BB
for r in range(BB):
    ds = [(r // 3**p) % 3 for p in range(8)]
    QUIET8[r] = all(d != 2 for d in ds)
    NOADJ8[r] = all(not (ds[i] == 1 and ds[i+1] == 1) for i in range(7))
    LOW1[r] = ds[0] == 1; HIGH1[r] = ds[7] == 1
TABL = [[None]*4 for _ in range(BB)]       # TABL[r][s] = (state after 8 trits roof-down, live?)
for r in range(BB):
    ds = [(r // 3**p) % 3 for p in range(8)]
    for s in range(4):
        st = s; live = True
        for p in range(7, -1, -1):
            st = (3*st + ds[p]) % 4
            if st > 1: live = False
        TABL[r][s] = (st, live)

print("="*78); print("A09 ADVERSARIAL AUDIT — repaired quiet laws (I24/I08)"); print("="*78)

# =====================================================================
# SECTION 1 — I08 S9 / S8a counterexamples and the REPAIRED statements
# =====================================================================
print("\n## S1. S9/S8a counterexamples + repairs")
print("m=2: 16 = %s (ternary, MSB-first)  passAccepted(16)=%s  Quiet(16)=%s"
      % (''.join(map(str, digits3(16)[::-1])), accepted(16), quiet(16)))
print("m=5: 1024 = %s  passAccepted=%s  Quiet=%s"
      % (''.join(map(str, digits3(1024)[::-1])), accepted(1024), quiet(1024)))
check("S9-counterexample-m2", accepted(16) and not quiet(16))   # I08-S9 literally FALSE at m=2
check("S9-counterexample-m5", accepted(1024) and not quiet(1024)) # ... and at m=5
for X, tag in [(1, "kills h4 : X%4=0"), (16, "kills hQ : Quiet"),
               (4, "kills hN : NoAdjOnes"), (28, "kills hA : passAccepted")]:
    print("X=%3d quiet=%-5s acc=%-5s noadj=%-5s X%%4=%d   witness that removing ONE hyp breaks S8a: %s"
          % (X, quiet(X), accepted(X), noadj(X), X % 4, tag))
check("S8a-counterexample-X=1", quiet(1) and accepted(1) and noadj(1) and 1 != 0)
check("S8a-hQ-witness-16", (not quiet(16)) and accepted(16) and noadj(16) and 16 % 4 == 0)
check("S8a-hN-witness-4", quiet(4) and accepted(4) and (not noadj(4)) and 4 % 4 == 0)
check("S8a-hA-witness-28", quiet(28) and (not accepted(28)) and noadj(28) and 28 % 4 == 0)
cex_full = [X for X in range(3**12) if X and quiet(X) and accepted(X) and noadj(X)]
print("full range X < 3^12: S8a counterexamples =", cex_full)
check("S8a-fullscan", cex_full == [1])
cex_q = []; cex_rep = []
for mask in range(1, 2**20):               # every quiet word < 3^20 (0/1-trit words)
    ds = [(mask >> p) & 1 for p in range(20)]
    if max(states_S1(ds)) <= 1 and noadj_ds(ds):
        X = word_val(ds); cex_q.append(X)
        if X % 4 == 0: cex_rep.append(X)
print("all 2^20 quiet words < 3^20: orig-S8a counterexamples =", cex_q, "| repaired (h4) =", cex_rep)
check("S8a-repaired-3^20", cex_rep == [] and cex_q == [1])
print(el(), "section 1 done")

# =====================================================================
# SECTIONS 2+5a — full 4^m scan m = 0..5002
# =====================================================================
NMAX = 5002
QF = [False]*(NMAX+1); NF = [False]*(NMAX+1); AF = [False]*(NMAX+1)
D1 = [0]*(NMAX+1); FP = [-1]*(NMAX+1); M9 = [0]*(NMAX+1)
x = 1
for m in range(0, NMAX+1):
    chunks = []; y = x
    while y:
        y, r = divmod(y, BB); chunks.append(r)     # chunks[0] = lowest 8 trits
    QF[m] = all(QUIET8[c] for c in chunks)
    NF[m] = (all(NOADJ8[c] for c in chunks) and
             all(not (HIGH1[chunks[i]] and LOW1[chunks[i+1]]) for i in range(len(chunks)-1)))
    st = 0; acc = True
    for c in reversed(chunks):
        st, live = TABL[c][st]
        if not live: acc = False; break
    AF[m] = acc
    D1[m] = (chunks[0] // 3) % 3
    for i, c in enumerate(chunks):
        if not QUIET8[c]:
            t = c; p = 0
            while t:
                if t % 3 == 2: FP[m] = 8*i + p; break
                t //= 3; p += 1
            break
    M9[m] = pow(4, m, 9)
    x *= 4
print("\n## S2/5a. 4^m scan m=0..%d computed %s" % (NMAX, el()))
for m in list(range(0, 45)) + [100, 257, 999, 2500, 5000]:   # anti-circularity cross-checks
    X = 4**m; ds = digits3(X)
    check("S1-vs-direct-m%d" % m, states_S1(ds) == states_direct(X))
    check("acc-chunk-vs-direct-m%d" % m, (max(states_direct(X)) <= 1) == AF[m])
print("S1 cell recurrence == direct divmod states, and chunked acceptance == direct, on 48 m's incl. 2500,5000: OK")
quiet_ms = [m for m in range(5001) if QF[m]]
acc_ms = [m for m in range(5001) if AF[m]]
print("quiet m in 0..5000:", quiet_ms)
print("passAccepted m in 0..5000:", acc_ms)
print("quiet AND accepted m in 0..5000:", [m for m in range(5001) if QF[m] and AF[m]], "(= paid pair; bound 2<=m is tight)")
check("quiet-set", quiet_ms == [0, 1, 4])
check("paid-nonshadows", all(not QF[m] for m in [2, 3, 5, 6, 7]))
check("S9-repaired-powers", all((not QF[m]) or (not AF[m]) for m in range(2, 5001)))
check("S9-bound-tight", QF[1] and AF[1])
pairs = [k for k in range(5001) if QF[k] and QF[k+1]]
triples = [k for k in range(5000) if QF[k] and QF[k+1] and QF[k+2]]
print("adjacent quiet PAIRS (k,k+1) in 0..5000:", pairs, " quiet TRIPLES:", triples)
check("no-pair-beyond-01", pairs == [0]); check("no-triple", triples == [])
check("S5-on-powers", all((not QF[m]) or (AF[m] == QF[m-1]) for m in range(1, 5001)))
check("S7-on-powers", all((not QF[m]) or (QF[m+1] == NF[m]) for m in range(5001)))
print("S5 engine on powers (Quiet(4^m) -> passAccepted(4^m) <-> Quiet(4^{m-1})): OK (hits m=1,4)")
print("S7 engine on powers (Quiet(4^m) -> Quiet(4^{m+1}) <-> NoAdjOnes(4^m)): OK (hits m=0,1,4)")
print("\n## S2. mod-9 second route")
check("mod9-cycle", all(M9[m] == [1, 4, 7][m % 3] for m in range(5001)))
check("digit1-eq-mod9", all(((M9[m] == 7) == (D1[m] == 2)) for m in range(5001)))
check("mod9-necessity", all((not QF[m]) or M9[m] in (1, 4) for m in range(5001)))
check("mod9-fires-digit1", all(FP[m] == 1 for m in range(5, 5001) if m % 3 == 2))
check("mod9-only-route", not [m for m in range(5, 5001) if m % 3 != 2 and FP[m] == 1])
print("4^m mod 9 = 1,4,7 by m mod 3 (indep. pow check); m≡2 (mod3) => digit_1(4^m)=2: all %d m in 5..5000"
      % len([m for m in range(5, 5001) if m % 3 == 2]))
print("m≢2 (mod3) with digit-1 fire: none  =>  Quiet(4^m) -> m≢2 (mod3)  =>  no quiet triple (mod-9 route)")
for k in pairs:
    ok = (4**k) % 9 == 1 and k % 3 == 0 and D1[k+2] == 2
    print("W5 pair wall on the only pair (0,1): 4^0%%9=1:%s  0≡0(mod3):%s  digit3(4^2,1)=%d==2:%s"
          % ((4**k) % 9 == 1, k % 3 == 0, D1[k+2], ok))
    check("W5-wall-pair", ok)
for (m, p) in [(4, 4), (8, 2), (12, 3), (20, 5)]:
    st = (4**m // 3**p) % 4; per = 3**(p-1)
    check("state-period-m%d-p%d" % (m, p), all(((4**(m+k*per) // 3**p) % 4) == st for k in range(1, 6)))
for L in [3, 5, 7]:
    check("window-period-%d" % L, all(pow(4, 4 + k*3**(L-1), 3**L) == pow(4, 4, 3**L) for k in range(1, 4)))
print("state_p(4^m) has period 3^(p-1) (spots m,p = (4,4),(8,2),(12,3),(20,5)); window period 3^(L-1), L=3,5,7: OK")
print(el(), "sections 2+5a done")

# =====================================================================
# SECTION 3 — x4 mirror tile map on 1e5 random clean words (+S7, +mirror wall)
# =====================================================================
print("\n## S3. mirror tile map on 1e5 random clean words")
random.seed(909)
fail_tile = fail_s7 = 0
for _ in range(100000):
    L = random.randint(1, 64)
    ds = [random.randint(0, 1) for _ in range(L)]
    W = word_val(ds); V = 4*W; dv = digits3(V)
    ok = True
    for p in range(len(dv)):
        want = (ds[p] if p < L else 0) + (ds[p-1] if p > 0 else 0)
        if dv[p] != want: ok = False; break
    fail_tile += (not ok)
    fail_s7 += (quiet(V) != noadj_ds(ds))
check("tile-map-1e5", fail_tile == 0); check("S7-1e5", fail_s7 == 0)
print("digit3(4W)_p = d_p + d_{p-1}: 100000 random clean words (incl. WITH adjacent 1s): failures =", fail_tile)
print("S7 Quiet(4W) <-> NoAdjOnes(W) on the same 100000: failures =", fail_s7)
random.seed(910)
fail_w = 0
for _ in range(100000):
    L = random.randint(2, 64); ds = [0]*L; ds[0] = 1
    for p in range(1, L):
        ds[p] = 0 if ds[p-1] == 1 else random.randint(0, 1)
    W = word_val(ds); V = 4*W; Z = 16*W; ev = digits3(V); zv = digits3(Z)
    ok = (quiet(V) and V % 3 == 1 and digit3(V, 0) == 1 and digit3(V, 1) == 1
          and digit3(Z, 1) == 2 and W % 9 == 1 and not noadj_ds(ev))
    for p in range(len(zv)):
        want = (ev[p] if p < len(ev) else 0) + (ev[p-1] if p > 0 else 0)
        if zv[p] != want: ok = False; break
    fail_w += (not ok)
check("mirror-wall-1e5", fail_w == 0)
print("mirror wall on 100000 random clean NO-ADJ words with d_0=1: 4W quiet with '11' at (0,1), 4W never")
print("  no-adjacent, W≡1 (mod 9), 16W fires at digit 1, second tile map exact: failures =", fail_w)
for W, tag in [(1, "4^0"), (256, "4^4")]:
    ds = digits3(W); V = 4*W
    ok = all(digit3(V, p) == (ds[p] if p < len(ds) else 0) + (ds[p-1] if p > 0 else 0)
             for p in range(len(digits3(V))))
    check("tile-paid-%d" % W, ok)
    print("tile map on paid point %s = %d (%s): %s" % (tag, W, ''.join(map(str, ds[::-1])), ok))
check("tile-256-1024", digits3(1024)[:7] == [1, 2, 2, 1, 0, 1, 1])
print("  256=100111_3 -> 1024=1101221_3 = d_p+d_{p-1} exactly (adjacent 1s stay carry-free)")
print(el(), "section 3 done")

# =====================================================================
# SECTION 4 — Fibonacci subtree |T_k| = F_{k+1}, k<=19; 128/21-class receipts
# =====================================================================
print("\n## S4. Fibonacci subtree (no-adjacent survivor classes)")
def window(k, t):                            # first k+1 trits of 4^t as list
    w = pow(4, t, 3**(k+1))
    return [(w // 3**p) % 3 for p in range(k+1)]
def clean_nadj(ds): return all(d != 2 for d in ds), noadj_ds(ds)
SD = {}; TD = {}
for k in range(1, 15):                       # direct enumeration t < 3^k, window k+1
    S = []; T = []
    for t in range(3**k):
        c, n = clean_nadj(window(k, t))
        if c:
            S.append(t)
            if n: T.append(t)
    SD[k] = S; TD[k] = T
    check("Sk-2^k-%d" % k, len(S) == 2**k)
    check("Tk-Fib-%d" % k, len(T) == FIB[k])            # |T_k| = F_{k+1} (F_1=F_2=1)
print("direct t<3^k (k=1..14): |S_k| = 2^k exact; |T_1..14| =", [len(TD[k]) for k in range(1, 15)])
print("  vs Fibonacci F_{k+1} =", [FIB[k] for k in range(1, 15)])
for k in range(1, 13):                      # perfect binary tree receipt
    cnt2 = all(sum(1 for e in range(3) if clean_nadj(window(k+1, t + e*3**k))[0]) == 2
               for t in SD[k])
    check("perfect-tree-%d" % k, cnt2)
print("perfect tree: every one of the 2^k survivors has exactly 2 surviving lifts (k<=12): OK")
def lift_T(k, T):                            # child windows computed directly (no child-law assumption)
    out = []
    for t in T:
        for e in range(3):
            t2 = t + e*3**k
            c, n = clean_nadj(window(k+1, t2))
            if c and n: out.append(t2)
    return sorted(out)
check("lift-valid-12", lift_T(12, TD[12]) == TD[13])
check("lift-valid-13", lift_T(13, TD[13]) == TD[14])
T = TD[14]; lift_counts = []
for k in range(14, 19):
    Tn = lift_T(k, T)
    lift_counts.append(len(Tn))
    check("Tk-Fib-lift-%d" % (k+1), len(Tn) == FIB[k+1])
    A = sum(1 for t in T if window(k, t)[k] == 0)       # top-window digit split (Fibonacci engine)
    check("Fib-split-%d" % k, A == FIB[k-1] and len(T) - A == FIB[k-2])
    T = Tn
print("lifted T_15..T_19: |T_k| =", lift_counts, " vs F_{k+1} =", [FIB[k] for k in range(15, 20)])
print("split inside T_k (k=14..18): top-digit-0 count = F_k, top-digit-1 count = F_{k-1}: OK (the Fibonacci engine)")
repo7 = [0, 1, 4, 12, 13, 36, 40, 63, 82, 93, 94, 109, 120, 121, 166, 189, 193,
         237, 244, 247, 280, 283, 318, 324, 325, 364, 387, 432, 436, 441, 496,
         514, 522, 523, 567, 580, 594, 595, 615, 630, 687, 696, 729, 730, 733,
         739, 741, 757, 792, 822, 823, 837, 838, 849, 850, 922, 927, 928, 939,
         966, 972, 973, 976, 1003, 1009, 1035, 1047, 1065, 1092, 1093, 1101,
         1144, 1161, 1165, 1171, 1173, 1225, 1227, 1228, 1243, 1246, 1251,
         1252, 1290, 1296, 1359, 1381, 1387, 1452, 1468, 1471, 1486, 1494,
         1498, 1540, 1566, 1624, 1647, 1656, 1657, 1668, 1701, 1732, 1741,
         1764, 1782, 1783, 1794, 1821, 1830, 1845, 1873, 1899, 1900, 1902,
         1956, 1957, 1975, 2019, 2038, 2052, 2053, 2073, 2110, 2116, 2145,
         2154, 2181]
i24pairs = [0, 12, 93, 120, 324, 522, 594, 729, 822, 837, 849, 927, 972, 1092, 1227,
            1251, 1656, 1782, 1899, 1956, 2052]
S7 = SD[7]; T7 = TD[7]
check("survivorTable7-repo", sorted(repo7) == S7 and len(S7) == 128)
check("pairClasses7-i24", sorted(i24pairs) == T7 and len(T7) == 21)
check("T7-all-0-mod-3", all(t % 3 == 0 for t in T7))
check("T7-is-F8", len(T7) == FIB[7] == 21)
check("paid-shadow-classes", all(t in S7 for t in [0, 1, 4]))
print("repo survivorTable7 == computed S_7: 128 classes OK;  I24 pairClasses7 == T_7: 21 classes OK")
print("all 21 pair classes ≡ 0 (mod 3) (wall-forced); |T_7| = 21 = F_8;  paid classes 0,1,4 in S_7")
print(el(), "section 4 done")

# =====================================================================
# SECTION 5 — least-shadow fire-interval pincer (W8/W9)
# =====================================================================
print("\n## S5. fire-interval pincer")
cands = [m for m in range(5, 5001) if QF[m]]
print("least-shadow candidates m in 5..5000 (Quiet(4^m)):", cands, "=> least shadow > 5000 (empirical)")
check("no-candidates", cands == [])
def pincerA(m):
    ds = digits3(4**m); a = first_pair(ds); V = 4**(m+1); dv = digits3(V)
    return a is not None and digit3(V, a+1) == 2 and all(dv[q] <= 1 for q in range(0, a+1))
def pincerB(m):
    return noadj_ds(digits3(4**m)) and QF[m+1] and m % 3 == 0 and digit3(4**(m+2), 1) == 2
for m in [0, 1, 4]:
    A, B = pincerA(m), pincerB(m)
    print("m=%d: quiet=%s noadj=%s CaseA=%s CaseB=%s  (m>=1: 4^{m-1} fires: %s; ¬passAccepted(4^m): %s)"
          % (m, QF[m], NF[m], A, B, (m == 0) or (not QF[m-1]), not AF[m]))
    check("pincer-dichotomy-m%d" % m, A or B)
check("pincer-m4-full", (not QF[3]) and (not AF[4]) and pincerA(4))
X4 = 4**4; st4 = states_direct(X4); ds4 = digits3(X4); pst = max(p for p in range(len(st4)) if st4[p] > 1)
d64 = digits3(64); top2_64 = max(p for p in range(len(d64)) if d64[p] == 2)
print("m=4 W8 detail: p*=%d state(p*)=%d, state(p*+1)=%d, d(p*)=%d, d(p*+1)=%d, run into p*+1 = [5,5] odd,"
      % (pst, st4[pst], st4[pst+1], ds4[pst], ds4[pst+1]))
print("  topmost 2 of 4^3=64=2101_3 at p=%d = p*-1  (I08 prose said p*-2: off-by-one; I24 W8 correct)"
      % top2_64)
check("m4-death-structure", pst == 4 and st4[4] == 3 and st4[5] == 1 and ds4[4] == 0
      and ds4[5] == 1 and top2_64 == 3)
# synthetic least-shadow candidates: quiet, %4=0 (power-like shape 4^m, m>=1)
random.seed(911)
Wsyn = []
for _ in range(10000):                       # W = 4Y, Y clean no-adj with y_0=1  => quiet, 4|W, ≡1 mod 3
    L = random.randint(2, 56); ds = [0]*L; ds[0] = 1
    for p in range(1, L):
        ds[p] = 0 if ds[p-1] == 1 else random.randint(0, 1)
    Wsyn.append(4*word_val(ds))
while len(Wsyn) < 20000:                      # rejection: random clean words with 4|W
    L = random.randint(3, 40)
    W = word_val([random.randint(0, 1) for _ in range(L)])
    if W % 4 == 0: Wsyn.append(W)
n_death = n_A = n_B = n_B0 = n_skip = fail8 = p2coinc = 0
for W in Wsyn:
    assert quiet(W) and W % 4 == 0
    ds = digits3(W); sts = states_direct(W)
    if max(sts) <= 1:
        n_skip += 1; continue                 # passAccepted: not a least-shadow candidate
    n_death += 1
    ph = max(p for p in range(len(sts)) if sts[p] > 1)   # first exit roof-down
    ext = ds + [0, 0]
    ok = (sts[ph] == 3 and all(sts[q] <= 1 for q in range(ph+1, len(sts)))
          and sts[ph+1] == 1 and ds[ph] == 0 and ds[ph+1] == 1)
    j0 = ph+1                                # run containing p*+1 must be odd
    while ext[j0+1] == 1: j0 += 1
    ok = ok and ((j0 - ph) % 2 == 1)
    p = len(ds) - 1                           # maximal 1-runs strictly above that run must be even
    while p > j0:
        if ext[p] == 1:
            q = p
            while ext[q-1] == 1: q -= 1
            if (p - q + 1) % 2 != 0: ok = False
            p = q - 1
        else:
            p -= 1
    dprev = digits3(W // 4)                   # topmost 2 of the predecessor at p*-1
    top2 = max((p for p in range(len(dprev)) if dprev[p] == 2), default=None)
    ok = ok and top2 == ph-1 and all(d <= 1 for d in dprev[ph:])
    if top2 == ph-1 and ph >= 2 and dprev[ph-2] == 2: p2coinc += 1
    ok = ok and (not quiet(W // 4))            # m-1 fires (S5 contrapositive)
    if not ok:
        fail8 += 1; print("  W8 FAILURE at W=%d" % W); break
    a = first_pair(ds)                        # successor dichotomy (mirror side)
    if a is not None:
        n_A += 1
        V = 4*W; dv = digits3(V)
        if not (all(dv[q] <= 1 for q in range(0, a+1)) and digit3(V, a+1) == 2):
            fail8 += 1; print("  CASE-A FAILURE at W=%d" % W); break
    else:
        V = 4*W
        if W % 3 == 1:
            n_B += 1
            if not (quiet(V) and digit3(16*W, 1) == 2 and W % 9 == 1):
                fail8 += 1; print("  CASE-B FAILURE at W=%d" % W); break
        else:
            n_B0 += 1
            if not quiet(V):
                fail8 += 1; print("  CASE-B0 FAILURE at W=%d" % W); break
check("W8-W9-synthetic", fail8 == 0)
print("20000 synthetic power-like quiet words (quiet, 4|W; %d with W≡1 mod 3):"
      % sum(1 for W in Wsyn if W % 3 == 1))
print("  deaths: %d (passAccepted/skipped: %d); W8 full death structure (state 3 at p*, live above," % (n_death, n_skip))
print("  state(p*+1)=1, d(p*)=0, d(p*+1)=1, even runs above, odd run into p*+1, topmost 2 of W/4 at p*-1, W/4 fires): failures = %d" % fail8)
print("  dichotomy: CaseA (mirror fires at top of first pair, clean below): %d; CaseB (4W quiet, 16W fires at digit 1): %d (+%d no-pair words with d_0=0, 4W quiet only)" % (n_A, n_B, n_B0))
print("  I08 prose 'first 2 at p*-2' coincidence rate: %d/%d (W8's p*-1 is the correct localization)" % (p2coinc, n_death))
random.seed(912)
f1 = f5 = f7 = 0
for _ in range(20000):                        # engine receipts on random clean words
    L = random.randint(2, 40); ds = [random.randint(0, 1) for _ in range(L)]
    W = word_val(ds)
    dtrim = ds[:]                              # strip phantom top zeros (roof-trim)
    while len(dtrim) > 1 and dtrim[-1] == 0: dtrim.pop()
    f1 += (states_S1(dtrim) != states_direct(W))
    f1 += any(s != 0 for s in states_S1(ds)[len(dtrim):])   # padding states are 0
    f7 += (quiet(4*W) != noadj_ds(ds))
    if W % 4 == 0: f5 += (accepted(W) != quiet(W // 4))
def ps(a, d): return (3*a + d) % 4
f3 = 0 if all(ps(ps(a, 0), 0) == a and ps(ps(a, 1), 1) == a and ps(ps(a, 0), 1) == (a+1) % 4
              for a in range(4)) else 1
check("S1-20k", f1 == 0); check("S5-20k", f5 == 0); check("S7-20k", f7 == 0); check("S3-d4", f3 == 0)
print("engines over 20k randoms: S1 (%d fails), S5 passAccepted<->Quiet(W/4) on quiet 4|W (%d), S7 (%d), S3 D4 laws (OK)"
      % (f1, f5, f7))
random.seed(913); f2 = 0; n2 = 0
for _ in range(20000):
    L = random.randint(2, 40); ds = [random.randint(0, 1) for _ in range(L)]
    W = word_val(ds)
    if W % 4: continue
    n2 += 1; sts = states_direct(W)
    for p in range(len(ds)):
        a = sts[p+1] if p+1 < len(sts) else 0
        if (3*a + ds[p]) // 4 != digit3(W // 4, p): f2 += 1; break
check("S2-emit-20k", f2 == 0)
print("S2 emission law (3*state(p+1)+d_p)//4 = digit3(W/4, p) on %d random quiet 4|W words: failures = %d" % (n2, f2))
print(el(), "section 5 done")

print("\n" + "="*78)
print("AUDIT COMPLETE", el(), "| total failures:", len(FAILS))
if FAILS:
    for n, i in FAILS: print("  FAIL:", n, i)
else:
    print("ALL CHECKS PASSED — I24's repairs verified; no new counterexample found.")

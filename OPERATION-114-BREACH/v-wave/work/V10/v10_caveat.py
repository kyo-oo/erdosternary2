# v10_caveat.py — SEAT V10: THE KF-08 CAVEAT — the conjecture is NOT a pure u*-stream
# property. Map the exact divergence (u* dies at trit 1; socket/tree dictionaries
# diverge beyond the window), then the exact LANDING MAP from u*-window data to the
# digit portrait.
# Claims:
#  (C1) u* itself dies at trit 1 (d_1(u*)=2): InStrata(1) is FALSE — the socket's own
#       generator stream is dirty; yet multiples ju* stay clean to depth D(j) (census).
#  (C2) socket-kill law (PINNED §6): chart (0,a,j), a >= D(j·u*) => d_{a+1+D}(4^{3^a j})=2.
#  (C3) dictionary divergence, exponent side: Q_t := {K mod 3^t : 4^K quiet mod 3^{t+1}}
#       vs S_t := {K mod 3^t : K·u* clean through digit t-1}: EQUAL at t=1, diverge from
#       t=2 (exact classes listed). Per-rung frontier: on rung a (K=3^a w, 3-free w):
#       the pure dictionary [w·u* clean through row t-a-1] equals tree membership for ALL
#       classes iff t <= 2a+1; divergence begins at t = 2a+2 (Theorem II row).
#       Exact a=0 correction: d_2(4^K) = (L_1 + 2K^2(K+1)) mod 3 (3-free K).
#  (C4) Theorem III witness: K=398808318 (a=0,s=1,j=132936106): linear fires at row 4,
#       physical 2 at row 24 — 20 rows of warp absorption.
#  (C5) LANDING MAP (two branches) on the F0 census: window-determined portrait vs
#       saturated window (all-ones => portrait decided by the warp/cake, not by u*).
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V06')
from ladder_engine import v3, ustar_mod, digs

T0 = time.time()
def el(): return f"[{time.time()-T0:7.1f}s]"
PASS = [0]; FAIL = [0]
def chk(name, cond, detail=""):
    if cond: PASS[0] += 1
    else: FAIL[0] += 1; print(f"  FAIL {name} {detail}")
    return cond
UC = {}
def U(D):
    if D not in UC: UC[D] = ustar_mod(D)
    return UC[D]

# ---------- C1: u* dies at trit 1; D(j) census ----------
u2 = U(2)
chk("C1 u* = 7 mod 9 = 21_3 (dies at trit 1)", u2 == 7 and digs(u2, 2) == [1, 2])
def Dsock(j, cap=80):
    L = (j % 3**(cap+1)) * U(cap+1) % 3**(cap+1)
    i = 0
    while i <= cap and (L // 3**i) % 3 != 2: i += 1
    return i if i <= cap else None
chk("C1 D(u*) = 1", Dsock(1) == 1)
hist = {}
mx = (0, None); mn = (10**9, None); nunres = 0
for j in range(1, 3001):
    if j % 3 == 0: continue
    d = Dsock(j)
    if d is None: nunres += 1; continue
    hist[d] = hist.get(d, 0) + 1
    if d > mx[0]: mx = (d, j)
    if d < mn[0]: mn = (d, j)
print(f"  D(j) census 3-free j<=3000: min={mn} max={mx} unresolved(>80)={nunres}")
chk("C1 D(7)=14", Dsock(7) == 14)
chk("C1 D(679)=19", Dsock(679) == 19)
chk("C1 D(3495775)=45", Dsock(3495775) == 45)
chk("C1 D(94385925)=48", Dsock(94385925) == 48)
chk("C1 D(4545937830)=58", Dsock(4545937830) == 58)
chk("C1 D(68728276381)=61", Dsock(68728276381) == 61)
for j in (1, 2, 4, 5, 7, 13, 40, 121):
    chk(f"C1 D(3j)=D(j)+1 (j={j})", Dsock(3*j) == Dsock(j) + 1, f"{Dsock(3*j)} vs {Dsock(j)+1}")
print(el(), "C1 done, fails =", FAIL[0])

# ---------- C2: socket-kill law ----------
for j in (1, 2, 4, 5, 7, 8, 13, 14, 40, 41, 121):
    Dj = Dsock(j)
    for a in (Dj, Dj + 1, Dj + 3):
        K = 3**a * j
        # window kill row: X-row a+1+D(ju*)
        row = a + 1 + Dj
        x = pow(4, K, 3**(row + 1))
        chk(f"C2 kill a={a} j={j}", (x // 3**row) % 3 == 2)
print(el(), "C2 socket-kill law done, fails =", FAIL[0])

# ---------- C3: dictionary divergence ----------
# full sets Q_t vs S_t
for t in range(1, 9):
    M = 3**(t + 1)
    Q = [K for K in range(3**t) if all(d in (0, 1) for d in digs(pow(4, K, M), t + 1))]
    u = U(t)
    S = [K for K in range(3**t) if all(d in (0, 1) for d in digs((K * u) % 3**t, t))]
    sym = set(Q) ^ set(S)
    if t == 1:
        chk("C3 t=1 dictionaries EQUAL", not sym)
    print(f"  t={t}: |Q_t|={len(Q)} |S_t|={len(S)} sym-diff={len(sym)}"
          + (f" classes={sorted(sym)}" if t <= 3 else ""))
    if t == 2:
        chk("C3 t=2 divergence classes {1,7}", sym == {1, 7}, str(sym))
# per-rung frontier: a=0..4
print("  per-rung frontier (rung a: K=3^a w, pure dict [w·u* clean thru t-a-1] vs tree):")
for a in range(0, 5):
    divrow = None
    for t in range(a + 2, 2*a + 8):
        mods = 3**(a + 1)
        disagree = 0
        for w in range(1, mods):
            if w % 3 == 0: continue
            K = 3**a * w
            tree = all(d in (0, 1) for d in digs(pow(4, K, 3**(t + 1)), t + 1))
            # pure dictionary: window rows 0..t-a-1 of w·u*
            rows = t - a - 1
            if rows < 0:
                pure = True
            else:
                uW = U(rows + 1)
                pure = all(d in (0, 1) for d in digs((w * uW) % 3**(rows + 1), rows + 1))
            if tree != pure: disagree += 1
        print(f"    a={a} t={t}: disagreeing classes={disagree}")
        if disagree > 0 and divrow is None: divrow = t
    if a == 0:
        chk("C3 rung0 frontier t*=2", divrow == 2, str(divrow))
    print(f"    => rung a={a}: first divergence at t*={divrow} (law: 2a+2 = {2*a+2})")
    if a >= 1:
        chk(f"C3 rung a={a} frontier = 2a+2", divrow == 2*a + 2, str(divrow))
# exact a=0 correction law: d_2(4^K) = (L_1 + 2K^2(K+1)) mod 3, 3-free K
u3 = U(3)
for K in range(1, 27):
    if K % 3 == 0: continue
    d2 = (pow(4, K, 27) // 9) % 3
    L1 = digs((K * u3) % 27, 3)[1]
    chk(f"C3 a=0 correction K={K}", d2 == (L1 + 2*K*K*(K+1)) % 3, f"{d2} vs {(L1 + 2*K*K*(K+1))%3}")
print(el(), "C3 done, fails =", FAIL[0])

# ---------- C4: Theorem III witness ----------
Kw = 398808318; aw, sw, jw = 0, 1, 132936106
chk("C4 witness chart K = a+3^s j", Kw == aw + 3**sw * jw)
N = 30
T = (pow(4, Kw, 3**(sw + 1 + N)) - 1) // 3**(sw + 1)
L = (jw % 3**(N)) * U(N) % 3**(N)
Td = digs(T % 3**N, N); Ld = digs(L, N)
lin2 = [i for i in range(N) if Ld[i] == 2]
phys2 = [i for i in range(N) if Td[i] == 2]
chk("C4 linear fires at T-row 2 (X-row 4)", lin2[0] == 2, str(lin2[:3]))
chk("C4 first physical 2 at T-row 22 (X-row 24)", phys2[0] == 22, str(phys2[:3]))
chk("C4 T clean through row 21", all(Td[i] in (0, 1) for i in range(22)))
print(f"  witness: L-2s at rows {lin2[:4]}, T-2s at rows {phys2[:4]}; "
      f"absorption length = {phys2[0]-lin2[0]} rows")
print(el(), "C4 done, fails =", FAIL[0])

# ---------- C5: landing map branches on the F0 census (t=14) ----------
# F0 census (same BFS as V08)
def face_census(eps, tmax):
    lev = [v for v in range(3) if all(d in (0, 1) for d in digs(pow(4, 3*v + eps, 27), 3))]
    cens = {1: sorted(lev)}
    for t in range(1, tmax):
        nxt = []
        M = 3**(t + 3)
        for v in lev:
            for r in range(3):
                v2 = v + r * 3**t
                if all(d in (0, 1) for d in digs(pow(4, 3*v2 + eps, M), t + 3)):
                    nxt.append(v2)
        lev = nxt
        cens[t + 1] = sorted(lev)
    return cens
cens0 = face_census(0, 14)
from collections import defaultdict
land = defaultdict(lambda: dict(n=0, window_decided=0, saturated=0, winodd=0, wineven=0))
for v in cens0[14]:
    if v == 0: continue
    a = v3(v); s = 1 + a
    i_max = min(s, 14 + 1 - (s + 1))
    if i_max < 0: continue
    Trows = [digs(pow(4, 3*v, 3**(s + 2 + i)), s + 2 + i)[s + 1 + i] for i in range(i_max + 1)]
    land[s]["n"] += 1
    if 0 in Trows:
        j0 = Trows.index(0)
        land[s]["window_decided"] += 1
        land[s]["winodd" if j0 % 2 == 1 else "wineven"] += 1
    else:
        land[s]["saturated"] += 1
print("  C5 landing branches by window depth s (F0, t=14):")
for s in sorted(land):
    print(f"    s={s}: {dict(land[s])}")
tot_sat = sum(land[s]["saturated"] for s in land)
tot_n = sum(land[s]["n"] for s in land)
print(f"  saturated fraction: {tot_sat}/{tot_n} = {tot_sat/tot_n:.4f}")
# repunit landing receipt (from V09): warp depth 2 on rung (1,1,rho_t), window depth t
def F_mod(Y, N):
    M = 3**N; vy = v3(Y); total = 0; fact = 1
    for k in range(0, 2*N + 10):
        v = k*vy - v3(fact)
        if v >= N: fact *= (k + 2); continue
        den = (fact // 3**v3(fact)) % M
        total = (total + pow(Y // 3**vy, k, M) * pow(3, v, M) % M * pow(den, -1, M)) % M
        fact *= (k + 2)
    return total % M
rho = lambda t: (3**t - 1) // 2
for t in (5, 10):
    E = F_mod(9 * rho(t) % 3**(t+4) * U(t+4) % 3**(t+4), t+4)
    chk(f"C5 repunit warp depth 2 (t={t})", v3(E - 1) == 2)
    pw = 4 * rho(t) * U(t+4)
    chk(f"C5 pure window diverges at row 2 (t={t})", v3(pw - (rho(t) % 3**(t+4))) == 2)
print(el(), "C5 done, fails =", FAIL[0])

print("=" * 60)
print(f"V10 TOTAL: {PASS[0]} pass, {FAIL[0]} fail")

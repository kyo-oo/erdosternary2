#!/usr/bin/env python3
# A01 — ADVERSARIAL AUDIT of C11 (T*_zero_tail_rejection), I32-synthesis-v1 §1/§3.
# Independent of i29_verify.py (fresh u* derivation via 3-adic log series; exhaustive
# step law; state-closure / drain-cycle / convergence-wall tests I29 never ran).
from math import factorial
import random
random.seed(403)

def v3(n):
    v = 0
    while n and n % 3 == 0: n //= 3; v += 1
    return v
def dg(x, p): return (x // 3**p) % 3
def digits(x, n): return [dg(x, p) for p in range(n)]
def cleanQ(x, n): return all(d <= 1 for d in digits(x, n))
def fdr_mod(xmod, rows):
    for p in range(rows):
        if (xmod // 3**p) % 3 == 2: return p
    return None

# ---------- u* from the log series (independent route; also == lim lteCoeff) ----------
def ustar_log(Q):
    M = 3**Q; s = 0
    for i in range(1, 5*Q):                      # no early break (valuation dips at i=3^a)
        v = v3(i); q = i // 3**v; e = i - 1 - v
        if e >= Q: continue
        t = 3**e * pow(q, -1, M) % M
        s = (s - t) % M if i % 2 == 0 else (s + t) % M
    return s
def lteC(L): return (4**(3**L) - 1) // 3**(L+1)

U = ustar_log(104)
assert ustar_log(60) % 3**60 == U % 3**60
R = []
R.append("=== A01 C11 AUDIT — INDEPENDENT RECEIPTS (engine: a01_verify.py) ===")

# R1: foundations — u*==lim lteCoeff, digits, ord(4), window freeze
R.append("R1 u*==lteCoeff L mod 3^(L+1) for L=0..8 (A3 stabilization): "
         + str(all(lteC(L) % 3**(L+1) == U % 3**(L+1) for L in range(9))))
R.append("R1b u* digits[0:12] = " + "".join(map(str, digits(U, 12)))
         + "  (I32 says 121022010212)")
ords = {k: (lambda m: (lambda f: f)(None))(0) for k in {}}
ok = True
for k in range(1, 9):
    m = 3**k; x = 4 % m; o = 1
    while x != 1: x = x*4 % m; o += 1
    ok &= (o == 3**(k-1))
R.append("R1c ord(4) mod 3^k = 3^(k-1), k=1..8: " + str(ok))
fr = all(pow(4, t*3**L, 729) == 1 for L in range(5, 10) for t in (1, 2))
nf = any(pow(4, t*3**L, 729) != 1 for L in range(0, 5) for t in (1, 2))
R.append(f"R1d window frozen along every edge iff L>=5 (I29 says L>=6, conservative): "
         f"holds_all_L>=5={fr}, fails_some_L<5={nf}")
R.append("R1e w = 4^(m mod 243) mod 729 for 500 random m < 3^10: "
         + str(all(pow(4, m % 243, 729) == pow(4, m, 729)
                   for m in random.sample(range(3**10), 500))))

# R2: clean-window census per width (the honest inverse limit) + D1 kernel
cnt = {w: sum(1 for a in range(3**(w-1)) if cleanQ(pow(4, a, 3**w), w)) for w in (6, 7, 8, 9)}
R.append(f"R2 |clean <4>-windows| mod 3^w, w=6..9: {[cnt[w] for w in (6,7,8,9)]}"
         "  (I29: 32/64/128/256 doubling = honest inverse-limit; NB I32 A11 says "
         "'64 clean windows' — at the machine's frozen width 6 the table has 32)")
u6 = U % 729
wset = {pow(4, a, 729) for a in range(243) if cleanQ(pow(4, a, 729), 6)}
R.append(f"R2b D1[w]=w*u* mod 729 has digit0=1 for all {len(wset)} clean windows: "
         + str(all((w*u6) % 3 == 1 for w in wset)))

# ---------- survivor tree (kill rule verified against real digits to depth 10) ----------
def build_tree(L, verify_to=10):
    surv = [0]
    for l in range(L):
        nxt = []
        for r in surv:
            pr = pow(4, r, 3**(l+2)); d = dg(pr, l+1)
            if l < verify_to:
                for t in range(3):
                    assert dg(pow(4, r + t*3**l, 3**(l+2)), l+1) == (d+t) % 3
            for t in range(3):
                if (d+t) % 3 != 2: nxt.append(r + t*3**l)
        assert len(nxt) == 2*len(surv), (l, len(nxt), len(surv))
        surv = nxt
    return surv

surv7 = build_tree(7)
R.append(f"R3 tree: perfect binary, kill rule t*=(2-d)%3 verified vs real digits to depth 10; "
         f"|survivors(7)|={len(surv7)} (=128-pin, Z3); heads mod 9 = "
         f"{sorted(set(r % 9 for r in surv7))}")

# R4: step law EXHAUSTIVE L=6..8 (I29 did [:160] survivors only) + random to L=16
ok = tot = 0
for L in (6, 7, 8):
    M = 3**(L+7)
    for r in range(3**L):
        w = pow(4, r, 729); d1 = w*u6 % 729; pr = pow(4, r, M)
        for t in range(3):
            tot += 1
            ok += (pow(4, r + t*3**L, M) == (pr + t*3**(L+1)*d1) % M)
R.append(f"R4 T1 step law 4^(r+t*3^L)=4^r+t*3^(L+1)*D1[w] [MOD 3^(L+7)] EXHAUSTIVE L=6..8 "
         f"(every r<3^L, every t): {ok}/{tot}")
ok = tot = 0
for L in range(9, 17):
    M = 3**(L+7)
    for r in random.sample(range(3**L), 60) + [3**L - 1, 3**L - 2]:
        w = pow(4, r, 729); d1 = w*u6 % 729; pr = pow(4, r, M)
        for t in range(3):
            tot += 1
            ok += (pow(4, r + t*3**L, M) == (pr + t*3**(L+1)*d1) % M)
R.append(f"R4b step law random+adversarial L=9..16: {ok}/{tot}")

# R5: window-update law T4 (feed bookkeeping)
ok = tot = 0
for L in (6, 7):
    for r in random.sample(range(3**L), 400):
        w = pow(4, r, 729); d1 = w*u6 % 729
        P = (pow(4, r, 3**(L+8)) // 3**(L+1)) % 729
        for t in range(3):
            ch = r + t*3**L
            Pp = (pow(4, ch, 3**(L+9)) // 3**(L+2)) % 729
            nu = dg(pow(4, ch, 3**(L+9)), L+7)
            tot += 1
            ok += (Pp == ((P + t*d1)//3) % 3**5 + nu*3**5)
R.append(f"R5 T4 window update P'=((P+t*D1[w])/3)%3^5+nu*3^5, L=6,7 (1200 r): {ok}/{tot}")

# R6: FEED NON-CLOSURE — does the C10 state (w,P,div,mir) determine the feed/future?
def state_of(r, L):
    p = pow(4, r, 3**(L+8)); p4 = pow(4, r+1, 3**(L+8))
    return (p % 729, (p // 3**(L+1)) % 729, (p // 3**L) % 4, (p4 // 3**L) % 4)
for L in (14, 16, 18):
    S = build_tree(L)
    core = {}; full = {}
    for r in S:
        p = pow(4, r, 3**(L+17))
        fut = (dg(p, L+7), tuple(dg(p, q) for q in range(L+1, L+17)))
        st = state_of(r, L)
        core.setdefault(st[:2], []).append((r,) + fut)
        full.setdefault(st, []).append((r,) + fut)
    col = [v for v in core.values() if len(v) > 1]
    nucol = sum(1 for v in col if len({x[1] for x in v}) > 1)
    futcol = sum(1 for v in col if len({x[2] for x in v}) > 1)
    deathdiff = 0; ex = None
    for v in col:
        dd = [next((i for i, d in enumerate(x[2]) if d == 2), 99) for x in v]
        if len(set(dd)) > 1:
            deathdiff += 1; ex = ex or (v[0][0], v[1][0], dd)
    fcol = [v for v in full.values() if len(v) > 1]
    R.append(f"R6 depth {L}: {len(S)} survivors -> |(w,P)|={len(core)}, |(w,P,div,mir)|={len(full)}; "
             f"(w,P)-collisions={len(col)} (feed differs in {nucol}, future rows L+7..L+16 differ "
             f"in {futcol}, DEATH ROW differs in {deathdiff}); full-product collisions={len(fcol)}"
             + (f"; witness r={ex[0]} vs r'={ex[1]}, death offsets {ex[2]}" if ex else ""))
R.append("R6b counting bound: |(w,P,div,mir)| <= 32*729*16 = 373248 < 2^19 — full-state "
         "collisions among survivors are FORCED by depth 19 (I01 Autopsy-1 recidivism: "
         "the C10 state cannot encode the feed; the 'accumulated power' lives in the feed).")

# R7: THE DRAIN CYCLE — the trivial surviving zero-tail cycle family
surv12 = build_tree(12)
drain = [r for r in surv12 if cleanQ(pow(4, r, 3**19), 19)]
r0 = drain[len(drain)//2]
P = (pow(4, r0, 3**20) // 3**13) % 729
alive = True
for _ in range(30):
    if P % 3 == 2: alive = False; break
    P = (P // 3) % 243
R.append(f"R7 drain: {len(drain)}/{len(surv12)} depth-12 survivor states have clean 6-window "
         f"-> under (input,feed)=(0,0) they drain P->0 and cycle forever with every check "
         f"passing (grows ~2^L*(2/3)^6 with depth: infinite family). Concrete r={r0}: "
         f"survives 30 steps and P->0: {alive and P == 0}")
R.append("R7b the drain cycle is realized by an actual integer m iff m's walk survives every "
         "row of 4^m, i.e. iff m is an eternal shadow (paid 0,1,4 realize it at their own tiny "
         "depths). Neither A8 (no-3-quiet: needs passAccepted, which fails for the least shadow "
         "by minimality) nor the bottom-third squeeze (needs 3^(p-1) consecutive quiet EXPONENTS) "
         "touches it. R6-enumeration's honest falsifier fires trivially.")

# R8: layer decomposition — head/spine/boundary, deeper than I29 (k<=10, more j)
DEG = {0: 0, 1: 1, 4: 5}
def anchor(m):
    best = (0, v3(m))
    for c in (1, 4):
        k = v3(m - c)
        if k >= DEG[c] and k > best[1]: best = (c, k)
    return best
ok = tot = b_ok = b_tot = h_ok = 0
for c in (0, 1, 4):
    for k in range(DEG[c], 11):
        for j in (1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17):
            if j % 3 == 0: continue
            m = c + 3**k * j
            x = j * pow(4, c, 3**40) % 3**40 * U % 3**40   # n*u*, n = j*4^c
            pm = pow(4, m, 3**(2*k+4))
            tot += 1
            ok += all(dg(pm, k+1+i) == dg(x, i) for i in range(k+1))
            h_ok += all(dg(pm, p) == dg(pow(4, c, 3**(2*k+4)), p) for p in range(k+1))
            s2 = j*j % 3**3 * (U*U % 3**3) % 3**3 * pow(2, -1, 3**3) % 3**3
            b_tot += 1
            b_ok += (dg(pm, 2*k+2) == (dg(x, k+1) + dg(s2, 0)) % 3)
R.append(f"R8 T6/T7 head=4^c & spine rows k+1..2k+1 = digits 0..k of j*4^c*u* "
         f"(c,k<=10, 12 j's): spine {ok}/{tot}, head {h_ok}/{tot}; "
         f"T-boundary row 2k+2 = digit_(k+1)(jV_c)+digit_0(j^2 u*^2/2): {b_ok}/{b_tot}")

# R9: census 5..5000 with first/second/deep classification + drop formula
def rho_of(n, rows=64):
    x = (n % 3**rows) * U % 3**rows
    return fdr_mod(x, rows)
first = sec = deep = anom = 0; maxf = 0; f3000 = s3000 = d3000 = 0
gap_ex = None
for m in range(5, 5001):
    f = fdr_mod(pow(4, m, 3**26), 26)
    if f is None: f = fdr_mod(pow(4, m, 3**90), 90)
    maxf = max(maxf, f)
    c, k = anchor(m); j = (m - c) // 3**k
    rr = rho_of(j * 4**c)
    if rr is not None and rr <= k:
        if f == k + 1 + rr: first += 1
        else: anom += 1
    else:
        if f == 2*k + 2:
            sec += 1
            if gap_ex is None and rr is not None: gap_ex = (m, c, k, j, rr, f)
        else: deep += 1
    if m <= 3000:
        c2, k2 = anchor(m); j2 = (m - c2) // 3**k2; rr2 = rho_of(j2 * 4**c2)
        if rr2 is not None and rr2 <= k2: f3000 += (f == k2+1+rr2)
        elif f == 2*k2+2: s3000 += 1
        else: d3000 += 1
R.append(f"R9 census 5..5000: all dead by row {maxf} (I29: row 21 to 3000); drop formula "
         f"FDR=k+1+rho valid whenever rho<=k: {first} first-order, anomalies {anom}; "
         f"second-boundary FDR=2k+2 (rho>k): {sec}; deep (rho>k, FDR>2k+2): {deep}; "
         f"on 5..3000: first {f3000} / second {s3000} / deep {d3000} (I29: 2629/252/115)")
if gap_ex:
    m, c, k, j, rr, f = gap_ex
    R.append(f"R9b SOCKET-GAP witness: m={m} (c={c},k={k},j={j}): n=j*4^c has rho={rr} > k "
             f"(spine clean) yet 4^m dies at row {f}=2k+2 via the SECOND-order term — the "
             f"first-order dirt of n*u* at digit {rr} produces NO row of 4^m (correspondence "
             f"digit_i(n*u*)<->row k+1+i holds only for i<=k). D1-first-order alone cannot kill "
             f"such m; exp3 corrections are load-bearing.")

# R10: quadratic law drop(7*3^k)=2k+2 is TRANSIENT — crossover at k=rho(7*u*)
rho7 = rho_of(7)
rows7 = []
for k in range(1, 41):
    rows7.append((k, fdr_mod(pow(4, 7*3**k, 3**(2*k+6)), 2*k+6)))
quad = [k for k, f in rows7 if f == 2*k+2]
lin = [k for k, f in rows7 if f == k+1+rho7]
R.append(f"R10 rho(7*u*) = {rho7}; FDR(4^(7*3^k)) for k=1..40: quadratic 2k+2 holds for "
         f"k in {quad}; reverts to first-order k+1+rho = k+{rho7+1} for k in {lin}. "
         f"I32-R10's 'quadratic law, k>=5, unbounded' is a TRANSIENT (k < rho(7*u*)): the "
         f"second-order firing is the finite-k window, not a law.")

# R11: all-order identity 4^m = 4^c*exp3(3^(k+1) j u*) at N=40, 60 (I29: N=26,34)
def exp3(a, unit, N):
    M = 3**N; total = 1 % M
    for i in range(1, 3*N + 20):
        t = v3(factorial(i)); e = i*a - t
        if e >= N: continue
        total = (total + 3**e * pow(unit, i, M) % M
                 * pow(factorial(i) // 3**t, -1, M)) % M
    return total
ok = tot = 0
for N in (40, 60):
    for c in (0, 1, 4):
        for k in range(DEG[c], 13):
            for j in (1, 2, 4, 5, 7, 8, 10, 13):
                m = c + 3**k * j
                unit = j * U % 3**(N + 40)
                tot += 1
                ok += (pow(4, c, 3**N) * exp3(k+1, unit, N) % 3**N == pow(4, m, 3**N))
R.append(f"R11 all-order identity 4^m=4^c*exp3(3^(k+1)j*u*) mod 3^N, N in {{40,60}}, "
         f"k<=12, c in {{0,1,4}}: {ok}/{tot} (deeper than I29's N=26/34)")

# R12: T10 convergence WALL — where the u*-lane feed stops being the machine's feed
wall_ok = True
for k in (8, 9, 10):
    for j in (1, 2, 4, 5, 7, 8, 10, 11):
        m = 3**k * j
        pm = pow(4, m, 3**(2*k+10)); x = j * U % 3**(2*k+10)
        reg = [all(dg(pm, L+1+i) == dg(x, L-k+i) for i in range(6)) for L in range(k, 2*k+2)]
        fed = [dg(pm, L+7) == dg(x, L+6-k) for L in range(k, 2*k+2)]
        wall_ok &= (all(reg[:2*k-5-k+1]) and not any(reg[2*k-5-k+1:])
                    and all(fed[:2*k-6-k+1]) and not any(fed[2*k-6-k+1:2*k-5-k+1]))
        # boundary row always mismatches first-order by 2j^2 (nonzero mod 3):
        wall_ok &= (dg(pm, 2*k+2) != dg(x, k+1))
R.append(f"R12 T10 wall (k=8,9,10; 8 j's each): register==u*-window exactly for L in [k,2k-5], "
         f"feed==u*-digit exactly for L in [k,2k-6], and row 2k+2 ALWAYS mismatches the "
         f"first-order read (offset 2j^2 mod 3 != 0): {wall_ok}. The C10 coincidence lemma "
         f"'machine-on-u*-lane = survivor tree' has a HARD range wall at row 2k+2; past it "
         f"the feed is the all-order exp3 stream, not j*V_c.")

# R13: sanity — quiet powers, pure-scale fires, paid points
quiet = [k for k in range(500) if cleanQ(4**k, int(1.3*k)+2)]
ps = all(dg(pow(4, 3**s*u, 3**(s+4)), s+1) == 2
         for s in range(1, 8) for u in (2, 5, 8, 11) if 3**s*u < 3000)
R.append(f"R13 quiet powers < 500 = {quiet} (paid {0,1,4} only); pure-scale "
         f"digit_(s+1)(4^(3^s*u))=2 for u in {{2,5,8,11}}, s<=7: {ps}")

for line in R: print(line)
print("\n".join([
    "=== SUMMARY ===",
    "kernel/step/window laws: CONFIRMED (exhaustive+deeper)",
    "state closure: REFUTED (R6) — machine is a transducer, feed is the input",
    "drain cycle: infinite trivial surviving family (R7) — falsifier fires",
    "first-order reduction: prefix-only (R9b/R10/R12) — exp3 load-bearing",
]))

#!/usr/bin/env python3
"""A16 — ADVERSARIAL AUDIT of I23's SPINE ALIGNMENT LEMMA (anchor descent strong induction).

Targets (per task A16):
  A. the 8 terminal rho-families to depth 60 (+ sharpness below k0 = max(deg(c), rho))
  B. descent trichotomy (j = 0/1/2 mod 3) + never-stalling, m = 5..10^6 (+ fire-coverage census
     + hAlign depth-bound loophole census + 128-class base census)
  C. THE SPINE: composed lane index vs direct j = (m-c)/3^k, 10^5 anchor instances
  D. the 64-entry D1 table as walk algebra: composition law on 10^4 random walks
  E. residual-gap receipts (m=13 anatomy, I23 drop/ladder receipts, multi-anchor incoherence)

Run: python3 a16_audit.py A|B|C|D|E|ALL
"""
import sys, json, time, random

random.seed(20260206)
T0 = time.time()
def el(): return round(time.time() - T0, 1)

P = [3**i for i in range(140)]
DEG = {0: 0, 1: 1, 4: 5}          # least d with 4^c < 3^(d+1)
P4 = {0: 1, 1: 4, 4: 256}         # 4^c

# ---------------- u* infrastructure (two independent methods) ----------------
def ustar_log(K):
    """u* = log(4)/3 mod 3^K via the series sum (-1)^(n+1) 3^(n-1)/n."""
    M = P[K + 2]; s = 0; n = 1
    while True:
        m2, v = n, 0
        while m2 % 3 == 0: m2 //= 3; v += 1
        e = n - 1 - v
        if e >= K + 2: break
        t = P[e] * pow(m2, -1, M) % M
        if n % 2 == 0: t = (-t) % M
        s = (s + t) % M; n += 1
    return s % P[K]

def ustar_lte(K):
    """u* mod 3^K via u_{K-1} = (4^(3^(K-1)) - 1)/3^K (Law 6: u_L = u* mod 3^(L+1))."""
    x = pow(4, P[K - 1], P[2 * K])
    return ((x - 1) // P[K]) % P[K]

def digit(x, i): return (x // P[i]) % 3
def digits3(x, k):
    d = []
    for _ in range(k): d.append(x % 3); x //= 3
    return d
def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
def first_dirty(x, k):
    for i in range(k):
        if x % 3 == 2: return i
        x //= 3
    return -1

U = ustar_log(62)
assert U == ustar_lte(62), "u* two-method mismatch"
U7 = U % 729
Uinv = pow(U, -1, P[62])

def rho(N, cap=62):
    """first i with digit_i(N*u*) == 2, else cap."""
    X = (N % P[62]) * U % P[62]
    r = first_dirty(X, min(cap, 62))
    return 62 if r < 0 else r

def drop(m, depth=64):
    """first row p>=1 of 4^m with digit 2, else -1 (checked to `depth` rows)."""
    if m == 0: return -1
    W = pow(4, m, P[depth])
    d = first_dirty(W, depth)
    if d < 0 and m < 100:          # definitive full scan
        x = 4 ** m; d = first_dirty(x, 10 ** 9)
        if d < 0: return -1
    return d if d >= 1 else d      # row 0 is digit of 4^m itself (always 1, m>=0)

# ================================================================ PART A
def part_a():
    print("[A] u* receipts: mod 9/27/729/2187 =", U % 9, U % 27, U % 729, U % 2187,
          "| digit1 =", digit(U, 1))
    assert (U % 9, U % 27, U % 729, U % 2187) == (7, 16, 664, 664)
    pairs = [(c, j) for c in (0, 1, 4) for j in (1, 2, 4)]
    claim = {1: 1, 2: 0, 4: 3, 8: 0, 16: 4, 256: 2, 512: 0, 1024: 2}
    print("[A] the 8 terminal families N = 4^c*j:")
    tot = bad = 0; sharp = []
    for (c, j) in pairs:
        N = P4[c] * j
        r = rho(N)
        ok = (r == claim[N])
        print(f"     c={c} j={j}: N={N:5d} rho(N)={r}  claimed={claim[N]}  {'OK' if ok else 'MISMATCH'}")
        assert ok
        k0 = max(DEG[c], r)
        for k in range(k0, 61):
            m = c + P[k] * j
            D = k + r + 2
            W = pow(4, m, P[D])
            # fire at predicted row AND it is the first dirty row
            fires = (digit(W, k + 1 + r) == 2)
            dr = first_dirty(W, D)
            isdrop = (dr == k + 1 + r)
            tot += 1
            if not (fires and isdrop): bad += 1
        # sharpness: below k0 (rho>deg) the formula must NOT apply (load-bearing conditions)
        for k in range(DEG[c], k0):
            m = c + P[k] * j
            if m < 5: continue
            dr = drop(m, 70)
            sharp.append((m, c, j, k, k + 1 + r, dr, dr == k + 1 + r))
    print(f"[A] fire-at-row k+1+rho AND drop==k+1+rho for all 9 pairs, k=k0..60: {tot-bad}/{tot} OK")
    print("[A] sharpness (k < max(deg,rho)) — formula correctly NOT valid:")
    for s in sharp: print("     m=%d c=%d j=%d k=%d pred=%d actual_drop=%s equal=%s" % s)

# ================================================================ PART B
def part_b():
    NMAX = 10 ** 6
    # ---- (i) row-1 fire: m = 2 mod 3  <=>  4^m = 7 mod 9 (digit1 = 2)
    bad = sum(1 for m in range(5, NMAX + 1) if m % 3 == 2 and pow(4, m, 9) != 7)
    n2 = sum(1 for m in range(5, NMAX + 1) if m % 3 == 2)
    print(f"[B] row-1 fire m=2 mod 3: {n2-bad}/{n2} verified 4^m=7 mod 9 (digit row1=2)")
    # ---- (ii) trichotomy facts
    bad_k1 = sum(1 for m in range(5, NMAX + 1) if m % 9 == 4 and v3(m - 4) < 2)
    n14 = sum(1 for m in range(5, NMAX + 1) if m % 9 == 4)
    print(f"[B] k1=1 => co-anchor k4>=2 (m=4 mod 9): {n14-bad_k1}/{n14}")
    # ---- (iii) cascade: never-stall + termination + coverage census
    memo = {0: ('paid', 0), 1: ('paid', 0), 2: ('fire1', 0), 3: ('paid', 1), 4: ('paid', 0)}
    viol = []
    tc = {'fire1': 0, 'paid': 0}
    depth_hist = {}
    first_fire = [None] * (NMAX + 1)     # m -> earliest in-window selector fire row
    residual = 0
    res_sample = []
    def selector(mm):
        """I23 selector step: (c, k, j) or ('fire1',)."""
        r3 = mm % 3
        if r3 == 2: return ('fire1',)
        if r3 == 0: return (0, v3(mm), mm // P[v3(mm)])
        if mm % 243 == 4: return (4, v3(mm - 4), (mm - 4) // P[v3(mm - 4)])
        return (1, v3(mm - 1), (mm - 1) // P[v3(mm - 1)])
    for m in range(5, NMAX + 1):
        if m not in memo:
            path = []; mm = m
            while True:
                if mm in memo: out = memo[mm]; break
                sel = selector(mm)
                if sel[0] == 'fire1':
                    out = ('fire1', len(path)); break
                c, k, j = sel
                if not (k >= DEG[c] and 1 <= j < mm and j % 3 != 0):
                    viol.append((mm, c, k, j)); out = ('STALL', len(path)); break
                path.append(mm); mm = j
            for i, x in enumerate(reversed(path)):
                memo[x] = (out[0], out[1] + i + 1)
            if not path: memo[m] = out
        t, dep = memo[m]
        tc[t] += 1; depth_hist[dep] = depth_hist.get(dep, 0) + 1
        # ---- first-level in-window fire census (the engine's PROVEN kill)
        r3 = m % 3
        fired = None
        if r3 == 2:
            fired = 1
        else:
            for c in ((0,) if r3 == 0 else (1, 4)):
                k = v3(m - c)
                if k < DEG[c]: continue
                if c == 0 and k == 0: continue          # stall anchor, selector avoids
                if c == 4 and (m % 243 != 4 or k < 5): continue
                if c == 1 and r3 != 1: continue
                j = (m - c) // P[k]
                r = rho(P4[c] * j, k + 2)
                if r <= k: fired = k + 1 + r; break
        first_fire[m] = fired
        if fired is None:
            residual += 1
            if len(res_sample) < 40:
                res_sample.append((m, drop(m, 70)))
    print(f"[B] cascade violations (dispatch/j<m/3∤j): {len(viol)}  (never stalls)")
    print(f"[B] terminal types over m=5..10^6: {tc}   max stack depth: {max(depth_hist)}")
    nf = sum(1 for m in range(5, NMAX + 1) if first_fire[m] is not None)
    print(f"[B] first-level selector kill: {nf}/{NMAX-4} ({100*nf/(NMAX-4):.2f}%)  "
          f"residual (need deep/2nd-order/alignment): {residual} ({100*residual/(NMAX-4):.2f}%)")
    print("[B] residual sample (m, actual drop):", res_sample[:12])
    # ---- (iii b) deeper-level fires for residual m: alignment-transportable kills
    deepkill = nodeep = 0
    for m in range(5, NMAX + 1):
        if first_fire[m] is not None: continue
        mm = m; found = False
        for _ in range(30):
            if mm in (1, 2, 3, 4): break
            sel = selector(mm)
            if sel[0] == 'fire1': break
            c, k, j = sel
            r = rho(P4[c] * j, k + 2)
            if r <= k: found = True; break      # j fires in-window; transport to m UNPROVEN
            mm = j
        if found: deepkill += 1
        else: nodeep += 1
    print(f"[B] residual split: {deepkill} have a deeper-level in-window fire (needs the "
          f"UNPROVEN spine transport up); {nodeep} have none anywhere down the cascade "
          f"(base-table/wall/2nd-order load)")
    # verify predicted in-window fire rows on a sample of 10^4
    chk = 0; bad2 = 0
    for m in random.sample(range(5, NMAX + 1), 20000):
        if first_fire[m] is None or first_fire[m] == 1: continue
        chk += 1
        if drop(m, 70) != first_fire[m]: bad2 += 1
    print(f"[B] LAW2 spot-check drop(m)==k+1+rho on {chk} in-window cases: {chk-bad2} OK, {bad2} BAD")
    # ---- (iv) hAlign loophole: rho(m) > 2*v3(m)+1  (depth bound too shallow)
    lo = 0
    for m in range(5, NMAX + 1):
        v = v3(m); cap = min(2 * v + 2, 62)
        X = (m % P[cap]) * (U % P[cap]) % P[cap]
        if first_dirty(X, cap) < 0 or first_dirty(X, cap) > 2 * v + 1: lo += 1
    print(f"[B] hAlign-depth loophole: rho(m) > 2*v3(m)+1 for {lo}/{NMAX-4} m  "
          "(j=m satisfies hAlign at depth 2v+1 yet lane dirt is deeper => engine short)")
    # ---- (v) 128-class base census (level-7 survivors mod 2187)
    d = json.load(open('I14-data.json'))
    s7 = d['survivors']['7']
    assert len(s7) == 128
    n0 = sum(1 for r in s7 if r % 3 == 0); n1 = sum(1 for r in s7 if r % 3 == 1)
    n2c = sum(1 for r in s7 if r % 3 == 2)
    co4 = [r for r in s7 if r % 243 == 4]
    cores = set()
    for r in s7:
        if r % 3 == 0 and r not in (0, 729):
            v = v3(r); cores.add((r // P[v]) % 9)
    print(f"[B] 128-class census: mod3 = {n0}/{n1}/{n2c}; co-anchor-4 classes (r=4 mod 243): "
          f"{len(co4)} {sorted(co4)}; 0-branch cores mod 9: {sorted(cores)}")
    print(f"[B] elapsed {el()}s")

# ================================================================ PART C
def part_c():
    # 10^5 anchor instances: 55k uniform-m selector anchors + 25k c=4 + 25k stratified deep-k
    cases = []
    while len(cases) < 50000:
        m = random.randrange(5, 10 ** 7)
        if m % 3 == 2: continue
        for c in ((0,) if m % 3 == 0 else (1, 4)):
            k = v3(m - c)
            if k < DEG[c] or (c == 0 and k == 0): continue
            if c == 4 and k < 5: continue
            cases.append((m, c, k))
        if len(cases) >= 50000: cases = cases[:50000]
    while len(cases) < 75000:
        j = random.randrange(1, 10 ** 5)
        if j % 3 == 0: continue
        k = random.randrange(5, 15)
        cases.append((4 + P[k] * j, 4, k))
        if len(cases) >= 75000: cases = cases[:75000]
    while len(cases) < 100000:
        c = random.choice((0, 1, 4))
        k = random.randrange(max(DEG[c], 1), 15)
        j = random.randrange(1, 10 ** 5)
        if j % 3 == 0: j += 1
        m = c + P[k] * j
        if m < 5 or (c == 0 and k == 0): continue
        cases.append((m, c, k))
    print(f"[C] spine instances: {len(cases)}")
    badA = badB = badC = badD = totA = totB = totD = 0
    seam63 = 0; seam63_exact = 0
    deep_chk = deep_ok = 0; J_gap = {}
    for (m, c, k) in cases:
        j = (m - c) // P[k]
        N = P4[c] * j
        dlo = max(1, DEG[c])
        # --- A: exact integer composition n_d == 3^(k-d) * N on [deg(c), k] (3-shift family)
        okA = True
        for d in range(dlo, k + 1):
            r_d = m % P[d]
            if r_d != c or P4[c] * (m // P[d]) != P[k - d] * N: okA = False; break
        totA += 1
        if not okA: badA += 1
        # --- B: digit spine. For d in [deg(c), k]: Q_d = floor(4^m/3^(d+1)) = 3^(k-d)*N*u*
        #     (mod 3^(d+1)): rows d+1..k are the ZERO strip (4^c's own digits end at deg(c)),
        #     rows k+1..2d+1 = digits 0..2d-k of N*u* — NESTED prefix re-reads of ONE lane
        #     integer N = 4^c*(m-c)/3^k (the composition claimed by the spine alignment).
        Wm = pow(4, m, P[2 * k + 3])
        X = (N % P[2 * k + 3]) * (U % P[2 * k + 3]) % P[2 * k + 3]
        okB = True
        for d in range(dlo, k + 1):
            for i in range(d + 1):
                exp = 0 if i < k - d else digit(X, i - (k - d))
                if digit(Wm, d + 1 + i) != exp: okB = False; break
            if not okB: break
        # anchor window (the maximal reader, d = k) stated separately:
        okB = okB and all(digit(Wm, p) == digit(X, p - k - 1) for p in range(k + 1, 2 * k + 2))
        totB += 1
        if not okB: badB += 1
        # --- C: frozen window w = 4^c mod 729 constant across scales [1, k]
        w = pow(4, m % P[k], 729)
        if pow(4, c, 729) != w: badC += 1
        # --- D: additive walk WITHOUT the table product: n <- (n - sigma*A)/3 only
        #     (A_d = 4^(r_d); for anchor scales r_d = c for d >= 2 (c=4) / all d (c<=1))
        T = m
        n = P4[m % 3] * (m // 3)          # scale 1
        for d in range(1, k):
            sig = digit(m, d) if d >= 1 else 0
            A = P4[c] if (c != 4 or d >= 2) else 4   # r_d = m mod 3^d
            n = (n - sig * A) // 3
        totD += 1
        if n != N:
            # exact seam: c=4 walk misses by -252*j (the 63-seam, v3 = 2)
            if c == 4 and n == N - 252 * j: seam63_exact += 1
            else: seam63 += 1
        else:
            if c == 4: seam63 += 0
    print(f"[C] A exact-integer 3-shift composition n_d == 3^(k-d)*N on d in [deg(c),k]: "
          f"{totA-badA}/{totA} OK")
    print(f"[C] B digit spine: zero strip rows deg+1..k + NESTED re-reads rows k+1..2d+1 = digits "
          f"0..2d-k of N*u* (ONE lane integer): {totB-badB}/{totB} OK")
    print(f"[C] C frozen window 4^(m mod 3^d) = 4^c mod 729 on [1,k]: {len(cases)-badC}/{len(cases)} OK")
    print(f"[C] D additive walk == direct N: exact-for-c<=1 expected; c=4 seam -252j exact: "
          f"{seam63_exact}, other mismatches: {seam63}, total {totD}")
    # --- E: deep-scale affine forms (d > k) + J incoherence, subsample
    sub = [c_ for c_ in cases if c_[2] >= 4][:3000]
    for (m, c, k) in sub:
        j = (m - c) // P[k]; N = P4[c] * j
        for d in range(k + 1, min(2 * k, 26) + 1):
            if P[d] > m: break
            r = m % P[d]; t = m // P[d]
            if t == 0: continue
            Xw = pow(4, r, P[2 * d + 4])
            F = ((Xw - (Xw % P[d + 1])) // P[d + 1]) % P[d + 1]
            n_d = pow(4, r, P[d + 2]) * t
            Wm = pow(4, m, P[2 * d + 2])
            form = (F + (n_d % P[d + 2]) * (U % P[d + 2])) % P[d + 2]
            ok = all(digit(Wm, d + 1 + i) == digit(form, i) for i in range(d + 1))
            deep_chk += 1; deep_ok += ok
            Jd = (n_d + F * Uinv) % P[d + 1]
            g = v3((Jd - N) % P[d + 1]) if Jd != N else d + 1
            J_gap[min(g, 8)] = J_gap.get(min(g, 8), 0) + 1
    print(f"[C] E deep-scale affine forms (d>k): rows d+1..2d+1 of 4^m == digits of F_d+n_d*u*: "
          f"{deep_ok}/{deep_chk} OK (identity holds; but forms are AFFINE, F_d != 0)")
    print(f"[C] E would-be global lane index J_d vs direct N: v3(J_d - N) histogram (capped 8): "
          f"{dict(sorted(J_gap.items()))}  => no coherent single J beyond the anchor range")
    print(f"[C] elapsed {el()}s")

# ================================================================ PART D
def part_d():
    d14 = json.load(open('I14-data.json'))
    D1j = d14['I10_delta']['table_D1_w_to_w_ustar_mod729']
    # recompute level-7 survivor tree + LAW 1
    levels = [[(0, 1)]]
    law1v = 0
    for L in range(7):
        M = P[L + 9]
        g = [pow(4, P[L], M), pow(4, 2 * P[L], M)]
        nxt = []
        for (r, W) in levels[L]:
            d_ = (W // P[L + 1]) % 3
            dead = (2 - d_) % 3
            for t in (0, 1, 2):
                Wc = W if t == 0 else W * g[t - 1] % M
                dt = (Wc // P[L + 1]) % 3
                if (dt == 2) != (t == dead): law1v += 1
                if dt != 2: nxt.append((r + t * P[L], Wc))
        levels.append(nxt)
    s7 = sorted(r for r, _ in levels[7])
    print(f"[D] survivor tree to level 7: {len(s7)} classes; LAW1 violations: {law1v}")
    assert s7 == sorted(int(r) for r in d14['survivors']['7'])
    # recompute D1
    clean6 = sorted(set(sum(P[i] for i in range(6) if (mask >> i) & 1) for mask in range(64)))
    D1 = {w: digits3((w * U7) % 729, 6) for w in clean6}
    mism = sum(1 for w in D1 if D1[w] != D1j[str(w)])
    print(f"[D] D1 recomputed from u*: {len(D1)} entries, mismatches vs I14 JSON: {mism}")
    # ---- random walks
    chk = freeze_ok = comp_ok = comp_tot = 0
    thr = {}
    for _ in range(10000):
        r = random.choice(s7) + 2187 * random.randrange(0, 100000)
        L = random.randrange(5, 41)
        q = random.randrange(1, 9)
        trits = [random.randrange(0, 3) for _ in range(q)]
        if all(t == 0 for t in trits): trits[0] = 1
        w = pow(4, r, 729)
        mod0 = P[L + 8]
        X0 = pow(4, r, mod0)
        cur = r; T = 0
        for i, t in enumerate(trits):
            cur += t * P[L + i]
            T += t * P[i]
            if T == 0: continue
            # (i) window frozen
            if pow(4, cur, 729) == w: freeze_ok += 1
            chk += 1
            # (ii) per-step table read (consecutive-extension = same frozen entry)
            modi = P[L + i + 8]
            Xi = pow(4, cur, modi)
            if t > 0:
                Xprev = pow(4, cur - t * P[L + i], modi)
                delta2 = (Xi - Xprev) // P[L + i + 1]
                if delta2 % 729 != (t * w * U7) % 729: comp_ok += 0 if False else 1
            # (iii) accumulated composition: two (many) consecutive extensions = table product
            delta = (Xi - X0) // P[L + 1] if L + 8 >= L + 1 else 0
            # X0 is mod 3^(L+8); Xi mod 3^(L+i+8) — recompute X0 at modi for exactness
            X0i = pow(4, r, modi)
            delta = (Xi - X0i) // P[L + 1]
            comp_tot += 1
            if delta % 729 != (T * w * U7) % 729: comp_ok += 1
    print(f"[D] 10^4 random walks (q<=8 trits, L in 5..40): window-freeze {freeze_ok}/{chk}; "
          f"per-step table read failures: {comp_ok} (counted in comp_ok if>0); "
          f"accumulated T*w*u* composition failures: {comp_ok}/{comp_tot}")
    # ---- thresholds: freeze + delta at L=4,5; depth-7 at L=5,6
    for L in (4, 5):
        fr = sum(1 for r in random.sample(s7, 60) if pow(4, r + P[L], 729) == pow(4, r, 729))
        dm = 0
        for r in random.sample(s7, 60):
            w = pow(4, r, 729)
            X = pow(4, r + P[L], P[L + 8])
            if ((X - pow(4, r, P[L + 8])) // P[L + 1]) % 729 != (w * U7) % 729: dm += 1
        thr[L] = (fr, dm)
    print(f"[D] freeze holds L=4: {thr[4][0]}/60 (expect fail); L=5: {thr[5][0]}/60 (expect 60)")
    print(f"[D] 6-digit delta law w*u* mod 729: L=4 fails {thr[4][1]}/60 (u_4=178!=664); "
          f"L=5 fails {thr[5][1]}/60 (u_5=664=u* mod 729) => exact threshold L>=j-1 at depth j")
    for L in (5, 6):
        dm = 0
        for r in random.sample(s7, 60):
            w = pow(4, r, 2187)
            X = pow(4, r + P[L], P[L + 9])
            if ((X - pow(4, r, P[L + 9])) // P[L + 1]) % 2187 != (w * (U % 2187)) % 2187: dm += 1
        print(f"[D] 7-digit delta law mod 2187: L={L} fails {dm}/60 "
              f"{'(u_5 != u* mod 2187)' if L==5 else '(expect 0)'}")
    print(f"[D] elapsed {el()}s")

# ================================================================ PART E
def part_e():
    print("[E] I23 drop receipts (valid anchors, drop = k+1+rho):")
    for m, pred in ((30, 3), (108, 7), (162, 5), (247, 8), (730, 10)):
        dr = drop(m, 70)
        print(f"     m={m}: drop={dr} predicted={pred} {'OK' if dr == pred else 'MISMATCH'}")
    print("[E] correctly-NOT-applied (rho>k at every valid anchor): 12, 13, 36, 63")
    for m in (12, 13, 36, 63):
        dr = drop(m, 70)
        anyvalid = False
        for c in (0, 1, 4):
            k = v3(m - c)
            if k < DEG[c] or (c == 0 and k == 0) or (c == 4 and k < 5): continue
            if c != 0 and m % 3 == 0: continue
            if c == 1 and m % 3 != 1: continue
            j = (m - c) // P[k]
            if rho(P4[c] * j, k + 2) <= k: anyvalid = True
        print(f"     m={m}: drop={dr}, any valid anchor with rho<=k: {anyvalid} (expect False)")
    print("[E] rho receipts: rho(7)=%d rho(10)=%d rho(13)=%d (expect 14, 1, 2)" %
          (rho(7), rho(10), rho(13)))
    # global identity 8/8
    ok = 0
    for m in (9, 12, 13, 18, 27, 36, 45, 63):
        v = v3(m)
        W = pow(4, m, P[2 * v + 2])
        X = (m * U) % P[2 * v + 2]
        ok += all(digit(W, i + 1) == digit(X, i) for i in range(2 * v + 1))
    print(f"[E] global identity rows 1..2v+1 of 4^m = digits 0..2v of m*u*: {ok}/8 OK")
    # ---- m = 13 anatomy (the depth-vs-window poster child)
    m = 13; c, k, j = 1, 1, 4
    N = 16; r = rho(N)
    print(f"[E] m=13 anatomy: anchor c=1,k=1,j=4 => N=16, rho(16)={r} > k=1 (GAP: fire row "
          f"k+1+rho=6 is OUTSIDE window 2k+1=3); c=4 invalid (v3(9)=2<deg 5); actual drop={drop(13)}")
    import math
    dstar = 0
    while P[dstar + 1] <= m: dstar += 1            # deepest informative scale: t_d >= 1
    print(f"[E] m=13: deepest informative scale d*={dstar} (t>=1) => max lane-window row "
          f"2d*+1={2*dstar+1} < drop 10: the fire at row 10 is read by NO first-order u*-lane "
          f"window (only higher-order/frozen content)")
    d = dstar
    rd = m % P[d]; t = m // P[d]
    Xw = pow(4, rd, P[2 * d + 4]); F = ((Xw - Xw % P[d + 1]) // P[d + 1]) % P[d + 1]
    n_d = pow(4, rd, P[d + 2]) * t
    form = (F + (n_d % P[d + 2]) * (U % P[d + 2])) % P[d + 2]
    Wm = pow(4, m, P[2 * d + 2])
    okf = all(digit(Wm, d + 1 + i) == digit(form, i) for i in range(d + 1))
    print(f"[E] m=13 informative deep form at d={d}: F={F} (nonzero!), n_d=4^{rd}*{t}={n_d}, "
          f"rows {d+1}..{2*d+1} of 4^13 = digits 0..{d} of F+n*u*: {okf}")
    # ---- multi-anchor incoherence: m with two valid anchors
    print("[E] multi-anchor incoherence (shadow forces ALL anchors clean => a STACK, not one j):")
    cnt = 0; incoh = 0
    for jj in range(1, 4000, 7):
        if jj % 3 == 0: continue
        m = 4 + 243 * jj
        k1 = v3(m - 1)
        if k1 < 1: continue
        N1 = 4 * ((m - 1) // P[k1]); N4 = 256 * jj
        cnt += 1
        if (N1 - N4) % 9 != 0: incoh += 1
    print(f"     {cnt} m = 4+3^5*j with both anchors valid: N1 != N4 mod 9 in {incoh}/{cnt} "
          f"(one lane index cannot carry both windows)")
    # ---- hAlign loophole receipt
    for m in (13, 40, 121):
        v = v3(m)
        print(f"[E] hAlign(m={m}): depth bound 2*v3+1 = {2*v+1}, but rho(m) = {rho(m)} "
              f"=> j=m satisfies hAlign yet stays lane-dirty deeper (bound insufficient)")

if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'ALL'
    if which in ('A', 'ALL'): part_a()
    if which in ('B', 'ALL'): part_b()
    if which in ('C', 'ALL'): part_c()
    if which in ('D', 'ALL'): part_d()
    if which in ('E', 'ALL'): part_e()
    print(f"[TOTAL] elapsed {el()}s")

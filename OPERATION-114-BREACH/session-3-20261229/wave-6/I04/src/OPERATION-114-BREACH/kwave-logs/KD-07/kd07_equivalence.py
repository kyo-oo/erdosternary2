#!/usr/bin/env python3
"""KD-07 — THE EQUIVALENCE THEOREM (window = Bridge-A): machine verification.

M1 = chart-window machine  (Theorems I/II, all-scale form: H_t = h_t + 4^{a_t} j_t u*)
M2 = carry-window machine  (four-term first-2 window automaton on the base n = 4^m)
Q  = Navigation-quotient system (T = 4^a Q_s(j), A08 Theorem 1)

DICTIONARY under test (scale by scale, K = 3m+eps, n = 4^m, X = 4^K = 4^eps n^3):
  (W1) a_t = 3*rho_t + eps,  j_t = floor(m / 3^(t-1)),  rho_t = m mod 3^(t-1)
  (W2) 4^eps * n_t^3  ==  4^{a_t}   (mod 3^t)
  (W3) w_t == sigma_t + n_t * j_t * u*   (mod 3^t),  sigma_t = floor(4^{rho_t} / 3^t)
  (W4) window numbers coincide: groundspill + V_t == h_t + 4^{a_t} Q_t(j_t)  (both = tail N_t)
  (W5) all three machines read the same rows t+1..2t+2 of X
  (W6) at t = p = first2(n): forced seed 2, and the constraint systems coincide.

Run: /home/z/.venv/bin/python3 kd07_equivalence.py  (exact big-int; no floats)
"""
import sys
from math import comb

LOG = []
def log(*a):
    s = " ".join(str(x) for x in a)
    LOG.append(s); print(s, flush=True)

NPASS = [0]; NFAIL = [0]; FAILS = []
def ck(name, cond, detail=""):
    if cond:
        NPASS[0] += 1; return True
    NFAIL[0] += 1; FAILS.append((name, str(detail)[:200]))
    log("  FAIL:", name, "|", str(detail)[:200]); return False

# ---------------- toolkit ----------------
def dp(x, p): return (x // 3**p) % 3
def dl(x, n):
    r = []
    for _ in range(n):
        r.append(x % 3); x //= 3
    return r
def quiet(X):
    while X:
        if X % 3 == 2: return False
        X //= 3
    return True
def first2(X):
    p = 0
    while dp(X, p) != 2: p += 1
    return p
def tmax(K):
    t = 0
    while 3**(t+1) <= K: t += 1
    return t

_uc = {}
def ustar(N):
    """u* = log(4)/3 mod 3^N via the banked series (SHARED-CONTEXT #5)."""
    if N in _uc: return _uc[N]
    M = 3**N; u = 0
    for k in range(1, 3*N + 15):
        kk = k; v = 0
        while kk % 3 == 0: kk //= 3; v += 1
        e = k - 1 - v
        if e >= N: continue
        t = pow(3, e, M) * pow(kk, -1, M) % M
        u = (u + t) % M if k % 2 == 1 else (u - t) % M
    _uc[N] = u
    return u

# ---------------- R0: toolkit self-test ----------------
log("== R0: toolkit self-test (u* series vs banked constants + LTE rungs) ==")
ck("R0.ustar mod 3^20 == 235352482", ustar(20) == 235352482, ustar(20))
ck("R0.ustar digits [1,2,1,0,2,2,0,1,0,2,1,2]", dl(ustar(12), 12) == [1,2,1,0,2,2,0,1,0,2,1,2], dl(ustar(12),12))
lte_ok = 0
for N in range(3, 21):
    c = ((pow(4, 3**(N-1), 3**(2*N)) - 1) // 3**N) % 3**N   # c_{N-1} = Q_{N-1}(1) mod 3^N
    if c == ustar(N): lte_ok += 1
ck("R0.u* == LTE rung Q_{N-1}(1) mod 3^N, N=3..20 (18 checks)", lte_ok == 18, lte_ok)

# ---------------- the three machines ----------------
def hmod(a, s, nd):
    """h = floor(4^a / 3^(s+1)) reduced mod 3^nd (A08 spill)."""
    R = pow(4, a, 3**(s+1+nd))
    r = pow(4, a, 3**(s+1))
    return ((R - r) // 3**(s+1)) % 3**nd

def m1_window(a, s, j):
    """M1-linear: spine digits 0..s of H = h + 4^a*j*u* (mod 3^(s+2)) + boundary digit.
    Returns (spine list, boundary or None, H mod 3^(s+2))."""
    N = s + 2; M = 3**N
    H = (hmod(a, s, N) + pow(4, a, M) * (j % M) % M * ustar(N)) % M
    spine = dl(H, s+1)
    boundary = None if j % 3 == 0 else (dp(H, s+1) + 2) % 3
    return spine, boundary, H

def q_window(a, s, j, nd):
    """Q-system: digits 0..nd-1 of N = h + 4^a*Q_s(j)  (= rows s+1..s+nd of 4^K)."""
    Md = 3**nd
    Q = ((pow(4, (3**s)*j, 3**(s+1+nd)) - 1) // 3**(s+1)) % Md
    Nn = (hmod(a, s, nd) + pow(4, a, Md) * Q) % Md
    return dl(Nn, nd)

def m2_readout(nt, wt, t, eps, nrows):
    """M2 automaton: X = 4^eps*(nt + 3^t wt)^3 by digit-wise four-term carry addition.
    Terms: ground 4^eps nt^3 @0, seed 4^eps nt^2 wt @(t+1), term3 4^eps nt wt^2 @(2t+1),
    term4 4^eps wt^3 @(3t).  Returns (digits rows 0..nrows-1, carries into each row)."""
    coefs = [(4**eps)*nt**3, (4**eps)*nt*nt*wt, (4**eps)*nt*wt*wt, (4**eps)*wt**3]
    offs = [0, t+1, 2*t+1, 3*t]
    streams = [dl(c, nrows - o) if nrows > o else [] for (c, o) in zip(coefs, offs)]
    out = []; carry = 0; carries = []
    for r in range(nrows):
        ssum = carry
        for ds, o in zip(streams, offs):
            i = r - o
            if 0 <= i < len(ds): ssum += ds[i]
        out.append(ssum % 3); carry = ssum // 3; carries.append(carry)
    return out, carries

def referee_row(K, r):
    return pow(4, K, 3**(r+1)) // 3**r % 3

def referee_rows(K, r0, r1):
    return [referee_row(K, r) for r in range(r0, r1+1)]

# ---------------- R1: M1 window law, all scales, kill exponents + roof witnesses ----------------
log("== R1: M1 all-scale window law (spine + reversal) on kill exponents and roof witnesses ==")
R1K = [6,7,9,10,12,13,15,16,28,55,82,567,12729]
r1_spine = 0; r1_bound = 0; r1_illegal = 0
for K in R1K:
    L = tmax(K)
    for t in range(0, L+1):
        a = K % 3**t; j = K // 3**t
        spine, boundary, H = m1_window(a, t, j)
        if pow(4, a, 3**(t+1)) != pow(4, a, 3**(t+1)) or 4**a >= 3**(t+1) if a < 400 else False:
            pass
        if a < 400 and 4**a >= 3**(t+1): r1_illegal += 1
        ref = referee_rows(K, t+1, 2*t+1)
        ck("R1.spine K=%d t=%d" % (K, t), spine == ref, (spine, ref))
        r1_spine += 1
        if j % 3 != 0:
            ck("R1.boundary K=%d t=%d" % (K, t), boundary == referee_row(K, 2*t+2), (boundary, referee_row(K,2*t+2)))
            r1_bound += 1
log("R1: %d spine windows, %d reversal rows, %d windows at illegal (spill) anchors — all checked" % (r1_spine, r1_bound, r1_illegal))

# ---------------- R2-R4: the m-sample, both faces, scale-by-scale ----------------
log("== R2/R3/R4: dictionary + three-system window agreement, m=2..150, faces eps=1 (K=3m+1) and eps=0 (K=3m) ==")
M_LO, M_HI = 2, 150
regimes = {"A": 0, "B": 0, "C": 0, "degenerate": 0}
c_chart = c_dict_nt = c_dict_ground = c_dict_w = c_dict_seed = 0
c_fourterm = c_forcedseed = c_seedrow = c_subseed = 0
c_m2win = c_m1spine = c_m1bound = c_qwin = 0
c_pred = 0
c_m2only = 0
depth_extra = []
quiet_bases = []
for m in range(M_LO, M_HI+1):
    n = 4**m
    if quiet(n):
        quiet_bases.append(m); regimes["degenerate"] += 1
        continue
    p = first2(n)
    for eps in (1, 0):
        K = 3*m + eps
        L = tmax(K)
        n0 = n % 3**p; w = n // 3**p
        # four-term exact identity
        c0 = (4**eps)*n0**3; c1 = (4**eps)*n0*n0*w; c2 = (4**eps)*n0*w*w; c3 = (4**eps)*w**3
        ck("R2.fourterm m=%d eps=%d" % (m, eps),
           (4**eps)*n**3 == c0 + c1*3**(p+1) + c2*3**(2*p+1) + c3*3**(3*p))
        c_fourterm += 1
        # forced seed at scale p (and un-forced below)
        ck("R2.forcedseed m=%d eps=%d" % (m, eps), c1 % 3 == 2, c1 % 3)
        c_forcedseed += 1
        if p >= 2:
            sub_ok = all(((4**eps)*(n % 3**t)**2 * (n // 3**t)) % 3 in (0, 1) for t in range(1, p))
            ck("R2.subseed m=%d eps=%d" % (m, eps), sub_ok); c_subseed += 1
        # seed-row law
        ck("R2.seedrow m=%d eps=%d" % (m, eps),
           dp((4**eps)*n**3, p+1) == (dp((4**eps)*n0**3, p+1) + 2) % 3)
        c_seedrow += 1
        # dictionary at scale p
        rho = m % 3**(p-1); j = m // 3**(p-1); a = 3*rho + eps
        ck("R3.chart m=%d eps=%d" % (m, eps), a + 3**p * j == K and 0 <= a < 3**p, (a, j, K))
        c_chart += 1
        ck("R3.nt m=%d eps=%d" % (m, eps), n0 == pow(4, rho, 3**p))
        c_dict_nt += 1
        ck("R3.ground m=%d eps=%d" % (m, eps), (4**eps)*n0**3 % 3**p == pow(4, a, 3**p))
        c_dict_ground += 1
        sigma = 4**rho // 3**p
        wk = (sigma + n0 * (j % 3**p) * ustar(p)) % 3**p
        ck("R3.w m=%d eps=%d" % (m, eps), w % 3**p == wk, (w % 3**p, wk, sigma))
        c_dict_w += 1
        Wp = pow(4, a, 3**p) * (j % 3**p) % 3**p * ustar(p) % 3**p
        seedp = (4**eps)*n0*n0*(w % 3**p) % 3**p
        ck("R3.seed m=%d eps=%d" % (m, eps), seedp == (Wp + (4**eps)*n0*n0*sigma) % 3**p,
           (seedp, Wp, (4**eps)*n0*n0*sigma % 3**p))
        c_dict_seed += 1
        if sigma == 0:
            # measure the true agreement depth of seed == W (mod 3^k)
            k = p
            while k <= p + 4:
                Mk = 3**k
                Wk = pow(4, a, Mk) * (j % Mk) % Mk * ustar(k) % Mk
                if (4**eps)*n0*n0*w % Mk != Wk: break
                k += 1
            depth_extra.append((m, eps, p, k - 1))
        # regime classification
        chart_exists = (K >= 3**p)
        if chart_exists: regimes["A"] += 1
        elif p + 1 <= 2*L + 2: regimes["B"] += 1
        else: regimes["C"] += 1
        # --- scale-by-scale window agreement: t = 1 .. min(p, L) ---
        for t in range(1, min(p, L) + 1):
            nt = n % 3**t; wt = n // 3**t
            at = 3*(m % 3**(t-1)) + eps; jt = m // 3**(t-1)
            ck("R4.chartidentity m=%d eps=%d t=%d" % (m, eps, t), at + 3**t*jt == K)
            # dictionary at scale t
            ck("R4.dict-nt m=%d eps=%d t=%d" % (m, eps, t), nt == pow(4, m % 3**(t-1), 3**t))
            ck("R4.dict-ground m=%d eps=%d t=%d" % (m, eps, t),
               (4**eps)*nt**3 % 3**t == pow(4, at, 3**t))
            st = 4**(m % 3**(t-1)) // 3**t
            ck("R4.dict-w m=%d eps=%d t=%d" % (m, eps, t),
               wt % 3**t == (st + nt * (jt % 3**t) * ustar(t)) % 3**t)
            # window rows t+1..2t+2: three machines + referee
            rows = 2*t + 2 - (t+1) + 1  # = t+2
            m2d, _ = m2_readout(nt, wt, t, eps, 2*t + 3)
            m2w = m2d[t+1:2*t+3]
            ref = referee_rows(K, t+1, 2*t+2)
            ck("R4.m2win m=%d eps=%d t=%d" % (m, eps, t), m2w == ref, (m2w, ref)); c_m2win += 1
            spine, boundary, H = m1_window(at, t, jt)
            ck("R4.m1spine m=%d eps=%d t=%d" % (m, eps, t), spine == ref[:t+1], (spine, ref[:t+1]))
            c_m1spine += 1
            if jt % 3 != 0:
                ck("R4.m1bound m=%d eps=%d t=%d" % (m, eps, t), boundary == ref[-1], (boundary, ref[-1]))
                c_m1bound += 1
            qd = q_window(at, t, jt, t+2)
            ck("R4.qwin m=%d eps=%d t=%d" % (m, eps, t), qd == ref, (qd, ref)); c_qwin += 1
        # --- M2-only zone: t in (L, p] (exponent roof): automaton still exact ---
        for t in range(L+1, p+1):
            nt = n % 3**t; wt = n // 3**t
            m2d, _ = m2_readout(nt, wt, t, eps, min(3*t + 3, 2*t + 3))
            ref = referee_rows(K, t+1, min(3*t+2, 2*t+2))
            ck("R4.m2only m=%d eps=%d t=%d" % (m, eps, t), m2d[t+1:t+1+len(ref)] == ref)
            c_m2only += 1
        # --- predicate equivalence at the absorption scale p (regime A only) ---
        if chart_exists:
            m2d, _ = m2_readout(n0, w, p, eps, 2*p + 3)
            predM2 = all(d <= 1 for d in m2d[p+1:2*p+3])
            spine, boundary, H = m1_window(a, p, j)
            predM1 = all(d <= 1 for d in spine) and (j % 3 == 0 or dp(H, p+1) != 0)
            refq = all(d <= 1 for d in referee_rows(K, p+1, 2*p+2))
            ck("R6.pred m=%d eps=%d" % (m, eps), predM1 == predM2 == refq,
               (predM1, predM2, refq))
            c_pred += 1
log("R2: four-term %d, forced-seed %d, sub-seeds %d, seed-row %d" % (c_fourterm, c_forcedseed, c_subseed, c_seedrow))
log("R3: chart-identity %d, n0 %d, ground %d, w %d, seed %d" % (c_chart, c_dict_nt, c_dict_ground, c_dict_w, c_dict_seed))
log("R4: m2win %d, m1spine %d, m1bound %d, qwin %d, m2only(roof) %d, pred-equiv %d" % (c_m2win, c_m1spine, c_m1bound, c_qwin, c_m2only, c_pred))
log("regimes (per face-instance): A(scale-p chart exists)=%d, B(partial overlap)=%d, C(M2 in exponent roof)=%d, degenerate(quiet base)=%d"
    % (regimes["A"], regimes["B"], regimes["C"], regimes["degenerate"]))
log("quiet bases in [2,150] (expect exactly {4}):", quiet_bases)
dep = [d[3] for d in depth_extra]
if dep:
    log("seed==W agreement depth when sigma=0: min=%d max=%d (>=p guaranteed by theorem)" % (min(dep), max(dep)))

# ---------------- R5: the kills, dual readings ----------------
log("== R5: the small kills m=2,3,4,5 (both faces) — the two machines' firing rows ==")
def m1_firing(K):
    """M1 firing law: min over proper scales t<=L of fr(t); fr = t+1+i (first spine 2 at i<=t)
    or 2t+2 (escape: spine clean, d_{t+1}(H_t)=0). Returns None if no window fires."""
    L = tmax(K); best = None
    for t in range(0, L+1):
        a = K % 3**t; j = K // 3**t
        if t >= 1 and j % 3 == 0:   # improper chart: rows covered by higher scale
            continue
        spine, boundary, H = m1_window(a, t, j)
        if any(d == 2 for d in spine):
            i = spine.index(2); fr = t + 1 + i
        elif t >= 1 and dp(H, t+1) == 0:
            fr = 2*t + 2
        elif t == 0:
            # t=0 window: row 1 = d_0(H)=K mod 3; 4^K quiet at row 1 iff K%3 != 2
            fr = 1 if spine[0] == 2 else None
        else:
            fr = None
        if fr is not None and (best is None or fr < best): best = fr
    return best

for m in (2, 3, 4, 5):
    n = 4**m
    for eps in (1, 0):
        K = 3*m + eps
        if quiet(n):
            log("  m=%d eps=%d: K=%d | base 4^m QUIET (p undefined) — M2 degenerate; first2(4^K)=%d; M1 firing=%s  [closed by direct kill D]"
                % (m, eps, K, first2(4**K), m1_firing(K)))
            continue
        p = first2(n); n0 = n % 3**p; w = n // 3**p
        m2d, _ = m2_readout(n0, w, p, eps, 3*p + 3)
        win = m2d[p+1:3*p+3]
        m2fire = None
        for i, d in enumerate(win):
            if d == 2: m2fire = p + 1 + i; break
        act = first2(4**K)
        L = tmax(K)
        m1f = m1_firing(K)
        log("  m=%d eps=%d: K=%d | p=%d | first2(4^K)=%d | M1 firing=%s (roof boundary row %d) | M2 window fire=%s | chart@p: %s"
            % (m, eps, K, p, act, m1f, 2*L+2, m2fire, "exists" if K >= 3**p else "NONE (K<3^p)"))
        if act <= 2*L + 2:
            ck("R5.m1fire m=%d eps=%d" % (m, eps), m1f == act, (m1f, act))
        if p + 1 <= act <= 3*p + 2:
            ck("R5.m2fire m=%d eps=%d" % (m, eps), m2fire == act, (m2fire, act))

# firing law across the whole m-sample (both faces)
log("== R5b: M1 firing law on all K=3m+eps, m=2..150 ==")
f_ok = f_roof = 0
for m in range(M_LO, M_HI+1):
    if quiet(4**m): continue
    for eps in (1, 0):
        K = 3*m + eps; L = tmax(K); act = first2(4**K)
        pred = m1_firing(K)
        if act <= 2*L + 2:
            ck("R5b.fire m=%d eps=%d" % (m, eps), pred == act, (pred, act)); f_ok += 1
        else:
            ck("R5b.nofire m=%d eps=%d" % (m, eps), pred is None, (pred, act)); f_roof += 1
log("R5b: %d window-caught, %d roof deaths (M1 blind, no window fires) — all checked" % (f_ok, f_roof))

# ---------------- R6: closed-system depth ladder (residue-class invariance) ----------------
log("== R6: closed system on m — residue-class invariance of the window pair ==")
def window_pair(m, eps):
    n = 4**m
    if quiet(n): return None
    p = first2(n); K = 3*m + eps
    if K < 3**p: return None   # need the scale-p chart
    n0 = n % 3**p; w = n // 3**p
    rho = m % 3**(p-1); j = m // 3**(p-1); a = 3*rho + eps
    spine, boundary, H = m1_window(a, p, j)
    m2d, _ = m2_readout(n0, w, p, eps, 2*p + 3)
    ref = referee_rows(K, p+1, 2*p+2)
    return p, spine, boundary, m2d[p+1:2*p+3], ref

# (i) p=1: classes mod 3^{2p+1}=27 with p=1 (m == 2 mod 3)
cnt_cls = cnt_rep = 0
for c in range(27):
    if c % 3 != 2 or c < 2: continue
    base = None
    m = c
    while m <= 1500:
        wp = window_pair(m, 1)
        if wp is not None:
            if base is None: base = wp
            else:
                ck("R6.p1-class c=%d m=%d" % (c, m), wp[1:] == base[1:], (wp, base))
            cnt_rep += 1
        m += 27
    cnt_cls += 1
log("R6(i): p=1: %d classes mod 27, %d representatives — window pair constant on each class" % (cnt_cls, cnt_rep))

# (ii) p=2: classes mod 3^{2p+1}=243 with p=2
def p_residues(p, mod):
    """residues r mod 'mod' with first2(4^r)=p (p determined by m mod 3^p <= mod)."""
    return [r for r in range(mod) if (not quiet(pow(4, r, 3**(p+1)) if False else 0)) and False]
p2res = [r for r in range(243) if first2(pow(4, r % 27, 3**4) if False else 0) == -1]  # placeholder
# compute properly: first2(4^m) for m mod 27 (period 27 for mod 3^4... use 4^m mod 3^{p+1})
def first2_of_4pow_residue(r, p):
    x = pow(4, r, 3**(p+1))
    d = dl(x, p+1)
    if any(dd == 2 for dd in d[:p]): return None
    return p if d[p] == 2 else None
p2classes = [c for c in range(243) if first2_of_4pow_residue(c % 27, 2) == 2]
cnt_cls = cnt_rep = 0
for c in p2classes[:8]:
    base = None; m = c
    while m <= 2600:
        wp = window_pair(m, 1)
        if wp is not None:
            if base is None: base = wp
            else: ck("R6.p2-class c=%d m=%d" % (c, m), wp[1:] == base[1:], (wp, base))
            cnt_rep += 1
        m += 243
    cnt_cls += 1
log("R6(ii): p=2: %d classes mod 243 (of %d total), %d representatives — window pair constant" % (cnt_cls, len(p2classes), cnt_rep))

# (iii) p=3: classes mod 3^7=2187 with p=3
p3classes = [c for c in range(2187) if first2_of_4pow_residue(c % 81, 3) == 3]
cnt_cls = cnt_rep = 0
for c in p3classes[:6]:
    base = None
    for m in (c, c+2187, c+4374, c+6561):
        if m < 2: continue
        wp = window_pair(m, 1)
        if wp is not None:
            if base is None: base = wp
            else: ck("R6.p3-class c=%d m=%d" % (c, m), wp[1:] == base[1:], (wp, base))
            cnt_rep += 1
    cnt_cls += 1
log("R6(iii): p=3: %d classes mod 2187 (of %d total), %d representatives — window pair constant" % (cnt_cls, len(p3classes), cnt_rep))

# (iv) carry-tree core rows p+1..p+3 are a function of m mod 3^{p+2}
def core_rows(m, eps, p):
    K = 3*m + eps
    return referee_rows(K, p+1, p+3)
for (p, mod) in ((1, 27), (2, 81), (3, 243)):
    res = [r for r in range(mod) if first2_of_4pow_residue(r % 3**p, p) == p]
    cls = 0; reps = 0
    for c in res[:6]:
        base = None
        m = c
        while m <= (3000 if p <= 2 else 8000):
            if not quiet(4**m) and first2(4**m) == p:
                cr = core_rows(m, 1, p)
                if base is None: base = cr
                else: ck("R6.core p=%d c=%d m=%d" % (p, c, m), cr == base, (cr, base))
                reps += 1
            m += mod
        cls += 1
    log("R6(iv): p=%d: %d classes mod %d, %d reps — carry-tree rows p+1..p+3 constant" % (p, cls, mod, reps))

# ---------------- R7: falsifier positive controls ----------------
log("== R7: falsifier-family positive controls (M2 window system satisfiable) ==")
FALS = [("F1", 1, 871070230939), ("F1fam", 1, 871070230939*(3**78+1)),
        ("F0", 0, 562), ("F0", 0, 7489), ("F0", 0, 61933),
        ("F0fam", 0, 562*(3**19+1)), ("F0fam", 0, 562*(3**20+1))]
for tag, eps, n in FALS:
    X = (4**eps)*n**3
    p = first2(n); n0 = n % 3**p; w = n // 3**p
    ck("R7.%s n=%d quietface" % (tag, n), quiet(X))
    ck("R7.%s n=%d nonquiet" % (tag, n), not quiet(n))
    m2d, carries = m2_readout(n0, w, p, eps, 3*p + 3)
    win = m2d[p+1:3*p+3]
    ck("R7.%s n=%d window quiet rows p+1..3p+2" % (tag, n), all(d <= 1 for d in win), win)
    ck("R7.%s n=%d forced seed 2" % (tag, n), ((4**eps)*n0*n0*w) % 3 == 2)
    ck("R7.%s n=%d seed on nonzero ground" % (tag, n), dp((4**eps)*n0**3, p+1) != 0)
    ck("R7.%s n=%d seed-row law" % (tag, n), dp(X, p+1) == (dp((4**eps)*n0**3, p+1) + 2) % 3)
    if dp(X, p+1) <= 1:
        ck("R7.%s n=%d carry-1 injected into p+2" % (tag, n), carries[p+1] == 1, carries[p+1])
    ck("R7.%s n=%d automaton==referee(X)" % (tag, n), m2d[:3*p+3] == dl(X % 3**(3*p+3), 3*p+3))
    log("  %s n=%d: first2=%d, X quiet=%s, window rows %d..%d all quiet (absorption survived)"
        % (tag, n, p, quiet(X), p+1, 3*p+2))

# ---------------- R8: Q_s-quotient system, s<=12 ----------------
log("== R8: Navigation-quotient system: T = 4^a Q_s(j) (A08 Thm 1), s<=12 ==")
# (a) exact integer identity on the dictionary charts (K <= 451)
c_exact = 0
for m in range(M_LO, M_HI+1):
    if quiet(4**m): continue
    n = 4**m; p = first2(n)
    for eps in (1, 0):
        K = 3*m + eps
        if K < 3**p: continue
        rho = m % 3**(p-1); j = m // 3**(p-1); a = 3*rho + eps
        T = (4**K - 4**a) // 3**(p+1)
        Q = (4**((3**p)*j) - 1) // 3**(p+1)
        ck("R8.exact m=%d eps=%d" % (m, eps), T == 4**a * Q); c_exact += 1
log("R8(a): exact T == 4^a Q_p(j) on %d dictionary charts" % c_exact)

# (b) modular identity + full window law on synthetic charts, s = 1..12
c_syn = 0
for s in range(1, 13):
    for j in (1, 2, 4, 5):
        for a in (0, 1, 2, 4, 5, 7):
            K = a + (3**s)*j
            Md = 3**(s+2)
            # T mod 3^{s+2} both ways
            Tmod = ((pow(4, K, 3**(2*s+3)) - pow(4, a, 3**(2*s+3))) // 3**(s+1)) % Md
            Qmod = ((pow(4, (3**s)*j, 3**(2*s+3)) - 1) // 3**(s+1)) % Md
            ck("R8.Tmod s=%d j=%d a=%d" % (s, j, a), Tmod == pow(4, a, Md) * Qmod % Md)
            # window law: rows s+1..2s+2 of 4^K == Q-window digits
            qd = q_window(a, s, j, s+2)
            ref = referee_rows(K, s+1, 2*s+2)
            ck("R8.qwin s=%d j=%d a=%d" % (s, j, a), qd == ref, (qd, ref))
            # linearization: T == 4^a j u* mod 3^{s+1}  (3∤j)
            H = (hmod(a, s, s+2) + pow(4, a, Md) * (j % Md) % Md * ustar(s+2)) % Md
            ck("R8.linear s=%d j=%d a=%d" % (s, j, a),
               (Tmod - pow(4, a, 3**(s+1)) * (j % 3**(s+1)) % 3**(s+1) * ustar(s+1)) % 3**(s+1) == 0)
            # reversal row: 2s+2 == (d_{s+1}(H)+2)%3
            ck("R8.reversal s=%d j=%d a=%d" % (s, j, a), (dp(H, s+1) + 2) % 3 == ref[-1], (dp(H,s+1), ref[-1]))
            c_syn += 1
log("R8(b): %d synthetic charts (s<=12): T-identity mod 3^(s+2), Q-window law, linearization, reversal" % c_syn)

# ---------------- the three-system dictionary tables ----------------
log("== The three-system dictionary tables (charter Task 4 exhibits) ==")
for (m, eps) in ((2, 1), (18, 1), (18, 0)):
    n = 4**m
    if quiet(n): continue
    p = first2(n); K = 3*m + eps; rho = m % 3**(p-1); j = m // 3**(p-1); a = 3*rho + eps
    n0 = n % 3**p; w = n // 3**p
    spine, boundary, H = m1_window(a, p, j)
    qd = q_window(a, p, j, p+2)
    m2d, _ = m2_readout(n0, w, p, eps, 2*p + 3)
    ref = referee_rows(K, p+1, 2*p+2)
    log("  m=%d eps=%d: K=%d p=%d chart(a=%d,s=%d,j=%d) legal=%s proper=%s"
        % (m, eps, K, p, a, p, j, 4**a < 3**(p+1), j % 3 != 0))
    log("    dictionary: rho=%d sigma=%d n0=%d w mod 3^p=%d ; n0ju*=%d ; w-(sigma+n0ju*) mod 3^p=%d"
        % (rho, 4**rho // 3**p, n0, w % 3**p, n0*(j % 3**p)*ustar(p) % 3**p,
           (w - (4**rho // 3**p) - n0*(j % 3**p)*ustar(p)) % 3**p))
    log("    rows p+1..2p+2: M1spine+reversal=%s ; Q-window=%s ; M2-automaton=%s ; referee=%s"
        % (spine + ([boundary] if boundary is not None else []), qd, m2d[p+1:2*p+3], ref))

# ---------------- summary ----------------
log("")
log("=== SUMMARY: %d checks, %d failures ===" % (NPASS[0], NFAIL[0]))
if FAILS:
    log("first 20 failures:")
    for f in FAILS[:20]: log("   ", f)
else:
    log("ALL PASS")
with open("kd07_equivalence.log", "w") as f:
    f.write("\n".join(LOG) + "\n")

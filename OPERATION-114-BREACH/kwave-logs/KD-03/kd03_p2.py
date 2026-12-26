# KD-03 Task 2: THE DICTIONARY — chart-window encoding <-> KB cycle-digit encoding
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kd03_lib import *

log = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "kd03_p2.log"), "w")
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); log.write(s + "\n"); log.flush()

U = ustar(60)

# --- D1: row-(s+1) law: d_{s+1}(4^K) = (h_s + d_s(K)) mod 3 ----------------------
P("== D1: row-(s+1) law: d_(s+1)(4^K) = (h_s(K) + d_s(K)) mod 3, h_s = d_(s+1)(4^(K mod 3^s)) ==")
cnt = legal = 0
for K in range(2, 401):
    S = K.bit_length()
    for s in range(0, S + 1):
        if 3**s > K and s > 0:
            break
        a = K % 3**s
        j = K // 3**s
        h = dg(4**a, s + 1)             # spill digit: (s+1)-th digit of the anchor power
        lhs = dg(4**K, s + 1)
        assert lhs == (h + j) % 3
        if h == 0:
            legal += 1
            assert lhs == j % 3          # legal scale: row s+1 = d_s(K)
        cnt += 1
P("checked", cnt, "(K,s) pairs (K=2..400): d_(s+1)(4^K) = (d_(s+1)(4^(K mod 3^s)) + d_s(K)) mod 3;",
  "at the", legal, "legal (h=0) scales: d_(s+1)(4^K) = d_s(K) exactly. PASS")
P("   COROLLARY (row-law kill): quiet(4^K) => d_s(K) in {0,1} at every legal scale; chart needs d_s(K) != 0 => d_s(K) = 1.")

# --- D2: KB machine <-> Bridge A: n0 = 4^v mod 3^p = 4^(v mod 3^(p-1)) mod 3^p ----
P("== D2: KB's n0 IS the Bridge-A class value of the exponent ==")
cnt = c0 = 0
dist_c = {}
for v in range(2, 121):
    if v in (4,):
        continue                              # 4^4 = 256 = 100111_3 quiet: no first-2
    p = first2(4**v)
    assert p is not None and p >= 1
    n = 4**v
    n0 = n % 3**p
    w = n // 3**p
    assert w % 3 == 2                              # KB's unit-head digit
    # (i) Bridge A on the BASE: n0 = 4^(v mod 3^(p-1)) mod 3^p
    assert n0 == pow(4, v % 3**(p - 1), 3**p)
    a = v % 3**(p - 1)
    legal_base = (4**a < 3**p)                     # v's chart at scale p-1 legal => n0 = 4^a exactly
    if legal_base:
        assert n0 == 4**a
        c0 += 1
    # (ii) Bridge A on the FACE: KB seed block = face's class value at scale p
    for eps in (0, 1):
        F = 4**(3 * v + eps)
        assert (4**eps * n0**3) % 3**(p + 1) == pow(4, (3 * v + eps) % 3**p, 3**(p + 1))
        # (iii) seed-digit identity: d_(p+1)(F) = (h_p(3v+eps) + d_(p-1)(v)) mod 3
        e = 3 * v + eps
        hp = dg(4**(e % 3**p), p + 1)
        assert dg(F, p + 1) == (hp + (e // 3**p)) % 3 == (hp + (v // 3**(p - 1))) % 3
        # KB form: d_(p+1)(F) = (a_{p+1} + 2 + c_p) mod 3 with a=digits of 4^eps n0^3
        aK = dg(4**eps * n0**3, p + 1)
        c = (dg(F, p + 1) - aK - 2) % 3
        dist_c[c] = dist_c.get(c, 0) + 1
        # (iv) exact block identity: N_p(e) = KB's four-term sum  (THE dictionary core)
        A = F % 3**(p + 1)
        Np = F // 3**(p + 1)                       # chart window object N_p(3v+eps)
        KB = (4**eps * n0**3) // 3**(p + 1) + 4**eps * n0**2 * w \
             + 3**p * 4**eps * n0 * w**2 + 3**(2 * p - 1) * 4**eps * w**3
        assert Np == KB
        cnt += 1
P("checked", cnt, "(v,eps) cases (v=2..120):")
P("  (i) n0 = 4^(v mod 3^(p-1)) mod 3^p (Bridge A on base); = 4^a full in", c0, "legal cases. PASS")
P("  (ii) 4^eps n0^3 = 4^((3v+eps) mod 3^p) mod 3^(p+1) (Bridge A on face). PASS")
P("  (iii) seed row: d_(p+1)(4^(3v+eps)) = (h_p + d_(p-1)(v)) mod 3. PASS")
P("  (iv) N_p(3v+eps) = floor(4^eps n0^3/3^(p+1)) + 4^eps n0^2 w + 3^p 4^eps n0 w^2 + 3^(2p-1) 4^eps w^3: EXACT. PASS")
P("  KB carry c_p = (d_(p+1)(F) - a_(p+1) - 2) mod 3 distribution:", dist_c,
  "(pure power-of-4 slice: c_p = 0 always — the brief's c_p in {0,1} is the general-n carry)")
assert set(dist_c) == {0}

# --- D3: window chain: the +2 boundary of scale s = spine digit of scale s+1 (with spill) --------
P("== D3: window chain: (L_(s+1)(a,s,j) + 2) mod 3 = d_s(H_(s+1)) — the +2 correction PROPAGATES ==")
P("   (note: consecutive scales can NEVER both be legal charts: scale-s chart needs d_s(m)!=0,")
P("    scale-(s+1) legality needs m mod 3^(s+1) <= 0.79(s+2) < 3^s — the atlas is SPARSE.)")
cnt = 0
for m in range(5, 301):
    for (a, s, j) in charts(m):
        prec = s + 26
        Mp = 3**prec
        L1 = pow(4, a, Mp) * (j % Mp) % Mp * U % Mp      # linear model at scale s
        assert (dg(L1, s + 1) + 2) % 3 == dg(4**m, 2 * s + 2)
        # scale s+1 (possibly illegal: spill h enters): H = h + 4^{a'} j' u*
        H2 = H_mod(m, s + 1, U, s + 3)
        assert dg(H2, s) == dg(4**m, 2 * s + 2)           # spine digit s of the next window
        assert dg(H2, s) == (dg(L1, s + 1) + 2) % 3       # THE CHAIN: +2 lands in next spine
        cnt += 1
P("checked", cnt, "legal charts (m=5..300): row 2s+2 of 4^m = (L_(s+1)+2) mod 3 (scale-s boundary)",
  "= digit s of H_(s+1) (scale-(s+1) spine, spill included): the +2 correction PROPAGATES up the atlas. PASS")

# --- D4: chart-atlas encoding of full quietness (A08 Thm 3 re-verified on my slice) -
P("== D4: chart-atlas quietness: 4^K quiet <=> all windows N_t clean through digit t + roof ==")
def windows_clean(K, verbose=False):
    S = 0
    while 3**(S + 1) <= K:
        S += 1
    for t in range(0, S + 1):
        Nt = 4**K // 3**(t + 1)
        for i in range(0, t + 1):
            if dg(Nt, i) == 2:
                return (False, t, i)
    # roof rows 2S+2 .. span-1
    sp = len(digits3(4**K))
    for r in range(2 * S + 2, sp):
        if dg(4**K, r) == 2:
            return (False, -1, r)         # roof kill
    return (True, None, None)

cnt = fired = roof = 0
mism = 0
for K in range(2, 361):
    q = quiet(4**K)
    wc, t, i = windows_clean(K)
    if q:
        assert wc
    else:
        assert not wc
        if t >= 0:
            fired += 1
        else:
            roof += 1
    cnt += 1
P("checked K=2..360: window-verdict == quiet(4^K) for all", cnt,
  "(window kills:", fired, "; window-clean but roof-killed:", roof, "). PASS")

# --- D5: firing law first2(4^K) = min_t fr(t) (window firing) ----------------------
P("== D5: firing law: first2(4^K) = min over scales t of (t+1+D(H_t)), when a window fires ==")
def D_first2(x, upto):
    for i in range(0, upto + 1):
        if dg(x, i) == 2:
            return i
    return None

cnt = 0; wflag = 0
for K in range(5, 401):
    S = 0
    while 3**(S + 1) <= K:
        S += 1
    f2 = first2(4**K)
    best = None
    for t in range(0, S + 1):
        Ht = H_mod(K, t, U, t + 2)
        Dt = D_first2(Ht, t)
        if Dt is not None:
            fr = t + 1 + Dt
            best = fr if best is None else min(best, fr)
    if best is not None:
        assert best == f2, (K, best, f2)
        wflag += 1
    # else: roof kill (first2 above 2S+1)
    cnt += 1
P("checked K=5..400:", cnt, "exponents;", wflag, "window-caught with first2(4^K) = min_t fr(t) EXACT;",
  400 - 5 + 1 - wflag, "roof-caught (all-windows-clean, first2 above 2log3(K)+1). PASS")

log.close()

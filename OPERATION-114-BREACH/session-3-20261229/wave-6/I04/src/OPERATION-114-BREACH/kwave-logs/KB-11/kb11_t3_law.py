"""KB-11 TASK 3+4 — THE FIRST2 CORRELATION LAW + SEED-SURVIVOR ANALYSIS.

P1  window census v = 2..666 (v=4 excluded: 4^4 quiet, ladder exception):
    p = first2(4^v); kill digits d_{p+1}(4^(3v+1)), d_{p+1}(4^(3v)); delays; hold rates.
P2  extended survivor search v = 2..1999 (charter: deepest seed-survivor < 2000).
P3  full anatomy of the deepest seed-survivor (window-machine column reconstruction).
P4  EXACT per-period law rates h1(p), h0(p) via the quiet-prefix census
    (all q < 3^p quiet, q = 1 mod 3), p <= 24: kill / law / early / surv.
P5  second method for P4: v-enumeration over full periods (p <= 13), exact match required.
P6  exact joint (p, delay) census over full periods 3^(p+8), p <= 7, D = 8.
P7  periodicity receipts on the window data.
"""
import time
from collections import Counter
from fractions import Fraction
from kb11_lib import (trits_le, trits_str, quiet, first2_int, first2_pow4,
                      digit_pow4, gen_quiet_units)

LOG = open('kb11_t3_law.log', 'w')
def log(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    print(s, file=LOG, flush=True)

log("KB-11 TASK 3+4: correlation law, exact per-period rates, survivor census")
log("=" * 78)

# ============================== P1: window census ==============================
t0 = time.time()
rows = []
for v in range(2, 667):
    if v == 4:
        continue                       # 4^4 = 100111_3 quiet (ladder exception)
    p = first2_pow4(v)
    m1, m0 = 3 * v + 1, 3 * v
    f1, f0 = first2_pow4(m1), first2_pow4(m0)
    assert f1 is not None and f0 is not None
    q = pow(4, v, 3 ** p)              # quiet prefix n0 = 4^v mod 3^p
    x = pow(4, v, 3 ** (p + 1))        # = q + 2*3^p
    assert x == q + 2 * 3 ** p
    c = q ** 3
    a1 = (4 * c) // 3 ** (p + 1) % 3   # ground digit of 4q^3 at p+1
    a0 = c // 3 ** (p + 1) % 3         # ground digit of q^3 at p+1
    k1, k0 = digit_pow4(m1, p + 1), digit_pow4(m0, p + 1)
    # KILL-DIGIT IDENTITIES (proved): d_{p+1}(4^(3v+e)) = (a_e + 2) mod 3 = d_{p+1}(4^e x^3) lift-free
    assert k1 == (a1 + 2) % 3 == (4 * x ** 3) // 3 ** (p + 1) % 3
    assert k0 == (a0 + 2) % 3 == (x ** 3) // 3 ** (p + 1) % 3
    # law event cross-check via the ground: law <=> ground quiet through p AND a = 0
    lawq1 = (a1 == 0) and all(t <= 1 for t in trits_le((4 * c) % 3 ** (p + 1)))
    lawq0 = (a0 == 0) and all(t <= 1 for t in trits_le(c % 3 ** (p + 1)))
    assert (f1 == p + 1) == lawq1 and (f0 == p + 1) == lawq0
    rows.append(dict(v=v, p=p, f1=f1, f0=f0, a1=a1, a0=a0,
                     d1=f1 - (p + 1), d0=f0 - (p + 1)))
N = len(rows)
log(f"[P1] {N} window rows (v=2..666 minus v=4). Kill-digit identities + lift-independence + "
    f"ground-law equivalence: {N}/{N} VERIFIED ({time.time()-t0:.1f}s).")

law1 = sum(1 for r in rows if r['d1'] == 0)
law0 = sum(1 for r in rows if r['d0'] == 0)
both = sum(1 for r in rows if r['d1'] == 0 and r['d0'] == 0)
kill1 = sum(1 for r in rows if (r['a1'] + 2) % 3 == 2)
kill0 = sum(1 for r in rows if (r['a0'] + 2) % 3 == 2)
early1 = sum(1 for r in rows if r['d1'] < 0)
early0 = sum(1 for r in rows if r['d0'] < 0)
surv1 = sum(1 for r in rows if r['d1'] > 0)
surv0 = sum(1 for r in rows if r['d0'] > 0)
log(f"[P1] F1 LAW (first2(4^(3v+1)) == p+1):   {law1}/{N} = {float(Fraction(law1,N)):.4f}")
log(f"[P1] F0 LAW (first2(4^(3v))   == p+1):   {law0}/{N} = {float(Fraction(law0,N)):.4f}")
log(f"[P1] BOTH laws simultaneously:           {both}/{N} = {float(Fraction(both,N)):.4f}")
log(f"[P1] F1 kill-digit-2 rate (a1==0):        {kill1}/{N} = {float(Fraction(kill1,N)):.4f}")
log(f"[P0] F0 kill-digit-2 rate (a0==0):        {kill0}/{N} = {float(Fraction(kill0,N)):.4f}")
log(f"[P1] F1 early deaths (ground 2 below p+1, delay<0): {early1}; "
    f"seed-survivors (delay>0): {surv1}; instant kills: {law1}")
log(f"[P0] F0 early deaths: {early0}; seed-survivors: {surv0}; instant kills: {law0}")
assert law1 + early1 + surv1 == N and law0 + early0 + surv0 == N

# proved family: v = 2 mod 3 => p=1 and both laws hold
fam = [r for r in rows if r['v'] % 3 == 2]
assert all(r['p'] == 1 and r['d1'] == 0 and r['d0'] == 0 for r in fam)
log(f"[P1] PROVED FAMILY v = 2 (mod 3): {len(fam)} rows, all have p=1 and BOTH laws hold "
    f"(mod-27 proof). {N - len(fam)} rows remain for the measured rates.")

# breakdown by p
byp = {}
for r in rows:
    byp.setdefault(r['p'], []).append(r)
log("[P1] breakdown by p (window):  p : n : F1-law : F0-law : F1-early : F0-early : F1-surv : F0-surv")
for p in sorted(byp):
    g = byp[p]
    l1 = sum(1 for r in g if r['d1'] == 0); l0 = sum(1 for r in g if r['d0'] == 0)
    e1 = sum(1 for r in g if r['d1'] < 0);  e0 = sum(1 for r in g if r['d0'] < 0)
    s1 = sum(1 for r in g if r['d1'] > 0);   s0 = sum(1 for r in g if r['d0'] > 0)
    log(f"[P1]   p={p:2d}  n={len(g):3d}  F1 law={l1:3d} early={e1:3d} surv={s1:3d}   "
        f"F0 law={l0:3d} early={e0:3d} surv={s0:3d}")

# signed delay histograms
h1 = Counter(r['d1'] for r in rows)
h0 = Counter(r['d0'] for r in rows)
log("[P1] signed delay histograms (first2(4^(3v+e)) - (p+1)), window v<=666:")
log("[P1]   delay : F1 count : F0 count")
for d in sorted(set(h1) | set(h0)):
    log(f"[P1]   {d:4d} : {h1.get(d,0):5d}    : {h0.get(d,0):5d}")

# ============================== P2: extended survivor search ====================
t0 = time.time()
ext = []
for v in range(2, 2000):
    if v == 4:
        continue
    p = first2_pow4(v)
    f1 = first2_pow4(3 * v + 1)
    f0 = first2_pow4(3 * v)
    ext.append(dict(v=v, p=p, f1=f1, f0=f0, d1=f1 - (p + 1), d0=f0 - (p + 1)))
NE = len(ext)
assert all(r['f1'] is not None and r['f0'] is not None for r in ext)
log("")
log(f"[P2] extended census v=2..1999 (v=4 excluded), {NE} rows ({time.time()-t0:.1f}s): "
    f"no 4^(3v+1) or 4^(3v) quiet anywhere -> direct primitive exclusion holds for ALL v<2000, v!=4.")
el1 = sum(1 for r in ext if r['d1'] == 0); el0 = sum(1 for r in ext if r['d0'] == 0)
es1 = sum(1 for r in ext if r['d1'] > 0);  es0 = sum(1 for r in ext if r['d0'] > 0)
ee1 = sum(1 for r in ext if r['d1'] < 0);  ee0 = sum(1 for r in ext if r['d0'] < 0)
log(f"[P2] F1: law {el1}/{NE} = {float(Fraction(el1,NE)):.4f}; early {ee1}; survivors {es1}")
log(f"[P0] F0: law {el0}/{NE} = {float(Fraction(el0,NE)):.4f}; early {ee0}; survivors {es0}")
surv_list1 = sorted([r for r in ext if r['d1'] > 0], key=lambda r: (-r['d1'], r['v']))
surv_list0 = sorted([r for r in ext if r['d0'] > 0], key=lambda r: (-r['d0'], r['v']))
log(f"[P2] F1 seed-survivor census (v<2000): count={len(surv_list1)}, "
    f"max delay={surv_list1[0]['d1']} (v={surv_list1[0]['v']}), "
    f"max first2={max(r['f1'] for r in surv_list1)}")
log("[P2] F1 top-12 survivors by delay: v, p, first2(4^(3v+1)), delay = first2-(p+1):")
for r in surv_list1[:12]:
    log(f"[P2]    v={r['v']:5d}  p={r['p']:2d}  F1={r['f1']:3d}  delay={r['d1']:3d}   "
        f"(2p={2*r['p']:3d}, 2p+1={2*r['p']+1:3d}, 3p={3*r['p']:3d})")
r2p = sum(1 for r in surv_list1 if r['f1'] >= 2 * r['p'])
r2p1 = sum(1 for r in surv_list1 if r['f1'] >= 2 * r['p'] + 1)
r3p = sum(1 for r in surv_list1 if r['f1'] > 3 * r['p'])
log(f"[P2] F1 survivors reaching first2>=2p: {r2p}; >=2p+1 (term3 entry): {r2p1}; beyond 3p (term4): {r3p}")
log(f"[P2] F0 seed-survivor census: count={len(surv_list0)}, max delay={surv_list0[0]['d0']} "
    f"(v={surv_list0[0]['v']}), max first2={max(r['f0'] for r in surv_list0)}")
log("[P2] F0 top-6 survivors by delay:")
for r in surv_list0[:6]:
    log(f"[P2]    v={r['v']:5d}  p={r['p']:2d}  F0={r['f0']:3d}  delay={r['d0']:3d}")
# a-split of window+extended survivors (absorption flavour)
for face in ('1', '0'):
    sset = surv_list1 if face == '1' else surv_list0
    cnt = Counter()
    for r in sset:
        q = pow(4, r['v'], 3 ** r['p'])
        c = q ** 3
        a = (4 * c if face == '1' else c) // 3 ** (r['p'] + 1) % 3
        cnt[a] += 1
    log(f"[P2] ground digit a at p+1 among F{face} seed-survivors (v<2000): "
        f"a=1 (digit 0, carry 1): {cnt.get(1,0)}, a=2 (digit 1, carry 1): {cnt.get(2,0)}")

# ============================== P3: anatomy of deepest survivor =================
def anatomy(v, face, tag):
    n = 4 ** v
    p = first2_int(n)
    m = 3 * v + face
    F = first2_pow4(m)
    n0 = n % 3 ** p
    w = (n - n0) // 3 ** p
    assert n0 == pow(4, v, 3 ** p) and quiet(n0) and w % 3 == 2
    mult = 4 if face else 1
    T0 = mult * n0 ** 3                    # offset 0
    T1 = mult * n0 * n0 * w                # offset p+1  (the SEED)
    T2 = mult * n0 * w * w                 # offset 2p+1
    T3 = mult * w ** 3                     # offset 3p
    o1, o2, o3 = p + 1, 2 * p + 1, 3 * p
    assert T0 + T1 * 3 ** o1 + T2 * 3 ** o2 + T3 * 3 ** o3 == 4 ** m
    log(f"[P3] ANATOMY {tag}: v={v}, face=F{face}, p=first2(4^v)={p}, "
        f"first2(4^{m})=F={F}, delay={F-(p+1)}")
    log(f"[P3]   n=4^v mod 3^p = n0 = {trits_str(n0)}_3 ({p} trits, quiet)")
    log(f"[P3]   n=4^v digit p = 2, w = (n-n0)/3^p = {w} = {trits_str(w)}_3 (w mod 3 = 2)")
    log(f"[P3]   seed S = {'4' if face else ''}n0^2*w = {trits_str(mult*n0*n0*w)}_3 enters at col {o1}; "
        f"term3 at {o2}; term4 at {o3}")
    gA = mult * n0 ** 3
    log(f"[P3]   ground A = {'4' if face else ''}n0^3 low trits (from col {max(0,p-1)}): "
        + ''.join(str(t) for t in reversed(trits_le(gA)[max(0,p-1):F+3])))
    log(f"[P3]   column table (col: ground,seed,term3,term4 | carry-in -> digit, carry-out):")
    def tdig(Tval, off, col):
        return (Tval // 3 ** (col - off)) % 3 if col >= off else 0
    carry = 0
    for col in range(0, F + 2):
        s = (tdig(T0, 0, col) + tdig(T1, o1, col) + tdig(T2, o2, col)
             + tdig(T3, o3, col) + carry)
        digit = s % 3
        assert digit == digit_pow4(m, col), (col, digit, digit_pow4(m, col))
        if col >= max(0, p - 1):
            log(f"[P3]     col {col:3d}: {tdig(T0,0,col)} {tdig(T1,o1,col)} "
                f"{tdig(T2,o2,col)} {tdig(T3,o3,col)} | {carry} -> {digit},{s//3}")
        carry = s // 3
    cause = []
    if tdig(T1, o1, F): cause.append("seed")
    if tdig(T0, 0, F):  cause.append("ground")
    if tdig(T2, o2, F): cause.append("term3")
    if tdig(T3, o3, F): cause.append("term4")
    log(f"[P3]   death column F={F}: nonzero contributors: {cause}; "
        f"region: {'inside pure window (F<2p+1)' if F < o2 else ('term3 entry (2p+1<=F<3p)' if F < o3 else 'at/beyond term4 (F>=3p)')}")

log("")
anatomy(surv_list1[0]['v'], 1, "DEEPEST F1 SEED-SURVIVOR v<2000")
anatomy(surv_list0[0]['v'], 0, "DEEPEST F0 SEED-SURVIVOR v<2000")
# also the deepest survivor within the charter window v<=666
w_surv1 = [r for r in rows if r['d1'] > 0]
w_deep = max(w_surv1, key=lambda r: (r['d1'], r['f1']))
log("")
log(f"[P3] deepest F1 seed-survivor inside charter window v<=666: v={w_deep['v']}, p={w_deep['p']}, "
    f"F1={w_deep['f1']}, delay={w_deep['d1']}")
anatomy(w_deep['v'], 1, "DEEPEST F1 SEED-SURVIVOR v<=666")

# ============================== P4: exact per-period law rates ==================
def quiet_units_gen(p):
    """Yields all q < 3^p, q quiet, q = 1 mod 3 (2^(p-1) values), without materializing."""
    if p <= 1:
        yield 1
        return
    pw = 3 ** (p - 1)
    for q in quiet_units_gen(p - 1):
        yield q
        yield q + pw

log("")
log("[P4] EXACT per-period rates over all q < 3^p quiet, q=1 mod 3 (n=2^(p-1) prefixes).")
log("[P4]   Per period 3^p of the v-axis: kill = ground digit a==0 (kill digit 2 at p+1);")
log("[P4]   law = ground quiet through column p AND a==0 (first2(4^(3v+e)) == p+1);")
log("[P4]   early = ground has a 2 at column <= p (death below the seed); surv = rest.")
log("[P4]    p :      n :  F1 kill   law early surv | a1: 0     1     2  |  F0 kill   law early surv | a0: 0     1     2")
res_p4 = {}
t0 = time.time()
PMAX = 24
for p in range(1, PMAX + 1):
    P3 = 3 ** (p + 1)
    n = 0; c1k = c1l = c1e = c1s = 0; h1a = Counter()
    c0k = c0l = c0e = c0s = 0; h0a = Counter()
    for q in quiet_units_gen(p):
        c = q ** 3
        A1 = 4 * c
        A0 = c
        a1 = A1 // P3 % 3
        a0 = A0 // P3 % 3
        f1 = first2_int(A1)   # position of first 2 in ground 4q^3 (None if quiet)
        f0 = first2_int(A0)
        quiet1 = f1 is None or f1 >= p + 1
        quiet0 = f0 is None or f0 >= p + 1
        n += 1
        h1a[a1] += 1; h0a[a0] += 1
        if a1 == 0: c1k += 1
        if a0 == 0: c0k += 1
        if quiet1 and a1 == 0: c1l += 1
        elif not quiet1: c1e += 1
        else: c1s += 1
        if quiet0 and a0 == 0: c0l += 1
        elif not quiet0: c0e += 1
        else: c0s += 1
    assert n == 2 ** (p - 1) and c1l + c1e + c1s == n and c0l + c0e + c0s == n
    res_p4[p] = (c1k, c1l, c1e, c1s, c0k, c0l, c0e, c0s)
    log(f"[P4]   {p:3d} : {n:8d} :       {c1k/n:5.3f} {c1l/n:5.3f} {c1e/n:5.3f} {c1s/n:5.3f} | "
        f"     {h1a[0]/n:4.3f} {h1a[1]/n:4.3f} {h1a[2]/n:4.3f} |       {c0k/n:5.3f} {c0l/n:5.3f} {c0e/n:5.3f} {c0s/n:5.3f} | "
        f"     {h0a[0]/n:4.3f} {h0a[1]/n:4.3f} {h0a[2]/n:4.3f}")
log(f"[P4] exact census p=1..{PMAX} complete ({time.time()-t0:.1f}s). "
    "Rates are exact per-period probabilities of the law, not samples.")

# ============================== P5: second method for P4 =======================
log("")
log("[P5] second method: v-enumeration over the full period 3^p (p<=13), counting "
    "first2(4^v)=p and the kill/law events directly:")
for p in range(1, 14):
    P = 3 ** p
    Qs = set(q + 2 * 3 ** p for q in gen_quiet_units(p))
    assert len(Qs) == 2 ** (p - 1)
    X = 1
    cnt = k1 = l1 = k0 = l0 = 0
    for v in range(P):
        if X in Qs:
            cnt += 1
            B1 = 4 * X ** 3
            B0 = X ** 3
            if B1 // 3 ** (p + 1) % 3 == 2: k1 += 1
            if first2_int(B1) == p + 1: l1 += 1
            if B0 // 3 ** (p + 1) % 3 == 2: k0 += 1
            if first2_int(B0) == p + 1: l0 += 1
        X = X * 4 % 3 ** (p + 1)
    assert cnt == 2 ** (p - 1)
    c1k, c1l, c1e, c1s, c0k, c0l, c0e, c0s = res_p4[p]
    assert k1 == c1k and l1 == c1l and k0 == c0k and l0 == c0l, p
    log(f"[P5]   p={p:2d}: n={cnt:6d}  F1 kill/law {k1}/{l1}  F0 kill/law {k0}/{l0}  == P4 counts  OK")
log("[P5] exact agreement with P4 for p=1..13 (kill and law, both faces).")

# ============================== P6: exact joint (p,delay) census ===============
log("")
log("[P6] EXACT joint (p, delay) census over full periods 3^(p+8), delay<=8 exact, p<=7:")
D = 8
for p in range(1, 8):
    T = p + 2 + D
    P = 3 ** (p + D)
    MT = 3 ** T
    Qs = set(q + 2 * 3 ** p for q in gen_quiet_units(p))
    A = 1            # 4^v mod 3^(p+1)
    Y1 = 4           # 4^(3v+1) mod 3^T
    Y0 = 1           # 4^(3v)   mod 3^T
    hist1 = Counter(); hist0 = Counter()
    cnt = 0
    MA = 3 ** (p + 1)
    for v in range(P):
        if A in Qs:
            cnt += 1
            for Y, hist in ((Y1, hist1), (Y0, hist0)):
                g = None
                y = Y
                j = 0
                while y:
                    y, r = divmod(y, 3)
                    if r == 2:
                        g = j
                        break
                    j += 1
                hist['>D' if g is None else g - (p + 1)] += 1
        A = A * 4 % MA
        Y1 = Y1 * 64 % MT
        Y0 = Y0 * 64 % MT
    assert cnt == 2 ** (p - 1) * 3 ** D
    c1k, c1l, c1e, c1s, c0k, c0l, c0e, c0s = res_p4[p]
    early1c = sum(c for k, c in hist1.items() if isinstance(k, int) and k < 0)
    early0c = sum(c for k, c in hist0.items() if isinstance(k, int) and k < 0)
    assert hist1[0] == 3 ** D * c1l and early1c == 3 ** D * c1e, p
    assert hist0[0] == 3 ** D * c0l and early0c == 3 ** D * c0e, p
    ks1 = " ".join(f"{d}:{hist1[d]}" for d in range(0, D + 1))
    ks0 = " ".join(f"{d}:{hist0[d]}" for d in range(0, D + 1))
    es1 = " ".join(f"{d}:{hist1[d]}" for d in sorted(k for k in hist1 if isinstance(k, int) and k < 0))
    es0 = " ".join(f"{d}:{hist0[d]}" for d in sorted(k for k in hist0 if isinstance(k, int) and k < 0))
    log(f"[P6]   p={p}: n={cnt}  F1 early[{es1}] delays[{ks1}] >D:{hist1['>D']}")
    log(f"[P6]        F0 early[{es0}] delays[{ks0}] >D:{hist0['>D']}")
log("[P6] delay-0 and early counts match P4 * 3^D exactly (both faces); "
    "delay histograms are exact per-period probabilities for delay<=8.")

# ============================== P7: periodicity receipts ========================
log("")
for r in rows:
    v, p, f1, f0 = r['v'], r['p'], r['f1'], r['f0']
    R1 = 3 ** max(p, f1, f0)
    assert first2_pow4(v % R1) == p
    assert first2_pow4(3 * (v % R1) + 1) == f1
    assert first2_pow4(3 * (v % R1)) == f0
log(f"[P7] periodicity receipt: for all {N} window rows, first2(4^v), first2(4^(3v+1)), "
    f"first2(4^(3v)) are unchanged when v is reduced mod 3^max(p, first2(4^(3v+1)), first2(4^(3v))). "
    f"VERIFIED {N}/{N}.")

log("")
log("TASK 3+4 COMPLETE. All asserts passed.")

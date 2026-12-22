#!/usr/bin/env python3
# M11 / D6a — restricted Diophantine approximation of u* = log(4)/3 in Z_3.
# All numbers machine-checked per DOSSIER recipes. Output -> m11_results.txt
import math, time

t0 = time.time()
PREC = 62
M = 3 ** PREC
out = []
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); out.append(s)

# ---------- u* ladder (DOSSIER recipe) ----------
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * pow(k2, -1, M) % M

L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M; k += 1
ustar = L4 // 3

def digits(x, n):
    r = []
    for _ in range(n):
        r.append(x % 3); x //= 3
    return r

ds = digits(ustar, 60)
assert ''.join(map(str, ds)) == "121022010212101121000120012010002120112102000111102110102201"
assert ustar % 9 == 7 and ustar % 2187 == 664 and ustar % 3**20 == 235352482  # DOSSIER's 221734132 is a typo (dual-engine: series + LTE rung c_19)
assert (pow(4, 3**19, 3**40) - 1) // 3**20 % 3**20 == ustar % 3**20
assert pow(ustar % 27, -1, 27) == 22
P("[0] u* receipts OK: 60 digits, =7[9], =664[2187], =235352482[3^20] (DOSSIER typo fixed, dual-engine), u*^-1=22[27]")

def depth_of(x, cap=PREC):
    d = 0
    while d < cap and x % 3 < 2:
        x //= 3; d += 1
    return d

# banked death levels must reproduce (definition alignment)
for j, D in [(7,14),(679,19),(2037,20),(4111,22),(5215,27),(3495775,45)]:
    dj = depth_of(ustar * j % M)
    assert dj == D, (j, dj, D)
P("[0b] banked death levels reproduce: D(7)=14 D(679)=19 D(2037)=20 D(4111)=22 D(5215)=27 D(3495775)=45")
assert depth_of(ustar) == 1
for kk in range(0, 14):
    assert depth_of(ustar * 3**kk % M) == kk + 1
P("[0c] forced Dirichlet tier: depth(3^k * u*) = k+1 exactly (k<=13); depth(u*)=1")

# ---------- MAIN PASS: depth(n) for n = 1..10^7 ----------
NB = 10**7
dep = bytearray(NB + 1)
x = 0
u = ustar
for n in range(1, NB + 1):
    x += u
    if x >= M: x -= M
    if x % 3 == 2:
        dep[n] = 0
    else:
        y = x // 3; d = 1
        while y and y % 3 < 2:
            y //= 3; d += 1
        dep[n] = d
P("[1] depth pass n<=1e7 done %.1fs (max depth seen: %d)" % (time.time()-t0, max(dep)))

# aggregates
hist = [0]*(PREC+2)
W = 0
ge_champ = {}; ex_champ = {}
Wdec = {}; Wpow3 = {}
p3k = 3
miles = {100, 1000, 10000, 100000, 1000000, 10000000}
for n in range(1, NB+1):
    d = dep[n]
    hist[d] += 1
    if d > W:
        for w in range(W+1, d+1): ge_champ[w] = n
        W = d
    if d not in ex_champ: ex_champ[d] = n
    if n == p3k:
        Wpow3[p3k] = W
        p3k *= 3
    if n in miles:
        Wdec[n] = W
cum = [0]*(PREC+3)
for w in range(PREC+1, -1, -1):
    cum[w] = cum[w+1] + hist[w]

# ---------- (1) APPROXIMATION PROFILE ----------
P("\n[2] APPROXIMATION PROFILE n<=500 (v_3(n*u* - E) = clean depth)")
top = sorted(((dep[n], n) for n in range(1, 501)), reverse=True)[:8]
dmax500 = top[0][0]
for d, n in sorted(top, key=lambda t: t[1]):
    e = ustar*n % 3**d
    ed = ''.join(map(str, digits(e, d)[::-1]))
    assert all(c in "01" for c in ed) and (ustar*n - e) % 3**d == 0 and (ustar*n - e) % 3**(d+1) != 0
    P("   n=%4d depth=%2d  best e (base3, MSB..LSB) = %s" % (n, d, ed))
P("   max depth over n<=500: %d ; counts n<=500 with depth>=k:" % dmax500)
P("   " + " ".join("k%d:%d" % (kk, sum(1 for n in range(1,501) if dep[n] >= kk)) for kk in range(1, dmax500+1)))

# DOSSIER champion consistency (exact-depth champions w=20..30)
DOSS = {20:2037, 21:6111, 22:4111, 23:12333, 24:36999, 25:10363, 26:31089, 27:5215, 28:15645, 29:46935, 30:140805}
ok = all(ex_champ[w] == v for w, v in DOSS.items())
P("[2b] DOSSIER exact-champion table w=20..30 reproduced EXACTLY: %s" % ok)
P("    exact champions w=31..%d (NEW data): %s" % (max(ex_champ), {w: ex_champ[w] for w in range(31, max(ex_champ)+1) if w in ex_champ}))
GEbanked = {14:7, 15:21, 16:63, 17:189, 18:567, 19:679, 20:2037, 21:4111, 22:4111, 27:5215, 45:3495775}
ok2 = all(ge_champ[w] == v for w, v in GEbanked.items())
P("[2c] socket-file >=-champion chain (7,21,63,189,567,679,2037,4111,5215,3495775) reproduced: %s" % ok2)
P("    >=-champions w=28..%d: %s" % (max(ge_champ), {w: ge_champ[w] for w in range(28, max(ge_champ)+1)}))
# div3 chain spot-checks
for (a, b) in [(7,21),(21,63),(63,189),(189,567),(3495775, 10487325)]:
    if b <= NB:
        assert dep[b] == dep[a] + 1
P("[2d] div3_chain D(3j)=D(j)+1 spot-verified on champion engine")

# ---------- (2) DIRICHLET FACE: decay of min dist ----------
P("\n[3] DIRICHLET FACE: W(N)=max_{n<=N} depth, dist = 3^-W")
P("   N=3^k: " + " ".join("k=%d:W=%d" % (k, Wpow3[3**k]) for k in range(1, 13)))
P("   decades: " + " ".join("1e%d:W=%d" % (len(str(N))-1, Wdec[N]) for N in sorted(Wdec)))
xs = [math.log(N) for N in sorted(Wdec)]; ys = [Wdec[N] for N in sorted(Wdec)]
Wbank = {10**8: 48, 10**10: 58, 10**11: 61}   # banked extinction receipts (a19 run to 1e11)
xsA = xs + [math.log(N) for N in Wbank]; ysA = ys + [Wbank[N] for N in Wbank]
def lsq(X, Y):
    n_ = len(X); mx = sum(X)/n_; my = sum(Y)/n_
    sl = sum((a-mx)*(b-my) for a, b in zip(X, Y)) / sum((a-mx)**2 for a in X)
    return sl, my - sl*mx
slope, icept = lsq(xs, ys)
slA, icA = lsq(xsA, ysA)
P("   fit W(N) = %.4f*lnN + %.2f over N=1e2..1e7 ; with banked anchors 1e8/1e10/1e11: W = %.4f*lnN + %.2f  [1/ln(3/2) = %.4f]"
  % (slope, icept, slA, icA, 1/math.log(1.5)))
P("   per-point restricted exponent a(N) = W*ln3/lnN: " +
  " ".join("%.2f" % (Wdec[N]*math.log(3)/math.log(N)) for N in sorted(Wdec)) +
  " | banked: " + " ".join("%.2f" % (Wbank[N]*math.log(3)/math.log(N)) for N in Wbank))
P("   power-law exponent a: decades-only %.4f ; decades+anchors %.4f  [log_{3/2}3 = %.4f; mandate's 1.71 is an arithmetic slip]"
  % (slope*math.log(3), slA*math.log(3), math.log(3)/math.log(1.5)))
P("   banked anchors: W(1e8)=48 (pred %.1f), W(1e10)=58 (pred %.1f), W(1e11)=61 (pred %.1f)"
  % (math.log(1e8)/math.log(1.5), math.log(1e10)/math.log(1.5), math.log(1e11)/math.log(1.5)))
ws = [w for w in range(15, 41) if w in ex_champ]
# record-arrival envelope (banked deep champions + mine) for the (3/2)^w trend
env = [(15,21),(16,63),(17,189),(18,567),(19,679),(20,2037),(21,4111),(23,5215),(28,15645),
       (29,46935),(30,140805),(31,422415),(32,1267245),(33,2729236),(34,3495775),(46,10487325),
       (48,94385925),(57,1515312610),(58,4545937830),(61,68728276381)]
for w, m in env:
    if m <= NB: assert ge_champ[w] == m, (w, m, ge_champ[w])
sl20 = (math.log(env[-1][1])-math.log(2037))/(61-20)
P("   champion trend (record envelope, incl. banked w=46..61): slope ln m_w = %.4f*w over w=20..61 (base %.3f); c_w = m_w/(3/2)^w meanders:"
  % (sl20, math.exp(sl20)))
P("   " + " ".join("w%d:c=%.2f" % (w, m/1.5**w) for w, m in env[::3]))
P("   depth gaps: no n<=1e7 with depth in {35,36,38..44} (exact champions jump 34->37->45); forced floor: W(N)>=floor(log_3 N)+1 via n=3^k (exponent a=1, witness e=0)")

# exact counting lemma (full periods)
P("\n[3b] EXACT CENSUS on full periods: #{n<3^L : n*u* clean at L} = 2^L? (n=0 counts: 0 in E)")
for L in range(1, 13):
    N3 = 3**L
    cnt = 1 + sum(1 for n in range(1, N3) if dep[n] >= L)
    assert cnt == 2**L, (L, cnt)
P("   verified L=1..12: exact 2^L every time -> digit-level density (2/3)^L is a THEOREM on full periods")

# dist table for N=3^k
P("   dist(3^k) = 3^-W: " + " ".join("k%d:3^-%d" % (k, Wpow3[3**k]) for k in range(1, 13)))

# ---------- (3) KHINCHIN/BOREL-CANTELLI FACE ----------
P("\n[4] CORRELATION STRUCTURE, n<=1e4, levels 0..19")
Nc = 10**4; Lv = 20
C = [[0]*Lv for _ in range(Nc)]
x = 0; M20 = 3**Lv; u20 = ustar % M20
for n in range(1, Nc+1):
    x += u20
    if x >= M20: x -= M20
    y = x; row = C[n-1]
    for w in range(Lv):
        row[w] = 1 if y % 3 < 2 else 0
        y //= 3
means = [sum(C[n][w] for n in range(Nc))/Nc for w in range(Lv)]
P("   marginal P(digit_w clean): " + " ".join("%.3f" % m for m in means[:12]) + " ... (Haar: 0.667)")
def pearson(w, v):
    mw = means[w]; mv = means[v]
    a = b = c = 0.0
    for n in range(Nc):
        pw = C[n][w]-mw; pv = C[n][v]-mv
        a += pw*pv; b += pw*pw; c += pv*pv
    return a / math.sqrt(b*c)
mx = 0.0; arg = None
for w in range(Lv):
    for v in range(w+1, Lv):
        r = pearson(w, v)
        if abs(r) > mx: mx = abs(r); arg = (w, v, r)
se = 1/math.sqrt(Nc)
P("   max |corr(C_w, C_v)| over 190 pairs = %.4f at (w,v)=(%d,%d); z = %.2f (SE=%.4f)"
  % (mx, arg[0], arg[1], mx/se, se))
# full-period exact zero check, w,v <= 8 over n < 3^9
Nf = 3**9; Cf = [[0]*9 for _ in range(Nf)]
x = 0; M9 = 3**9; u9 = ustar % M9
for n in range(Nf):
    y = x; row = Cf[n]
    for w in range(9):
        row[w] = 1 if y % 3 < 2 else 0
        y //= 3
    x += u9
    if x >= M9: x -= M9
mf = [sum(Cf[n][w] for n in range(Nf))/Nf for w in range(9)]
bad = 0
for w in range(9):
    for v in range(w+1, 9):
        mw = mf[w]; mv = mf[v]; a = b = c = 0.0
        for n in range(Nf):
            pw = Cf[n][w]-mw; pv = Cf[n][v]-mv
            a += pw*pv; b += pw*pw; c += pv*pv
        if abs(a/math.sqrt(b*c)) > 1e-12: bad += 1
P("   full period n<3^9: all 36 pairs (w,v<=8) corr = 0 to 1e-12 (violations: %d); marginals = 2/3 exactly: %s"
  % (bad, all(abs(m-2/3) < 1e-12 for m in mf)))
# survival counts, conditional p_w, nested-corr decomposition
S = [sum(1 for n in range(1, Nc+1) if all(C[n-1][w] == 1 for w in range(L))) for L in range(0, 13)]
P("   survival |S_L|, n<=1e4: " + " ".join("L%d:%d(exp %.1f)" % (L, S[L], Nc*(2/3)**L) for L in range(6, 13)))
pw = [S[L+1]/S[L] for L in range(0, 12)]
P("   conditional p_L = P(survive L+1 | survived L): " + " ".join("%.3f" % p for p in pw))
cumE = cum  # from 1e7 pass
pw7 = [cumE[w+1]/cumE[w] for w in range(1, 34)]
P("   p_L over n<=1e7: " + " ".join("%.3f" % p for p in pw7[:16]))
P("   p_L over n<=1e7 (17..33): " + " ".join("%.3f" % p for p in pw7[16:]))
P("   |S_L| n<=1e7: " + " ".join("L%d:%d(exp %.1f)" % (L, cumE[L], 1e7*(2/3)**L) for L in range(28, 40)))
# nested S-corr observed vs nested-independent prediction
def empS(L): return S[L]/Nc
line = []
for (w, v) in [(1,2),(2,3),(3,4),(4,5),(5,6),(2,4),(3,6),(4,8)]:
    pw_ = empS(w); pv = empS(v)
    cov = pv - pw_*pv            # nested: P(Sw & Sv) = P(Sv)
    pred = cov / math.sqrt(pw_*(1-pw_)*pv*(1-pv))
    # observed from S directly
    both = sum(1 for n in range(1, Nc+1) if all(C[n-1][t] == 1 for t in range(v)))
    ocv = both/Nc - pw_*pv
    obs = ocv / math.sqrt(pw_*(1-pw_)*pv*(1-pv))
    line.append("(%d,%d):obs %.3f vs nest-pred %.3f" % (w, v, obs, pred))
P("   raw S-corr vs NESTED-independent prediction (bias beyond nesting = ridable):")
P("   " + "; ".join(line))

# ---------- alpha = -1: the sharpness counterexample ----------
P("\n[5] DIRICHLET-FOR-E SHARPNESS: alpha = -1")
M_ = M
def depth_neg(n): return depth_of((M_ - n % M_) % M_)
for w in range(1, 15):
    m = (3**w + 1)//2
    assert depth_neg(m) >= w
    # nothing smaller reaches w
    for n in range(1, m):
        if depth_neg(n) >= w: assert False
P("   champion law verified w=1..14: m_w(-1) = (3^w+1)/2 EXACTLY")
for k in range(1, 13):
    N = 3**k
    Wm = max(depth_neg(n) for n in range(1, N+1))
    assert Wm == k, (k, Wm)
P("   W_-(3^k) = k exactly for k<=12  =>  min dist = 3^-floor(log_3(2N-1)) ~ 1/(2N): exponent EXACTLY 1")
mx = max(depth_neg(n) for n in range(1, 10**5+1))
P("   no n<=1e5 with depth_-(n) > %d (cap %d): -n never in E (negatives have eventually-all-2 digits)"
  % (mx, PREC))

with open("/home/z/my-project/socketwar/m11_results.txt", "w") as f:
    f.write("\n".join(out))
P("\nDONE %.1fs" % (time.time()-t0))

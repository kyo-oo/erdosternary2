import random, time, math
random.seed(20250911)
t0 = time.time()

PREC = 96
M3 = 3**PREC
POW = [3**i for i in range(PREC + 10)]

def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * pow(k2, -1, M3) % M3

L4 = 0; k = 1
while k < PREC + 6:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3
    k += 1
ustar = L4 // 3
uinv = pow(ustar, -1, M3)

def tdig(n, w):
    d = []
    for _ in range(w):
        d.append(n % 3); n //= 3
    return d

rec = "121022010212101121000120012010002120112102000111102110102201"
assert tdig(ustar, 60) == [int(c) for c in rec]
assert ustar % 9 == 7 and ustar % 2187 == 664 and ustar % 3**20 == 235352482
print("[t+%0.f s] u* ladder OK: 60-digit string + 7 mod 9 + 664 mod 2187 + 235352482 mod 3^20" % (time.time()-t0))

W_MAX = 85
UW = [ustar % POW[w+1] for w in range(W_MAX + 2)]
def dig(r, w):  # digit at 3-adic position w of r*u*
    return (r * UW[w]) // POW[w] % 3

# ---------- j-side run: champions m_w = min{j>=1 : D(j) >= w}, max depth over j<=B ----------
B = 2_000_000
S = list(range(1, B + 1))
mws = []; w = 0; Sw = {}
while S and w <= 44:
    S = [j for j in S if dig(j, w) < 2]
    w += 1
    if S:
        mws.append(S[0])
        if w >= 18: Sw[w] = S
    else: break
maxD_B = w - 1
print("[t+%.0f s] j-side: max clean depth over j<=%d : %d ; #levels: %d" % (time.time()-t0, B, maxD_B, len(mws)))
print("    m_w=min{j:D(j)>=w} (w=1..%d): %s" % (len(mws), mws))
# banked table = min{j : D(j) = w EXACTLY} (death-level champions) -- verify
BANKED = {20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,27:5215,28:15645,29:46935,30:140805}
for wv, v in BANKED.items():
    nxt = set(Sw.get(wv+1, []))
    dchamp = min(j for j in Sw[wv] if j not in nxt)
    assert dchamp == v, (wv, dchamp, v)
print("    banked champion table w=20..30 REPRODUCED (as min{j : D(j)=w exactly}; chain law D(3j)=D(j)+1 explains runs)")
assert mws[13] == 7 and mws[14] == 21   # D(7)=14 exactly (M11: 7*u14 - e = 3^14); D(21)=15

# ---------- address side: M_L by IFS, A(L) = max depth of canonical integers, A0 zero-run ----------
def gen_next(Mw, w):
    u1 = uinv % POW[w+1]
    return [3*r for r in Mw] + [(3*r + u1) % POW[w+1] for r in Mw]

Mcur = [0]
resA, resA0, minres, sizes_profile, extremal = {}, {}, {}, {}, {}
for L in range(1, 23):
    Mcur = gen_next(Mcur, L-1)
    assert len(Mcur) == 2**L
    minres[L] = min(r for r in Mcur if r)
    if L == 12:
        assert sorted(Mcur)[:8] == [0, 7, 21, 63, 97, 189, 265, 291]
    C = [r for r in Mcur if r]
    sizes = [len(C)]; lastC = C; w = L
    while C and w < W_MAX:
        C = [r for r in C if dig(r, w) < 2]
        w += 1; sizes.append(len(C))
        if C: lastC = C
    resA[L] = (w-1) if not C else W_MAX
    sizes_profile[L] = sizes
    extremal[L] = min(lastC)
    if L <= 20:
        C0 = [r for r in Mcur if r]; w = L
        while C0 and w < W_MAX:
            C0 = [r for r in C0 if dig(r, w) == 0]
            w += 1
        resA0[L] = (w-1) if not C0 else W_MAX
    if L <= len(mws):
        assert minres[L] == mws[L-1], (L, minres[L], mws[L-1])   # BRIDGE m_w = min(M_w\{0})
    if L >= 2:
        assert resA[L] >= resA[L-1]
print("[t+%.0f s] address side L<=22 done. BRIDGE m_w=min(M_w\\{0}) VERIFIED for w=1..%d; M_12 receipt OK"
      % (time.time()-t0, min(22, len(mws))))
# champion inversion cross-check where j-side covers
for L in range(1, 23):
    if resA[L] <= len(mws):
        winv = max([i+1 for i, m in enumerate(mws) if m < POW[L]] or [0])
        assert winv == resA[L], (L, winv, resA[L])
print("    INVERSION A(L)=max{w : m_w < 3^L} VERIFIED on overlap (dual engine)")

# ---------- sampling L = 23, 24 ----------
samp = {}
for L in (23, 24):
    uL = uinv % POW[L]
    best, bestj, best0 = L, 0, L
    for _ in range(100_000):
        e = random.getrandbits(L)
        if e == 0: continue
        j = e * uL % POW[L]
        p = j * ustar; w = L
        while w < W_MAX and (p // POW[w]) % 3 < 2: w += 1
        if w-1 > best: best = w-1; bestj = j
        q = e * uinv; w0 = L
        while w0 < W_MAX and (q // POW[w0]) % 3 == 0: w0 += 1
        if w0-1 > best0: best0 = w0-1
    samp[L] = (best, bestj, best0)
    print("    L=%d sampled 1e5: A>=%d (j=%d) ; A0>=%d" % (L, best, bestj, best0))

# ---------- analysis ----------
def slope(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    return sum((x-mx)*(y-my) for x, y in zip(xs, ys)) / sum((x-mx)**2 for x in xs)
Ls = list(range(2, 23)); Ls2 = list(range(12, 23))
print("\n== A(L) TABLE (exact) ==")
print(" L    A(L)  A/L    A0(L)  j*=argmax   log3(j*)/A  j*/3^L")
for L in Ls:
    j = extremal[L]; A = resA[L]
    a0 = resA0.get(L, None)
    a0s = ("%6d" % a0) if a0 else "     -"
    print("%3d %6d %5.2f %s %11d %9.3f %9.4f" % (L, A, A/L, a0s, j, math.log(j,3)/A, j/3**L))
print("sampled: L=23: A>=%d ; L=24: A>=%d" % (samp[23][0], samp[24][0]))
print("slopes: A/L (L=2..22): %.3f | (L=12..22): %.3f | A0/L (L=2..20): %.3f"
      % (slope(Ls,[resA[L] for L in Ls]), slope(Ls2,[resA[L] for L in Ls2]),
         slope(list(range(2,21)),[resA0[L] for L in range(2,21)])))
print("[log_1.5(3)=%.4f ; log_1.5(2)=%.4f ; 1+log_3(2)=%.4f]"
      % (math.log(3)/math.log(1.5), math.log(2)/math.log(1.5), 1+math.log(2,3)))
print("(A(22)-22)/22 = %.3f ; (A(20)-20)/20 = %.3f" % ((resA[22]-22)/22, (resA[20]-20)/20))
# bridge j*(L) = m_{A(L)}
ok = [L for L in Ls if resA[L] <= len(mws)]
for L in ok: assert extremal[L] == mws[resA[L]-1], (L, extremal[L], mws[resA[L]-1])
print("j*(L) == m_{A(L)} VERIFIED for L in %s (extremal address = champion address)" % ok)

print("\n== DECAY PROFILE |N_{L,k}| = #level-L addresses surviving k extra levels (L=20) ==")
pr = sizes_profile[20]
for k in range(0, 13):
    print("  k=%2d  %8d   vs 2^20(2/3)^k = %8d  ratio %.3f" % (k, pr[k], int(2**20*(2/3)**k), pr[k]/(2**20*(2/3)**k)))
ks = list(range(0, 12))
print("  fit d(ln|N|)/dk = %.4f  [ln(2/3) = %.4f]"
      % (slope(ks, [math.log(max(pr[k],1)) for k in ks]), math.log(2/3)))
pr16 = sizes_profile[16]
print("  L=16 check: k=1..6:", [pr16[k] for k in range(1,7)],
      "ratios:", ["%.3f" % (pr16[k]/(2**16*(2/3)**k)) for k in range(1,7)])

print("\n== EXTREMAL PATTERNS ==")
def addr_str(j, w):
    p = j * ustar
    return ''.join(str((p // POW[i]) % 3) for i in range(w))
def maxrun(s, ch):
    b = c = 0
    for x in s:
        c = c + 1 if x == ch else 0
        b = max(b, c)
    return b
for L in (16, 19, 22):
    j = extremal[L]; A = resA[L]; s = addr_str(j, A); suf = s[L:]
    ac = max((sum(1 for i in range(len(suf)-p) if suf[i]==suf[i+p])/(len(suf)-p), p) for p in range(1, min(12, len(suf)-1)))[0] if len(suf) > 2 else 0
    print("L=%2d A=%2d j*=%d  max0run=%d max1run=%d (rand~%.1f)  suffixAutocorrMax=%.2f (rand 0.5)"
          % (L, A, j, maxrun(s,'0'), maxrun(s,'1'), math.log(len(s),2), ac))
    print("   addr[%d:]: %s" % (L, suf))
print("champion tail: m_w w=%d..%d: %s" % (max(31, len(mws)-4), len(mws), mws[max(30,len(mws)-5):]))
print("[t+%.0f s] ALL DONE" % (time.time()-t0))

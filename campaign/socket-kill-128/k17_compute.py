import time, math, random, statistics as st
t0 = time.time()

PREC = 65
P3 = [3**i for i in range(PREC + 3)]
M3 = 3**PREC

def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * inv(k2, M3) % M3
L4 = 0; k = 1
while k < PREC + 10:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
ustar = L4 // 3
ud = ''.join(str((ustar // P3[i]) % 3) for i in range(60))
assert ud == "121022010212101121000120012010002120112102000111102110102201"
assert ustar % 9 == 7 and ustar % 2187 == 664
print("[0] ustar verified (60 digits, 7 mod 9, 664 mod 2187)", round(time.time() - t0, 1))

def depth(j, L=PREC):
    x = j * ustar % P3[L]; w = 0
    while w < L and x % 3 != 2: x //= 3; w += 1
    return w

rng = random.Random(7)
okdiv = all(depth(3*j) == depth(j) + 1 for j in [1,2,3,4,5,7,10,13,679,2037,5215,3495775,94385925,1515312610] + [rng.randrange(1, 10**7) for _ in range(500)])
print("[0b] div3 law D(3j)=D(j)+1 on 514 j's:", okdiv)

# brute-force early exactly-level champions (belt & suspenders)
first = {}
for j in range(1, 300000):
    d = depth(j)
    if d not in first: first[d] = j
print("[0c] brute champions d=1..12:", [first.get(v) for v in range(1, 13)])

W = 10**10; WMAX = 48
v0 = 0
while P3[v0 + 1] <= W: v0 += 1
print("[0d] full-sieve crossover v0 =", v0, "(2^v0 =", 2**v0, ")")

S = [0]
chD, X, mrec, Y = {}, {}, {}, {}

def stats_full(v, S):
    u2 = ustar % P3[v + 1]; Pv = P3[v]
    bch = bx = mn = yn = None
    for r in S:
        if r > 0:
            if mn is None: mn = r
            if r % 3 == 1 and yn is None: yn = r
        c = (2 - (r * u2 % P3[v + 1]) // Pv) % 3
        j = r if c == 0 else r + Pv * c
        if j >= 1:
            if bch is None or j < bch: bch = j
            if r % 3 == 1 and (bx is None or j < bx): bx = j
    return bch, bx, mn, yn

for v in range(1, v0 + 1):
    u1 = ustar % P3[v]; Pm = P3[v - 1]; S2 = []; ap = S2.append
    for r in S:
        forb = (2 - (r * u1 % P3[v]) // Pm) % 3
        for t in range(3):
            if t != forb: ap(r + t * Pm)
    S = sorted(S2)
    assert len(S) == 2**v, (v, len(S))
    chD[v], X[v], mrec[v], Y[v] = stats_full(v, S)
print("[1] full phase done (v<=%d), census 2^w exact, |M_%d|=%d" % (v0, v0, len(S)), round(time.time() - t0, 1))

sizes = {}
for v in range(v0 + 1, WMAX + 1):
    u1 = ustar % P3[v]; Pm = P3[v - 1]; S2 = []; ap = S2.append
    for r in S:
        if r > W: break
        forb = (2 - (r * u1 % P3[v]) // Pm) % 3
        for t in range(3):
            c = r + t * Pm
            if c <= W and t != forb: ap(c)
    S = sorted(S2); sizes[v] = len(S)
    u2 = ustar % P3[v + 1]; Pv = P3[v]
    bch = bx = mn = yn = None
    for r in S:
        if r > 0:
            if mn is None: mn = r
            if r % 3 == 1 and yn is None: yn = r
        if (r * u2 % P3[v + 1]) // Pv == 2:   # c(r)=0: r itself dies at level v
            if r >= 1 and (bch is None or r < bch): bch = r
            if r % 3 == 1 and r >= 1 and (bx is None or r < bx): bx = r
    chD[v] = min(3 * chD[v - 1], bch if bch is not None else 10**30)
    X[v] = bx; mrec[v] = mn; Y[v] = yn
print("[2] bounded sieve done to w=%d" % WMAX, round(time.time() - t0, 1))
print("    sieve sizes (density (2/3)^w check):",
      {v: (sizes[v], round(W * (2/3)**v)) for v in (21, 25, 30, 35, 40, 45, 48)})

print("[3] champion table w: j (T/P, c=j/(3/2)^w):")
for a in range(1, 49, 8):
    print("   ", " ".join("%d:%d(%s,%.2f)" % (v, chD[v], 'T' if v > 1 and chD[v] == 3*chD[v-1] else 'P', chD[v]/1.5**v) for v in range(a, min(a+8, 49))))

M10 = {19:679,20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,27:5215,28:15645,29:46935,30:140805,
       31:422415,32:1267245,33:2729236,34:6691891,35:20075673,36:19888069,37:7184974,38:21554922,45:3495775,46:10487325}
print("[4] M10/DOSSIER champions reproduced:", all(chD[v] == val for v, val in M10.items()))
print("    depth checks: all D(chD[w])=w:", all(depth(chD[v]) == v for v in range(1, 49)))
print("    recursion identity exact in FULL phase (w=2..%d):" % v0, all(chD[v] == min(3*chD[v-1], X[v]) for v in range(2, v0+1)))
print("    chD[47], chD[48]:", chD[47], chD[48], "tower:", chD[48] == 3*chD[47])
print("    banked anchors D():", depth(94385925), depth(1515312610), depth(68728276381), "(expect 48 57 61)")
print("    early brute cross-check (w<=12):", all(chD[v] == first[v] for v in range(1, 13) if v in first))
print("    death criterion digit_w(chD*u*)=2, all w<=48:",
      all((chD[v]*ustar % P3[v+1]) // P3[v] == 2 for v in range(1, 49)))
print("    kill-rule form digit_w(j)+digit_w(j*u*)==2 (mod 3), all w:",
      all(((chD[v]//P3[v])%3 + (chD[v]*ustar % P3[v+1])//P3[v]) % 3 == 2 for v in range(1, 49)))
print("    2-of-3 lifts at champion ancestry, all w:",
      all(len([t for t in range(3) if (((chD[v] % P3[v-1]) + t*P3[v-1])*ustar % P3[v])//P3[v-1] != 2]) == 2 for v in range(2, 49)))

ind = [1 if chD[v] != 3*chD[v-1] else 0 for v in range(2, 49)]
rate = st.mean(ind)
tt = sum(1 for i in range(len(ind)-1) if ind[i] and ind[i+1]); tf = sum(1 for i in range(len(ind)-1) if ind[i] and not ind[i+1])
ft = sum(1 for i in range(len(ind)-1) if not ind[i] and ind[i+1]); ff = sum(1 for i in range(len(ind)-1) if not ind[i] and not ind[i+1])
print("[5] fresh-takeover rate:", round(rate, 3), "(model 0.5); P(fresh|fresh)=", round(tt/(tt+tf), 3) if tt+tf else None,
      " P(fresh|tower)=", round(ft/(ft+ff), 3) if ft+ff else None, "(%d/%d/%d/%d)" % (tt, tf, ft, ff))
xseq = [X[v]/1.5**v for v in range(2, 49) if X[v]]
cseq = [chD[v]/1.5**v for v in range(5, 49)]
def lag1(s):
    a = s[:-1]; b = s[1:]; ma = st.mean(a); mb = st.mean(b)
    va = st.pvariance(a)
    return sum((x-ma)*(y-mb) for x, y in zip(a, b))/len(a)/va if va else 0.0
print("    x_w=X_w/(3/2)^w: n=%d mean=%.2f (model 6) median=%.2f max=%.1f lag1=%.2f" % (len(xseq), st.mean(xseq), st.median(xseq), max(xseq), lag1(xseq)))
print("    c_w=chD/(3/2)^w (w=5..48): mean=%.2f (model 3) median=%.2f (3ln2=2.08) min=%.3f max=%.2f lag1=%.2f" % (
    st.mean(cseq), st.median(cseq), min(cseq), max(cseq), lag1(cseq)))

chains = []; birth = 2
for v in range(3, 49):
    if chD[v] != 3*chD[v-1]: chains.append((birth, chD[birth], v - birth)); birth = v
chains.append((birth, chD[birth], 48 - birth + 1))
print("[6] champion chains (birth_w, root, ride_len):", chains)
print("    ride_len vs c0 at birth:", [(c[2], round(chD[c[0]]/1.5**c[0], 3)) for c in chains])
rides = []; birth = 2
for v in range(3, 49):
    if mrec[v] != 3*mrec[v-1]: rides.append((birth, mrec[birth], v - birth)); birth = v
rides.append((birth, mrec[birth], 48 - birth + 1))
print("[7] record chains (birth, m, ride):", rides)
print("    record identity m_w=min(3m_{w-1},Y_w) all w:",
      all(mrec[v] == min(3*mrec[v-1], Y[v]) for v in range(2, 49) if Y[v]))
print("    m_45..m_48:", [mrec[v] for v in (45, 46, 47, 48)], "(3495775-chain towers:",
      [3**k*3495775 for k in range(1, 5)])

lr = [math.log(chD[v]/chD[v-1]) for v in range(2, 49)]
print("[8] mean per-level ln-ratio w=2..48: %.4f (ln(3/2)=%.4f); endpoint bias (ln c48-c1)/47=%.4f" % (
    st.mean(lr), math.log(1.5), (math.log(chD[48]/1.5**48) - math.log(chD[1]/1.5))/47))
lr2 = [math.log(chD[v]/chD[v-1]) for v in range(19, 39)]
print("    window w=19..38 (M04 window): mean ln-ratio=%.4f; endpoint bias=%.4f" % (
    st.mean(lr2), (math.log(chD[38]/1.5**38) - math.log(chD[19]/1.5**19))/19))
def ols(xs, ys):
    mx = st.mean(xs); my = st.mean(ys)
    return sum((x-mx)*(y-my) for x, y in zip(xs, ys))/sum((x-mx)**2 for x in xs)
print("    OLS slope ln(chD) vs w: full=%.4f  19..38=%.4f  record m_w full=%.4f" % (
    ols(range(1, 49), [math.log(chD[v]) for v in range(1, 49)]),
    ols(range(19, 39), [math.log(chD[v]) for v in range(19, 39)]),
    ols(range(1, 49), [math.log(mrec[v]) for v in range(1, 49)])))
d1 = {v: depth(3*chD[v-1] + 1) for v in range(2, 49)}
print("[9] +1-child of champion: survives level w in %d/47 cases; rel depth D(3j+1)-(w-1) first 14:" % (
    sum(1 for v in range(2, 49) if d1[v] >= v)), [d1[v]-v+1 for v in range(2, 16)])
print("    X_w (fresh minima) w=19..48:", [X[v] for v in range(19, 49)])
print("[10] total time", round(time.time() - t0, 1))

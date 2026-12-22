import sys, time
from collections import Counter
t0 = time.time()
def v3i(n):
    if n == 0: return 10**9
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
PREC = 200
M = 3**PREC
L4 = 0
for k in range(1, PREC + 6):
    kk = k; vv = 0
    while kk % 3 == 0: kk //= 3; vv += 1
    t = pow(3, k - vv, M) * pow(kk, -1, M) % M
    if k % 2 == 0: t = (-t) % M
    L4 = (L4 + t) % M
ustar = L4 // 3
assert L4 % 3 == 0 and ustar % 3**20 == 235352482

def exp3_3e(e, N):
    # exp_3(3e) mod 3^N  (e need only be given mod 3^(N-1))
    Mn = 3**N
    if N == 1: return 1 % Mn
    e %= 3**(N - 1)
    nmax = 2 * N + 14
    vF = [0]*(nmax+1); uF = [1]*(nmax+1)
    for i in range(1, nmax+1):
        vi = v3i(i); vF[i] = vF[i-1] + vi; uF[i] = uF[i-1] * (i // 3**vi) % Mn
    s = 1 % Mn
    for n in range(1, nmax+1):
        w = n - vF[n]
        if w >= N: continue
        s = (s + pow(3, w, Mn) * pow(e, n, Mn) * pow(uF[n], -1, Mn)) % Mn
    return s
assert exp3_3e(ustar, 41) == 4

def Elist(k):
    E = [0]
    for i in range(k): E = E + [x + 3**i for x in E]
    return E
def dgs(n, k):
    d = []
    for _ in range(k): d.append(n % 3); n //= 3
    return d
def P(*a):
    print(*a); sys.stdout.flush()

P("### S07-A receipts  t=%.0fs" % (time.time()-t0))
P("ustar mod 3^20 =", ustar % 3**20, " exp3(3*ustar)==4 mod 3^41:", exp3_3e(ustar, 41) == 4)

P("--- 1. IMAGE CENSUS: exp3(3E)_k = {exp3(3e) mod 3^k, e in E} ---")
for k in range(4, 13):
    img = {exp3_3e(e, k) for e in Elist(k-1)}
    P(f"k={k} |exp3(3E)_k|={len(img)}  2^(k-1)={2**(k-1)}  all==1 mod 3: {all(x%3==1 for x in img)}")

P("--- 2. DIGIT FACE: digit_i(exp3(3e)) = e_(i-1) + Phi_i(e_0..e_(i-2)) mod 3 ---")
for i in range(1, 9):
    tab = {}; ok = True
    for e in Elist(i):
        di = dgs(exp3_3e(e, i+1), i+1)[i]
        de = dgs(e, i)
        key = tuple(de[:i-1]); phi = (di - de[i-1]) % 3
        if key in tab: ok &= (tab[key] == phi)
        else: tab[key] = phi
    c = Counter(tab.values())
    P(f"i={i} well-defined={ok} inputs={len(tab)} Phi counts 0/1/2 = {c.get(0,0)}/{c.get(1,0)}/{c.get(2,0)}")

P("--- 2b. does the image keep the Cantor shape? |img_k cap E_k| ---")
for k in range(4, 11):
    img = {exp3_3e(e, k) for e in Elist(k-1)}
    Ek = set(Elist(k))
    inter = img & Ek
    P(f"k={k} |img∩E|={len(inter)} |img|={len(img)} ratio={len(inter)/len(img):.4f}")

P("--- 3. INTERSECTION CENSUS k=6..14, j<=3^k: A=4^j in exp3(3E)  B=4^j in E ---")
res = {}
for k in range(6, 15):
    Mn = 3**k
    assert pow(4, 3**(k-1), Mn) == 1 and pow(4, 3**(k-2), Mn) != 1
    img = {exp3_3e(e, k) for e in Elist(k-1)}
    Ek = set(Elist(k))
    A = B = 0; seenA = set(); seenB = set(); minjA = minjB = -1
    p4 = 4
    for j in range(1, 3**k + 1):
        if p4 in img:
            A += 1; seenA.add(p4)
            if minjA < 0: minjA = j
        if p4 in Ek:
            B += 1; seenB.add(p4)
            if minjB < 0: minjB = j
        p4 = p4 * 4 % Mn
    res[k] = (A, len(seenA), B, len(seenB), minjA, minjB)
    P(f"k={k}: A={A} (pred 3*2^(k-1)={3*2**(k-1)}) distinctA={len(seenA)} (pred 2^(k-1)={2**(k-1)}) | "
      f"B={B} distinctB={len(seenB)} minjA={minjA} minjB={minjB}  t={time.time()-t0:.0f}s")

P("--- 3b. A-face == M_(k-1) (dual census, direct clean count) ---")
for k in range(6, 11):
    Mn = 3**(k-1); cnt = 0
    for j in range(3**(k-1)):
        if all(d < 2 for d in dgs(j*ustar % Mn, k-1)): cnt += 1
    P(f"k={k}: |M_(k-1)| direct={cnt}  vs distinctA={res[k][1]}  equal={cnt==res[k][1]}")

P("--- 4. 4-POWER SIDE: depth = first ternary digit 2 (99 = fully clean integer) ---")
P("j : depth(4^j) : depth(R_j), R_j=(4^j-1)/3   [j<=60]")
maxdep = 0; clean4 = []; cleanR = []
for j in range(1, 61):
    n = 4**j
    dep = next((i for i, x in enumerate(dgs(n, 90)) if x == 2), 99)
    R = (n-1)//3
    depR = next((i for i, x in enumerate(dgs(R, 90)) if x == 2), 99)
    if dep == 99: clean4.append(j)
    if depR == 99: cleanR.append(j)
    maxdep = max(maxdep, dep if dep < 99 else 0)
    if j <= 30: P(f"j={j} depth(4^j)={dep} depth(R_j)={depR}")
P(f"fully-clean 4^j for j<=60: {clean4}   fully-clean repunits R_j j<=60: {cleanR}")
P(f"max finite depth(4^j), j<=60: {maxdep}")

P("--- 4b. deeper: max depth(4^j) for 61<=j<=300 ---")
md = 0; arg = 0
for j in range(61, 301):
    dep = next((i for i, x in enumerate(dgs(4**j, 90)) if x == 2), 99)
    if dep < 99 and dep > md: md = dep; arg = j
P(f"max finite depth(4^j) for 61<=j<=300: {md} at j={arg}")
P("DONE-A t=%.0fs" % (time.time()-t0))

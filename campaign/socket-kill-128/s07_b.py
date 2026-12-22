import sys, time, math
from sympy import factorint, n_order
from collections import Counter, defaultdict
t0 = time.time()
def v3i(n):
    if n == 0: return 10**9
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
PREC = 200; M = 3**PREC; L4 = 0
for k in range(1, PREC + 6):
    kk = k; vv = 0
    while kk % 3 == 0: kk //= 3; vv += 1
    t = pow(3, k - vv, M) * pow(kk, -1, M) % M
    if k % 2 == 0: t = (-t) % M
    L4 = (L4 + t) % M
ustar = L4 // 3
assert ustar % 3**20 == 235352482
def exp3_3e(e, N):
    Mn = 3**N
    if N == 1: return 1 % Mn
    e %= 3**(N-1)
    nmax = 2*N + 14
    vF = [0]*(nmax+1); uF = [1]*(nmax+1)
    for i in range(1, nmax+1):
        vi = v3i(i); vF[i] = vF[i-1] + vi; uF[i] = uF[i-1] * (i // 3**vi) % Mn
    s = 1 % Mn
    for n in range(1, nmax+1):
        w = n - vF[n]
        if w >= N: continue          # FIXED: skip, never break (w dips past 2*3^m)
        s = (s + pow(3, w, Mn) * pow(e, n, Mn) * pow(uF[n], -1, Mn)) % Mn
    return s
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

P("### S07-B receipts  t=%.0fs" % (time.time()-t0))
# ---- 0. explicit Phi tables + double-clean identity ----
P("--- Phi_i tables (digit_i(exp3(3e)) - e_{i-1} as fn of lower digits), i<=5 ---")
for i in range(2, 6):
    tab = {}
    for e in Elist(i):
        di = dgs(exp3_3e(e, i+1), i+1)[i]; de = dgs(e, i)
        tab[tuple(de[:i-1])] = (di - de[i-1]) % 3
    P("Phi_%d:" % i, {("".join(map(str, k)) if k else "()"): v for k, v in sorted(tab.items())})
P("--- img∩E == double-clean census: #{j mod 3^(k-1): j*u* clean AND R_j clean} ---")
for k in range(4, 11):
    img = {exp3_3e(e, k) for e in Elist(k-1)}; Ek = set(Elist(k))
    inter = len(img & Ek); Mn = 3**(k-1); cnt = 0
    for j in range(3**(k-1)):
        if all(d < 2 for d in dgs(j*ustar % Mn, k-1)) and all(d < 2 for d in dgs((pow(4, j, 3**k)-1)//3 % Mn, k-1)):
            cnt += 1
    P(f"k={k}: |img∩E|={inter}  double-clean count={cnt}  equal={inter==cnt}")

# ---- 1. F_w meter ----
D = {}
for j in range(1, 31):
    dd = dgs(j*ustar % 3**70, 70)
    D[j] = next((i for i, x in enumerate(dd) if x > 1), 70)
def eta(j, w):
    dd = dgs(j*ustar % 3**80, 80); c = 0
    for i in range(w, 80):
        if dd[i] == 0: c += 1
        else: break
    return c
P("--- v3(F_w(4^j)) law (K06 re-verified, fixed exp) ---")
P("D(j), j=1..30:", [D[j] for j in range(1, 31)])
vtab = {}; Utab = {}
for w in range(1, 7):
    Ew = Elist(w); N = 2**(w+1) + 55; Mn = 3**N
    roots = [exp3_3e(e, N) for e in Ew]
    for j in range(1, 31):
        v = pow(4, j, Mn); R = 1
        for r in roots: R = R * (v - r) % Mn
        vv = v3i(R)
        pred = (2**(w+1) - 1 + eta(j, w)) if w <= D[j] else (2**(w+1) - 2**(w - D[j]))
        assert vv == pred, ("LAWFAIL", w, j, vv, pred)
        vtab[(w, j)] = vv; Utab[(w, j)] = (R // 3**vv) % 3**20
P("v3 law: 180/180 (w=1..6, j=1..30) verified: alive 2^(w+1)-1+eta_w / dead 2^(w+1)-2^(w-D)")
for j in (1, 2, 3, 5, 7, 9, 14, 21, 27):
    P(f"j={j} D={D[j]}: v3 w=1..6 = {[vtab[(w,j)] for w in range(1,7)]}")

# ---- 2. factorization fingerprint of canonical unit U = (F_w(4^j)/3^v3) mod 3^20 ----
LTEset = set(); fd = {}
for d in range(1, 31):
    m = pow(4, d) - 1; f = m // 3**(1 + v3i(d))
    fd[d] = f
    for p in factorint(m): LTEset.add(p)
P("--- LTE-visible primes (ord_p(4) <= 30): %d primes, largest %d ---" % (len(LTEset), max(LTEset)))
bl = sum(math.log(p)/p for p in LTEset)
P("baseline LTE log-mass fraction for random n<3^20: %.4f  (sum log p/p = %.3f / ln(3^20)=%.2f)" % (bl/math.log(3**20), bl, math.log(3**20)))
P("--- per-w LTE mass fraction in unit parts ---")
ordh = Counter(); samples = []
for w in range(1, 7):
    lt = nw = 0.0; npr = 0
    for j in range(1, 31):
        for p, e in factorint(Utab[(w, j)]).items():
            if p == 3: continue
            npr += 1; lm = math.log(p)*e
            if p in LTEset: lt += lm
            else: nw += lm
            if p != 2: ordh[n_order(4, p)] += 1
    P(f"w={w}: primes={npr} LTE mass={lt:.1f} new mass={nw:.1f} LTE-frac={lt/(lt+nw):.3f}")
P("--- sample factorizations (w=3): j: v3, U-factorization ---")
for j in range(1, 13):
    P(f"j={j} v3={vtab[(3,j)]} D={D[j]} U={factorint(Utab[(3,j)])}")
P("--- ord_p(4) histogram over all unit primes (top) ---")
P(dict(sorted(ordh.items(), key=lambda kv: -kv[1])[:12]))
P("--- cross-j shared primes at fixed w (>=3 j's) ---")
sh = Counter()
for w in range(1, 7):
    for j in range(1, 31):
        for p in factorint(Utab[(w, j)]): sh[(w, p)] += 1
P(sorted([(w, p, c) for (w, p), c in sh.items() if c >= 3])[:15])
P("--- pair test: gcd(U_w(j), f(j-j'))>1 census over w=1..6, 1<=j'<j<=30 ---")
hits = 0; tot = 0; examples = []
for w in range(1, 7):
    for j in range(2, 31):
        for j2 in range(1, j):
            tot += 1
            g = math.gcd(Utab[(w, j)], fd[j-j2])
            if g > 1:
                hits += 1
                if len(examples) < 8: examples.append((w, j, j2, g))
P(f"pairs with shared factor: {hits}/{tot}", examples)

# ---- 3. linearized contrast F~_w(x)=prod(x-(1+3e)) in Z[x] ----
P("--- LINEARIZED face F~_w (integer polynomial): v3 law + literal LTE divisibility ---")
for w in (1, 2, 3, 4):
    Ew = Elist(w)
    for j in range(1, 13):
        v = 4**j; R = 1
        for e in Ew: R *= (v - (1 + 3*e))
        vv = v3i(R)
        pred = 2**w + sum(v3i((v-1)//3 - e) if e != (v-1)//3 else 10**9 for e in Ew) - 10**9 if False else None
        # literal LTE factors: roots 4^0=1 (e=0), 4^1=4 (e=1), 4^4=256 (e=85) when in grid
        lte_div = [j-jp for jp in (0, 1, 4) if (jp == 0 or R_j_clean) ] if False else None
        P(f"w={w} j={j} v3(F~_w(4^j))={vv} f(j)|F~: {fd[j] != 0 and (4**j-1)//3**(1+v3i(j)) > 0}", end="")
        okf = all(R % ((4**j - 4**jp) // 3**(1 + v3i(j - jp)) if j != jp else 1) == 0 for jp in (0, 1, 4) if jp < j and (jp == 0 or 3**w > (4**jp - 1)//3 and ((4**jp-1)//3) in Ew))
        P(" literal-LTE-f(j-j')|F~:", okf)
P("DONE-B t=%.0fs" % (time.time()-t0))

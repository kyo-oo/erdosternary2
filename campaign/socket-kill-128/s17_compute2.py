import time, random, math
from collections import deque
t0 = time.time()
LOG = open('/home/z/my-project/socketwar/s17_run2.log', 'w')
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True); LOG.write(s + '\n'); LOG.flush()

def ustar(prec):
    M = 3**prec
    L4 = 0
    for k in range(1, prec + 5):
        k2 = k; v = 0
        while k2 % 3 == 0: k2 //= 3; v += 1
        t = pow(3, k - v, M) * pow(k2, -1, M) % M
        if k % 2 == 0: t = (-t) % M
        L4 = (L4 + t) % M
    assert L4 % 3 == 0
    return L4 // 3
PREC = 52
US = ustar(PREC); assert US % 3**20 == 235352482
USi = pow(US, -1, 3**PREC)

Elist = {0: [0]}
for k in range(1, 13):
    Elist[k] = Elist[k-1] + [x + 3**(k-1) for x in Elist[k-1]]
def clean(t, k):
    for _ in range(k):
        if t % 3 == 2: return False
        t //= 3
    return True

def out_edges(n, s):
    r = []
    if s % 3 != 2: r.append((0, s // 3))
    if (n + s) % 3 != 2: r.append((1, (n + s) // 3))
    return r

W_DP = 265
def analyze(n0):
    n = n0
    while n % 3 == 0: n //= 3
    R = {0}; dq = deque([0])
    while dq:
        s = dq.popleft()
        for a, s2 in out_edges(n, s):
            if s2 not in R: R.add(s2); dq.append(s2)
    out = {s: out_edges(n, s) for s in R}
    alive = set(R)
    while True:
        dead = {s for s in alive if not any(s2 in alive for a, s2 in out[s])}
        if not dead: break
        alive -= dead
    Sn = any(a == 1 and s2 in alive for s in R for a, s2 in out[s])
    # thin (rho=1) test: surviving core a permutation?
    core = {s for s in alive if s in R}
    core_out = {s: [s2 for a, s2 in out[s] if s2 in core] for s in core}
    thin = all(len(v) <= 1 for v in core_out.values()) and \
           all(sum(1 for s in core if s2 in core_out[s]) <= 1 for s2 in core)
    v = {0: 1}; u = {0: 0}
    Ns = []; Us = []
    for w in range(W_DP):
        v2 = {}; u2 = {}
        for s, c in v.items():
            uu = u.get(s, 0)
            for a, s2 in out[s]:
                v2[s2] = v2.get(s2, 0) + c
                u2[s2] = u2.get(s2, 0) + uu + (c if a == 1 else 0)
        v, u = v2, u2
        Ns.append(sum(v.values())); Us.append(sum(u.values()))
    d = 0
    for w in range(W_DP):
        if Us[w] > 0: d = w + 1
    if Sn: assert Us[110] > 0 and Us[W_DP-1] > 0; d = None
    else: assert Us[W_DP-1] == 0
    rho = Ns[W_DP-1] / Ns[W_DP-2] if Ns[W_DP-2] else 1.0
    return dict(n0=n0, nf=n, nstates=len(R), Sn=Sn, d=d, Ns=Ns, Us=Us,
                rho=rho, thin=thin)

res = {n: analyze(n) for n in range(2, 101)}
for n in range(2, 101):
    if n % 3 == 2: assert not res[n]['Sn']
    if n % 3 == 1: assert res[n]['Sn'], n
Eint = [n for n in range(2, 101) if n % 3 and clean(n, 7)]
for n in Eint: assert res[n]['Sn']
# strip-3 law: E ∩ E/(3m) = E ∩ E/m  (check N_k identical)
for m in (7, 5, 16, 19, 25):
    assert res[3*m % 100 if 3*m <= 100 else 3*m]['Ns'][:40] == res[m]['Ns'][:40] if 3*m <= 100 else True
for m in range(2, 34):
    if 3*m <= 100:
        assert (res[3*m]['Sn'] == res[m]['Sn']) and (res[3*m]['Ns'][:60] == res[m]['Ns'][:60]), m
P('# n=2..100: ALL 3-free n≡1 mod 3 SURVIVE, ALL n≡2 mod 3 dead (d=0); strip-3 law N_k(3m)=N_k(m) verified')
P('# DP-vs-brute (k=4,6,8,10,12; n<=50 3-free):',
   sum(1 for n in range(2,51) if n%3 for k in (4,6,8,10,12)
       if sum(1 for x in Elist[k] if clean(n*x % 3**k, k)) != res[n]['Ns'][k-1]), 'mismatches')

# ---------- EXTENDED SCAN n <= 400 (graph only) ----------
cnt1 = 0; bad = []
for n in range(2, 401):
    nf = n
    while nf % 3 == 0: nf //= 3
    R = {0}; dq = deque([0])
    while dq:
        s = dq.popleft()
        for a, s2 in out_edges(nf, s):
            if s2 not in R: R.add(s2); dq.append(s2)
    out = {s: out_edges(nf, s) for s in R}
    alive = set(R)
    while True:
        dead = {s for s in alive if not any(s2 in alive for a, s2 in out[s])}
        if not dead: break
        alive -= dead
    Sn = any(a == 1 and s2 in alive for s in R for a, s2 in out[s])
    if nf % 3 == 1:
        cnt1 += 1
        if not Sn: bad.append(n)
    else:
        assert not Sn, n
P('# extended scan n<=400 (canonical 3-free): %d n with 3-free part ≡1 mod 3, ALL survive; exceptions: %s' % (cnt1, bad))

# ---------- CENSUS TABLE ----------
P()
P('## CENSUS |E_k ∩ E_k/n| k=4..12 (3∤n, n=2..50); d(n); rho_n; dim')
for n in range(2, 51):
    if n % 3 == 0: continue
    r = res[n]
    P('%-3d %s   %s  %.4f %.3f' % (n, ' '.join('%3d' % r['Ns'][k-1] for k in range(4, 13)),
      'inf' if r['d'] is None else '%3d' % r['d'], r['rho'], math.log(r['rho'])/math.log(3)))

# ---------- n-SOCKET ----------
def min_int_witness(n):
    for x in Elist[12]:
        if x == 0: continue
        t = n*x; ok = True
        while t:
            if t % 3 == 2: ok = False; break
            t //= 3
        if ok: return x
    return None
P()
P('## THE n-SOCKET S ∩ [1,100] (3-free), rho, thin, witness')
Sint = []; Spad = []
for n in range(2, 101):
    if n % 3 == 0: continue
    r = res[n]
    if r['Sn']:
        w = min_int_witness(n)
        (Sint if w else Spad).append((n, r['rho'], 'THIN' if r['thin'] else '', w, r['nstates']))
for n, rho, th, w, ns in Sint: P('n=%-3d rho=%.4f %s int-witness x=%d states=%d' % (n, rho, th, w, ns))
for n, rho, th, w, ns in Spad: P('n=%-3d rho=%.4f %s PADIC-ONLY-HERE states=%d' % (n, rho, th, ns))
P('S(3-free)∩(1,100]:', sorted([t[0] for t in Sint+Spad]))
P('Cantor ints ⊂ S:', Eint)
P('padic-only members (no Cantor-integer pair ≤3^12 witness):', sorted(t[0] for t in Spad))

# ---------- u* pairtrees ----------
def pairtree(alpha, W):
    MOD = 3**(W+2); A = alpha % MOD
    pw = [3**w for w in range(W+2)]
    inc = [(A*pw[w]) % MOD for w in range(W)]
    cur = [(0, False)]; Nw = []; Uw = []
    for w in range(W):
        nxt = []; c3 = pw[w]
        for t, uf in cur:
            for aa in (0, 1):
                v = (t + (inc[w] if aa else 0)) % MOD
                if (v // c3) % 3 <= 1: nxt.append((v, uf or (aa == 1 and w == 0)))
        cur = nxt; Nw.append(len(cur)); Uw.append(sum(uf for t, uf in cur))
    return Nw, Uw
WT = 42
Nw, Uw = pairtree(US, WT); Nwi, Uwi = pairtree(USi, WT)
P()
P('u*-tree units k=6..16:', Uw[5:16], 'M09 banked: [2, 3, 4, 6, 8, 11, 16, 21, 29, 38, 51]')
P('u*-tree N_k k=16,20,24,32,40,42:', [Nw[k-1] for k in (16,20,24,32,40,42)])
P('u*-tree U_k k=16,20,24,32,40,42:', [Uw[k-1] for k in (16,20,24,32,40,42)])
P('u*^-1 N_k k=16,20,24,32,42:', [Nwi[k-1] for k in (16,20,24,32,42)])
def fb(N, k1, k2): return (math.log(N[k2-1]) - math.log(N[k1-1])) / (k2-k1)
P('beta(u*)=%.4f beta(u*^-1)=%.4f  ln(4/3)=%.4f' % (fb(Nw,30,42), fb(Nwi,30,42), math.log(4/3)))
random.seed(17)
for j in range(3):
    dig = [1] + [random.randrange(3) for _ in range(50)]
    al = sum(d*3**i for i, d in enumerate(dig))
    Nr, Ur = pairtree(al, 30)
    P('random unit %d: N_30=%d beta=%.4f' % (j, Nr[29], fb(Nr,20,30)))

# ---------- d_u* correlation ----------
def dustar_depth(n):
    t = n*US % 3**PREC; w = 0
    for i in range(PREC):
        if (t // 3**i) % 3 == 2: break
        w += 1
    return w
du = {n: dustar_depth(n) for n in range(2, 101) if n % 3}
P()
P('d_u*(n) top-8 (n<=100):', sorted(du.items(), key=lambda z: -z[1])[:8])
c1 = [du[n] for n in du if n % 3 == 1]; c2 = [du[n] for n in du if n % 3 == 2]
P('mean d_u*: n≡1 mod 3: %.2f (n=%d, max %d)  vs n≡2 mod 3: %.2f (max %d)' %
  (sum(c1)/len(c1), len(c1), max(c1), sum(c2)/len(c2), max(c2)))
fat = sorted(set(round(t[1], 4) for t in Sint+Spad))
P('rho spectrum S∩(1,100]:', fat)
P('dims log_3(rho):', [round(math.log(r)/math.log(3), 3) for r in fat])
P('total time', round(time.time()-t0, 1))

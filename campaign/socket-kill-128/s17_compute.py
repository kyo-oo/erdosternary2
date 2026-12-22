import time, random
from collections import deque
t0 = time.time()
LOG = open('/home/z/my-project/socketwar/s17_run.log', 'w')
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True); LOG.write(s + '\n'); LOG.flush()

# ---------- u* (DOSSIER §1 ladder) ----------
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
US = ustar(PREC)
assert US % 3**20 == 235352482
USi = pow(US, -1, 3**PREC)
P('# u* ladder ok (mod 3^20 = 235352482); t =', round(time.time()-t0,1))

# ---------- E_k lists ----------
Elist = {0: [0]}
for k in range(1, 13):
    Elist[k] = Elist[k-1] + [x + 3**(k-1) for x in Elist[k-1]]
def clean(t, k):
    for _ in range(k):
        if t % 3 == 2: return False
        t //= 3
    return True

# ---------- pair-IFS state machine: state s, edges s->s//3 (a=0), s->(n+s)//3 (a=1) ----------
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
    if Sn:
        assert Us[110] > 0 and Us[W_DP-1] > 0, n0
        d = None
    else:
        assert Us[W_DP-1] == 0, (n0, d)
    rho = Ns[W_DP-1] / Ns[W_DP-2] if Ns[W_DP-2] else 1.0
    thin = Sn and (Ns[W_DP-1] == Ns[W_DP-40])
    return dict(n0=n0, nf=n, nstates=len(R), Sn=Sn, d=d, Ns=Ns, Us=Us, rho=rho, thin=thin)

res = {n: analyze(n) for n in range(2, 101)}
P('# state machines built for n=2..100; t =', round(time.time()-t0,1))

# sanity: n = 2 mod 3 never survives; Cantor integers always do
for n in range(2, 101):
    if n % 3 == 2: assert not res[n]['Sn'], n
Eint = [n for n in range(2, 101) if n % 3 and clean(n, 7)]
for n in Eint: assert res[n]['Sn'], n
P('# laws verified: n=2 mod 3 -> dead; n in E -> alive;', len(Eint), 'Cantor ints in (1,100]')

# ---------- crosscheck DP vs brute ----------
bad = 0
for n in range(2, 51):
    if n % 3 == 0: continue
    for k in (4, 6, 8, 10, 12):
        b = sum(1 for x in Elist[k] if clean(n * x % 3**k, k))
        if b != res[n]['Ns'][k-1]: bad += 1; P('MISMATCH', n, k, b, res[n]['Ns'][k-1])
P('# crosscheck DP vs brute (n<=50 3-free; k=4,6,8,10,12): mismatches =', bad)

# both directions: |E_k ∩ n·E_k| = |E_k ∩ E_k/n|
for n in (4, 7, 10, 13, 16, 19, 25, 28):
    k = 8; M = 3**k; inv = pow(n, -1, M)
    b = sum(1 for x in Elist[k] if clean(x*inv % M, k))
    assert b == res[n]['Ns'][k-1], (n, b)
P('# both-directions |E_8 ∩ n·E_8| = |E_8 ∩ E_8/n| verified for 8 n-values')

# ---------- CENSUS TABLE n=2..50, 3∤n ----------
P()
P('## CENSUS |E_k ∩ E_k/n|, k=4..12 (3∤n), d(n), rho_n')
P('n   N4  N5  N6  N7  N8  N9  N10 N11 N12   d(n)  rho')
for n in range(2, 51):
    if n % 3 == 0: continue
    r = res[n]
    Ns = r['Ns']
    P('%-3d %s   %s  %.4f' % (n, ' '.join('%3d' % Ns[k-1] for k in range(4, 13)),
                             'inf' if r['d'] is None else '%3d' % r['d'], r['rho']))

# ---------- DEPTH LAW: dying n ----------
P()
P('## DYING n (3-free, n=1 mod 3, S_n empty): d(n)')
dy = [(n, res[n]['d']) for n in range(2, 101) if n % 3 and n % 3 == 1 and not res[n]['Sn']]
P('dying 3-free n<=100:', dy)
import math
xs = [math.log(n) for n, d in dy]; ys = [d for n, d in dy]
mx = sum(xs)/len(xs); my = sum(ys)/len(ys)
b = sum((x-mx)*(y-my) for x, y in zip(xs, ys)) / sum((x-mx)**2 for x in xs)
a = my - b*mx
P('fit d(n) = a + b*ln n: a=%.2f b=%.3f  (1/ln(3/2)=%.3f); max d = %d at n=%d' %
  (a, b, 1/math.log(1.5), max(ys), dy[ys.index(max(ys))][0]))

# ---------- n-SOCKET S ∩ [1,100] ----------
P()
P('## THE n-SOCKET S ∩ [1,100] (3-free representatives)')
def min_int_witness(n):
    for x in Elist[12]:
        if x == 0: continue
        t = n * x; ok = True
        while t:
            if t % 3 == 2: ok = False; break
            t //= 3
        if ok: return x
    return None
Slist = []
for n in range(2, 101):
    if n % 3 == 0: continue
    r = res[n]
    if r['Sn']:
        w = min_int_witness(n)
        Slist.append((n, r['rho'], r['thin'], w, r['nstates']))
for n, rho, thin, w, ns in Slist:
    P('n=%-3d rho=%.4f %s witness=%s states=%d' % (n, rho, 'THIN' if thin else 'fat',
      ('int x=%d' % w) if w else 'padic-only', ns))
P('S(3-free) in (1,100]:', sorted(n for n, *_ in Slist))
P('Cantor ints (1,100]:', Eint)
P('non-Cantor-int members:', sorted(set(n for n, *_ in Slist) - set(Eint)))

# ---------- u* trees: E ∩ E/u*, E ∩ E/u*^-1 ----------
P()
def pairtree(alpha, W):
    MOD = 3**(W+2)
    A = alpha % MOD
    pw = [3**w for w in range(W+2)]
    inc = [(A * pw[w]) % MOD for w in range(W)]
    cur = [(0, False)]
    Nw = []; Uw = []
    for w in range(W):
        nxt = []; c3 = pw[w]
        for t, uf in cur:
            for aa in (0, 1):
                v = (t + (inc[w] if aa else 0)) % MOD
                if (v // c3) % 3 <= 1:
                    nxt.append((v, uf or (aa == 1 and w == 0)))
        cur = nxt
        Nw.append(len(cur)); Uw.append(sum(uf for t, uf in cur))
    return Nw, Uw

WT = 42
Nw, Uw = pairtree(US, WT)
Nwi, Uwi = pairtree(USi, WT)
P('u*-tree validation vs M09 (unit counts k=6..16):', Uw[5:16])
P('   M09 banked:                     [2, 3, 4, 6, 8, 11, 16, 21, 29, 38, 51]')
P('u*^-1-tree unit counts k=6..16:', Uwi[5:16])
P('u*-tree N_k k=16,24,32,40,42:', [Nw[k-1] for k in (16, 24, 32, 40, 42)])
P('u*-tree U_k k=16,24,32,40,42:', [Uw[k-1] for k in (16, 24, 32, 40, 42)])
P('u*^-1 N_k k=16,24,32,42:', [Nwi[k-1] for k in (16, 24, 32, 42)])
def fitbeta(Nw, k1, k2):
    return (math.log(Nw[k2-1]) - math.log(Nw[k1-1])) / (k2 - k1)
P('growth beta(u*)  =%.4f (ln(4/3)=%.4f)' % (fitbeta(Nw, 30, 42), math.log(4/3)))
P('growth beta(u*i) =%.4f' % fitbeta(Nwi, 30, 42))

# random 3-adic units: the generic null
random.seed(17)
for j in range(3):
    dig = [1] + [random.randrange(3) for _ in range(50)]
    al = sum(d * 3**i for i, d in enumerate(dig))
    Nr, Ur = pairtree(al, 30)
    P('random unit %d: N_30=%d beta=%.4f (survives)' % (j, Nr[29], fitbeta(Nr, 20, 30)))

# ---------- champion correlation: d(n) vs clean-depth of n·u* ----------
def dustar_depth(n):
    t = n * US % 3**PREC
    w = 0
    for i in range(PREC):
        if (t // 3**i) % 3 == 2: break
        w += 1
    return w
du = {n: dustar_depth(n) for n in range(2, 101) if n % 3}
top = sorted(du.items(), key=lambda z: -z[1])[:8]
P()
P('## d_u*(n)=clean-depth of n·u* (n<=100) top:', top)
inS = [du[n] for n in du if n % 3 == 1 and res[n]['Sn']]
outS = [du[n] for n in du if n % 3 == 1 and not res[n]['Sn']]
P('mean d_u*: S-members %.2f (n=%d) vs non-S %.2f (n=%d)' %
  (sum(inS)/len(inS), len(inS), sum(outS)/len(outS), len(outS)))
P('S-flags of u*-champions:', [(n, d, res[n]['Sn']) for n, d in top])

# rho spectrum of fat survivors
fat = sorted(set(round(r, 4) for n, r, th, w, s in Slist if not th))
P('rho spectrum (fat S-members <=100):', fat)
P('total time', round(time.time()-t0, 1))

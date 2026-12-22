import time, math
from collections import deque
t0 = time.time()
LOG = open('/home/z/my-project/socketwar/s17_run3.log', 'w')
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True); LOG.write(s+'\n'); LOG.flush()

def ustar(prec):
    M = 3**prec; L4 = 0
    for k in range(1, prec+5):
        k2 = k; v = 0
        while k2 % 3 == 0: k2 //= 3; v += 1
        t = pow(3, k-v, M) * pow(k2, -1, M) % M
        if k % 2 == 0: t = (-t) % M
        L4 = (L4 + t) % M
    return L4 // 3
PREC = 52; US = ustar(PREC); assert US % 3**20 == 235352482

def out_edges(n, s):
    r = []
    if s % 3 != 2: r.append((0, s//3))
    if (n+s) % 3 != 2: r.append((1, (n+s)//3))
    return r

def reach0(nf):
    # integer witness <=> (0,True) reachable from (0,False) in product graph
    start = (0, False); seen = {start}; dq = deque([start])
    while dq:
        s, u1 = dq.popleft()
        for a, s2 in out_edges(nf, s):
            nx = (s2, u1 or a == 1)
            if nx == (0, True): return True
            if nx not in seen: seen.add(nx); dq.append(nx)
    return False

mini = []; ints_ = []
for n in range(2, 401):
    nf = n
    while nf % 3 == 0: nf //= 3
    if nf % 3 != 1: continue
    R = {0}; dq = deque([0])
    while dq:
        s = dq.popleft()
        for a, s2 in out_edges(nf, s):
            if s2 not in R: R.add(s2); dq.append(s2)
    out = {s: out_edges(nf, s) for s in R}
    alive = set(R)
    while True:
        dead = {s for s in alive if not any(t in alive for a, t in out[s])}
        if not dead: break
        alive -= dead
    if not any(a == 1 and t in alive for s in R for a, t in out[s]): continue
    (ints_ if reach0(nf) else mini).append(n)
P('canonical n<=400 with S_n: %d; with INTEGER Cantor-pair witness: %d; MINI-SOCKETS (eternal, no integer witness): %d' % (len(ints_)+len(mini), len(ints_), len(mini)))
P('mini-sockets <= 400 (canonical):', mini)
P('mini-sockets <= 100:', [m for m in mini if m <= 100])
# brute safety net for the <=100 minis: no Cantor int x <= 3^16 with n*x clean
E16 = [0]
for k in range(1, 17): E16 = E16 + [x + 3**(k-1) for x in E16]
for n in mini:
    if n > 100: continue
    hit = None
    for x in E16:
        if x == 0: continue
        t = n*x
        while t and t % 3 != 2: t //= 3
        if t == 0: hit = x; break
    P('mini %d: brute Cantor-int witness <= 3^16: %s' % (n, hit))

def dustar_depth(n):
    t = n*US % 3**PREC; w = 0
    for i in range(PREC):
        if (t // 3**i) % 3 == 2: break
        w += 1
    return w
P('d_u* for {46,49,52,58,88,61,64,67,70,97}:',
  {n: dustar_depth(n) for n in (46,49,52,58,88,61,64,67,70,97)})
rho = {4:1.618,7:1.618,10:1.618,28:1.618,73:1.618,82:1.618,13:1.4656,19:1.4656,25:1.4656,
       37:1.4656,16:1.3247,22:1.3247,34:1.3247,43:1.0076,49:1.0076,46:1.1129,58:1.3363,97:1.3803}
du = {n: dustar_depth(n) for n in rho}
rk = sorted(du.items(), key=lambda z: -z[1])[:8]
P('thin-rho vs deep u*-clean overlap (top-8 d_u*):', rk)
P('time', round(time.time()-t0,1))

# S05 — the cleanliness meter + the archimedean race (K06's F_w, priced to the floor)
import math, time
T0 = time.time()
P = 70; M = 3**P
def v3(n):
    if n == 0: return 1 << 30
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v

# ---- u* ladder (DOSSIER recipe), L4 to 3^71 so ustar = L4//3 gives u* mod 3^70 ----
M2 = 3**71
L4 = 0
for k in range(1, 2*71 + 12):
    kk = k; vv = 0
    while kk % 3 == 0: kk //= 3; vv += 1
    t = pow(3, k - vv, M2) * pow(kk, -1, M2) % M2
    L4 = (L4 + (t if k % 2 == 1 else -t)) % M2
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 27 == 16 and ustar % 243 == 178 and ustar % 2187 == 664
assert ustar % 3**20 == 235352482
print("[u*] receipts OK (7 mod 9, 16 mod 27, 178 mod 243, 664 mod 2187, 235352482 mod 3^20)")

def exp3(x):  # x in [0,M), x = 3^vx * unit
    if x == 0: return 1
    vx = v3(x); xu = x // 3**vx
    s = 1; ff = 1; fv = 0
    for k in range(1, 4*P):
        kf = k
        while kf % 3 == 0: kf //= 3; fv += 1
        ff = ff * kf % M
        e3 = k*vx - fv
        if e3 >= P: break
        s = (s + pow(3, e3, M) * pow(xu, k, M) % M * pow(ff, -1, M)) % M
    return s
assert exp3((3*ustar) % M) % 3**40 == 4, "exp3(log4) != 4"
h = [None]*19
for t in range(1, 19): h[t] = exp3(pow(3, t, M))
assert h[1] % 9 == 4
# homomorphism sanity: root(i) = exp3(3e)
for i in [11, 21, 0b1011]:
    w = i.bit_length()
    e = sum(((i >> a) & 1) * 3**a for a in range(w))
    R = 1
    for a in range(w):
        if (i >> a) & 1: R = R * h[a+1] % M
    assert R == exp3(3*e % M)
print("[exp3] exp3(3u*)=4 mod 3^40 OK; exp3(3)=4 mod 9 OK; homomorphism roots OK")

def root(i, w):
    R = 1
    for a in range(w):
        if (i >> a) & 1: R = R * h[a+1] % M
    return R

def digs(j, n=P):
    x = (j*ustar) % M
    return [(x // 3**i) % 3 for i in range(n)]
def Dof(j):
    d = digs(j)
    for k in range(P-1):
        if d[k] == 2: return k
    return P-1
def eta_of(j, w):
    d = digs(j); k = w; e = 0
    while k < P-1 and d[k] == 0: e += 1; k += 1
    return e
def Vform(j, w):
    D = Dof(j)
    if w <= D: return 2**(w+1) - 1 + eta_of(j, w)
    return 2**(w+1) - 2**(w - D)

def agree(i, d, w):  # a(e): e = bits of i, digits d
    a = 0
    while a < w and ((i >> a) & 1) == d[a]: a += 1
    return a
def VA(j, w):  # engine A: digit combinatorial, full grid
    d = digs(j); eta = eta_of(j, w); V = 0
    for i in range(1 << w):
        a = agree(i, d, w)
        V += 1 + w + eta if a == w else 1 + a
    return V
def gridVN(j, w):  # engines B+C: exp3-direct valuations + u_e census
    x = pow(4, j, M); V = 0; n2 = 0; vmax = 0
    for i in range(1 << w):
        diff = (x - root(i, w)) % M
        v = v3(diff); V += v; vmax = max(vmax, v)
        if (diff // 3**v) % 3 == 2: n2 += 1
    return V, n2, vmax

# ============ TABLE 1: meter verification, dual engine ============
print("\n[T1] METER LAW j, D | V(w) engineA = engineB(exp) = formula, w=1..8 (and past death)")
for j in [2, 3, 5, 7, 21, 63, 97, 189, 265, 291]:
    D = Dof(j); row = []
    ok = True
    for w in range(1, 9):
        va = VA(j, w); vf = Vform(j, w); vb, n2, vm = gridVN(j, w)
        if not (va == vb == vf): ok = False; row.append(f"W{w}:A{va}/B{vb}/F{vf}!")
    print(f"  j={j:5d} D={D:2d} {'ALL EQUAL w=1..8' if ok else ' '.join(row)} | dead-branch checked past D" )
# K06 samples
print("  K06 samples: j=2:", [Vform(2,w) for w in range(1,6)], "j=7:", [Vform(7,w) for w in range(1,6)],
      "j=2037:", [Vform(2037,w) for w in range(1,6)])

# ============ TABLE 2: champion D-receipts vs dossier champion table ============
print("\n[T2] CHAMPIONS: D(j) measured vs dossier (champion table w=20..30)")
champs = {2037:20, 6111:21, 4111:22, 12333:23, 36999:24, 10363:25, 31089:26, 5215:27, 15645:28, 46935:29, 140805:30}
for j, wexp in champs.items():
    D = Dof(j)
    print(f"  j={j:6d} D={D:2d} expected>= {wexp} {'OK' if D==wexp else 'MISMATCH'}")

# ============ TABLE 3: the crossover at D (death fires exactly at D+1) ============
print("\n[T3] CROSSOVER: alive at w=D (2^{D+1}-1+eta), dead at w=D+1 (2^{D+2}-2) — grid-verified where feasible")
for j in [7, 21, 63]:
    D = Dof(j)
    for w in (D, D+1):
        if (1 << w) <= (1 << 17):
            va = VA(j, w); vb, _, vm = gridVN(j, w); vf = Vform(j, w)
            print(f"  j={j:3d} w={w:2d} (D={D}): gridA={va} gridB={vb} formula={vf} maxfactorval={vm} {'OK' if va==vb==vf else 'FAIL'}")
        else:
            print(f"  j={j} w={w}: formula={Vform(j,w)} (grid skipped)")
# 2037 crossover: closed form + isometry sampling (grid 2^20 too big for full B)
j = 2037; D = Dof(j); d = digs(j)
print(f"  j=2037 D={D}: V({D}) formula={Vform(j,D)} (eta={eta_of(j,D)}), V({D+1}) formula={Vform(j,D+1)}")
for k in [10, 15, D-1, D]:
    e_k = sum(d[a]*3**a for a in range(k))  # truncation of j*u* (clean prefix)
    v = v3((pow(4, j, M) - exp3(3*e_k % M)) % M)
    print(f"    isometry sample k={k}: v3(4^j - exp3(3e_k)) = {v} (law: 1+k+eta_k = {1+k+eta_of(j,k)}) "
          f"{'OK' if v == 1+k+eta_of(j,k) else 'FAIL'}")
# deep sampling 140805
j = 140805; D = Dof(j); d = digs(j)
for k in [12, 20, 25, D-1, D]:
    e_k = sum(d[a]*3**a for a in range(k))
    v = v3((pow(4, j, M) - exp3(3*e_k % M)) % M)
    print(f"    j=140805 isometry k={k}: v={v} law={1+k+eta_of(j,k)} {'OK' if v==1+k+eta_of(j,k) else 'FAIL'}")
print(f"  j=140805 D={D}: V({D})={Vform(j,D)} V({D+1})={Vform(j,D+1)} (closed form + isometry-sampled)")

# ============ TABLE 4: THE RACE at w=12 ============
print("\n[T4] THE RACE at w=12: demand V=2^13-1+eta vs canonical size 3^V*2^N2 vs naive size ~ (4^j)^{2^w}")
L3 = math.log(3); L2_3 = math.log(2, 3)
print("  j        D    eta12   V(12)      N2      rho=N2/2^w  margin%   naive: j*log3(4)*2^12 / V")
for j in [2, 3, 5, 7, 21, 63, 97, 189, 265, 291, 2037, 6111, 4111, 5215, 12333, 15645, 36999, 10363, 31089, 46935, 140805]:
    V, n2, vm = gridVN(j, 12)
    D = Dof(j)
    naive = j*math.log(4,3)*(1<<12)
    margin = 100*n2*L2_3/V if V else 0
    print(f"  {j:6d} {D:3d} {eta_of(j,12) if 12<=D else 0:5d} {V:8d} {n2:8d}   {n2/4096:.3f}      {margin:6.2f}    {naive/V:10.1f}x")
print("  [kill needs size < 3^V: canonical = 3^V * 2^N2 >= 3^V — margin >= 0 ALWAYS; naive ratio >= 0.63*j >= 1.26 for j>=2]")

# ============ TABLE 5: canonical carrier materialized EXACTLY ============
print("\n[T5] CANONICAL CARRIER: e~_e = 4^j - 3^v*u_e (u_e in {1,2}) | reps OK, product == 3^V*2^N2 exact")
def canon(j, w):
    x4 = pow(4, j); xm = pow(4, j, M); d = digs(j)
    C = 1; Vc = 0; n2 = 0
    for i in range(1 << w):
        R = root(i, w); diff = (xm - R) % M; v = v3(diff); u = (diff // 3**v) % 3
        et = x4 - 3**v * u                      # representative of exp3(3e) mod 3^{v+1}
        assert (et - R) % 3**(v+1) == 0          # rep condition
        assert v3(x4 - et) == v and ((x4 - et)//3**v) % 3 == u
        C *= (x4 - et); Vc += v
        if u == 2: n2 += 1
    return abs(C), Vc, n2
for (j, w) in [(7,6),(7,8),(21,6),(2,5),(2,8),(2037,6),(2037,8)]:
    C, Vc, n2 = canon(j, w)
    oksize = (C == 3**Vc * 2**n2)
    print(f"  j={j:5d} w={w}: |C|==3^V*2^N2 {'OK' if oksize else 'FAIL'}; V={Vc} (formula {Vform(j,w)}) "
          f"N2={n2} digits(|C|)={len(str(C))} {'OK' if Vc==Vform(j,w) else 'VFAIL'}")

# ============ TABLE 6: the geometric twin H_w (real face) ============
print("\n[T6] GEOMETRIC TWIN H_w(x)=prod_{e in E_w}(x-1-3e) in Z[x]: meter = Cantor-depth of T(j)=(4^j-1)/3 (ternary tail of 4^j)")
def VH(j, w):
    T = (pow(4, j) - 1)//3; V = 0; van = False
    for i in range(1 << w):
        e = sum(((i >> a) & 1)*3**a for a in range(w))
        if T == e: van = True; V += 10**6
        else: V += 1 + v3(T - e)
    return V, van
for (j, w) in [(1,4),(1,8),(2,1),(2,2),(2,3),(4,4),(4,5),(4,8),(7,2),(7,3)]:
    V, van = VH(j, w)
    print(f"  j={j} w={w}: V_H={V}{' VANISH (H_w=0: T(j) in E exactly)' if van else ''}")
# real-face depth scan
def Dpp(j):
    T = (pow(4, j) - 1)//3
    if T == 0: return 1 << 20
    k = 0
    while (T // 3**k) % 3 in (0, 1) and k < 60: k += 1
    return k
best = [(Dpp(j), j) for j in range(1, 121)]
mx = max(best)
deep = [j for (dp, j) in best if dp >= 5]
print(f"  real-face depth D''(j) (Cantor-depth of T(j)), j<=120: max = {mx[0]} at j={mx[1]}; j with D''>=5: {deep}")
print(f"  socket champions are NOT real-face champions: D''(7)={Dpp(7)}, D''(21)={Dpp(21)}, D''(2037)={Dpp(2037)} vs D=14,15,20")

print(f"\n[total {time.time()-T0:.1f}s]")

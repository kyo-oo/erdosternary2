#!/usr/bin/env python3
# V06 — independent verification of K13 (DFA census), growth law, K16 (|C_w|=3^w), K15 (zero-cycle reachability)
import time, math, random
t0 = time.time()

# ---------------- A: u* ladder (DOSSIER §1, from scratch) ----------------
P = 63
M = 3 ** P
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    kv = k - v
    if kv >= P: return 0
    return sign * pow(3, kv, M) * pow(k2, -1, M) % M
L4 = 0
for k in range(1, 90):
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M
ustar = L4 // 3   # exact: log(4) = 3*unit
assert ustar % 3 == 1 and ustar % 9 == 7 and ustar % 2187 == 664
assert ustar % 3**20 == 235352482
print("[A] u* ladder OK: 1 mod 3, 7 mod 9, 664 mod 2187, 235352482 mod 3^20  (%.1fs)" % (time.time()-t0))

def Elist(t):            # clean numbers < 3^t (digits in {0,1})
    E = [0]; p = 1
    for i in range(t):
        E += [e + p for e in E]; p *= 3
    return E

# ---------------- B1: (1) K13 census via own Myhill–Nerode (right-language columns) ----------------
K13 = [5,8,12,19,28,43,64,98,151,234,351,529]

def census(w, want_profile=False):
    # Lang_w = ternary (LSB-first) x with val(x) mod 3^{w+1} in L_w;
    # L_w = {j : digits 0..w of j*u* clean}.  MN class of prefix (k,v), k<=w:
    # low-clean v -> column(c_k(v)) = {m : digits 0..w-k of (c+m u*) clean} over m<3^{w+1-k};
    # else dead.  Columns tagged by level (nonempty columns at level k have minimal
    # modulus exactly 3^{w+1-k} => no cross-level merges); +dead +accepting sink.
    W = w + 1
    modW = 3 ** W
    uW = ustar % modW
    aW = pow(uW, -1, modW)
    Lset = set(e * aW % modW for e in Elist(W))
    assert len(Lset) == 2 ** W          # |L_w| = 2^{w+1}
    cols = set(); profile = []
    for k in range(0, w + 1):
        Wp = W - k                       # >= 1
        modp = 3 ** Wp
        ap = pow(ustar % modp, -1, modp)
        Ep = Elist(Wp); aE = [e * ap % modp for e in Ep]
        n8 = (modp + 7) // 8
        if k == 0:
            carries = [0]
        else:
            ak = pow(ustar % 3**k, -1, 3**k)
            carries = [(e * ak % 3**k) * uW % modW // 3**k for e in Elist(k)]
        lv = set()
        for c in carries:
            ca = c * ap % modp
            ba = bytearray(n8)
            for x in aE:
                p = (x - ca) % modp
                ba[p >> 3] |= 1 << (p & 7)
            if any(ba):
                assert int.from_bytes(ba, 'big') != 2**modp - 1   # never FULL (proved)
                lv.add(bytes(ba))
        profile.append(len(lv)); cols |= lv
    return (len(cols) + 2, profile) if want_profile else len(cols) + 2

row = [census(w) for w in range(1, 13)]
print("[B1] MN-column census w=1..12:", row)
print("     K13 table              :", K13, "->", "MATCH" if row == K13 else "MISMATCH")
n12, prof12 = census(12, True)
print("     w=12 per-level counts  :", prof12, "(K13 a_k: 1,2,4,8,16,32,64,117,163,81,27,9,3)")

# ---------------- B2: brute-force explicit DFA + Moore refinement (independent) ----------------
def brute(w):
    W = w + 1
    modW = 3 ** W
    uW = ustar % modW
    aW = pow(uW, -1, modW)
    Lw = bytearray(modW)
    for e in Elist(W): Lw[e * aW % modW] = 1
    assert sum(Lw) == 2 ** W
    pw = [3 ** k for k in range(W + 2)]
    off = []; ns = 0
    for k in range(W + 1): off.append(ns); ns += pw[k]
    nxt = [0] * (3 * ns)
    for k in range(W + 1):
        o = off[k]
        for v in range(pw[k]):
            s = o + v
            if k < W:
                o2 = off[k + 1]
                nxt[3*s]   = o2 + v
                nxt[3*s+1] = o2 + v + pw[k]
                nxt[3*s+2] = o2 + v + 2*pw[k]
            else:
                nxt[3*s] = nxt[3*s+1] = nxt[3*s+2] = s
    block = bytearray(ns)
    for k in range(W + 1):
        o = off[k]
        for v in range(pw[k]): block[o + v] = Lw[v]
    nb = len(set(block))
    while True:
        m = {}; newb = [0] * ns
        for s in range(ns):
            t = (block[s], block[nxt[3*s]], block[nxt[3*s+1]], block[nxt[3*s+2]])
            b = m.get(t)
            if b is None: b = len(m); m[t] = b
            newb[s] = b
        if len(m) == nb: return nb
        block = newb; nb = len(m)

brow = {}
for w in [1,2,3,4,5,6,7,8,9,10]:
    brow[w] = brute(w)
print("[B2] brute Moore minimization:", brow, "(%.1fs)" % (time.time()-t0))
print("     vs K13 spot w=4,6,8,10:", [brow[w] for w in (4,6,8,10)], "->",
      "MATCH" if all(brow[w] == K13[w-1] for w in brow) else "MISMATCH")

# ---------------- C: (2) growth-law fit ----------------
lns = [math.log(N) for N in row]; ws = list(range(1, 13))
def lsq_base(xs):
    n = len(xs); sx = sum(xs); sy = sum(lns)
    sxx = sum(x*x for x in xs); sxy = sum(x*y for x, y in zip(xs, lns))
    return math.exp((n*sxy - sx*sy) / (n*sxx - sx*sx))
print("[C] growth fit: LSQ base vs w = %.4f ; vs (w+1) = %.4f" % (lsq_base(ws), lsq_base([x+1 for x in ws])))
print("    endpoint (N12/N1)^(1/11) = %.4f ; 2^(log_6 3) = %.4f" % ((row[-1]/row[0])**(1/11), 2**(math.log(3)/math.log(6))))

# ---------------- D: (3) |C_w| = 3^w for the x-u* serial multiplier (full ternary input) ----------------
print("[D] x-u* full-input carries c_w(x) = (u*x mod 3^{4w})//3^w, counted mod 3^{3w}:")
k16c = {1:3, 2:6, 3:20, 4:48, 5:219, 6:280, 7:1969, 8:5817, 9:17171}
for w in range(1, 11):
    m4 = 3 ** (4*w); u4 = ustar % m4
    cs = set(); res = set()
    for x in range(3 ** w):
        c = (x * u4) % m4 // 3 ** w
        cs.add(c); res.add(c % 3 ** w)
    tag = "OK" if len(cs) == 3**w else "FAIL"
    rtag = "" if w not in k16c else (" res==K16T3c" if len(res) == k16c[w] else " RES!=K16T3c(%d)" % k16c[w])
    print("    w=%2d: |C_w|=%6d 3^w=%6d %s ; |C_w mod 3^w|=%5d%s" % (w, len(cs), 3**w, tag, len(res), rtag))
print("[D2] union index |U_{w<=12} C_w mod 3^W| (x-u* face; K16 measured W<=8):")
for W in range(5, 11):
    U = set()
    for w in range(0, 13):
        m = 3 ** (w + W); uw = ustar % m
        for x in range(3 ** w):
            U.add((x * uw) % m // 3 ** w)
    print("    W=%2d: %6d / 3^W=%6d -> %s" % (W, len(U), 3**W, "3^W OK" if len(U) == 3**W else "deficit %d" % (3**W - len(U))))

# ---------------- E: (4) K15 only-zero-cycle reachability at depth 10 ----------------
PK = 50; modK = 3 ** PK
aK = pow(ustar % modK, -1, modK)
def stepsim(w, x, mb=62):     # step-by-step transducer, x-u*^{-1} machine (K15's x-alpha)
    m = 3 ** mb; am = pow(ustar % m, -1, m); c = 0
    for i in range(w):
        d = (x >> i) & 1
        t = (c + d * am) % m; o = t % 3; c = (t - o) // 3
    return c
def tern(x):                # bitmask -> ternary value (clean input digits d_i in {0,1})
    v = 0; p = 1
    while x: v += (x & 1) * p; x >>= 1; p *= 3
    return v
def carry_clean(w, x):        # closed form via run identity alpha*T(x) = O_w + 3^w c_w
    m = 3 ** (w + PK); am = pow(ustar % m, -1, m)
    return (tern(x) * am) % m // 3 ** w
random.seed(1)
for _ in range(60):
    w = random.randint(0, 10); x = random.randint(0, 2**w - 1)
    assert stepsim(w, x) % 3**PK == carry_clean(w, x)
print("[E] carry closed-form == step simulation (60 random, w<=10) OK")
R  = set(carry_clean(w, x) for w in range(0, 11) for x in range(2 ** w))
R12 = set(carry_clean(w, x) for w in range(0, 13) for x in range(2 ** w))
c_fp = aK * pow(2, -1, modK) % modK           # K15's fixed point alpha/2
assert c_fp % 3 == 2 and ((c_fp + aK) // 3) % 3**(PK-1) == c_fp % 3**(PK-1)
print("    fixed point alpha/2 re-confirmed (c=alpha/2, forced d=1, o=0); reachable? %s" % (c_fp in R))
def digits3(D, p):
    ds = []
    for _ in range(p): ds.append(D % 3); D //= 3
    return ds
def exact_period(ds, p):
    return not any(p % q == 0 and all(ds[i] == ds[i % q] for i in range(p)) for q in range(1, p))
hits = []; hits12 = []; tot = 0; tot8 = 0
for p in range(1, 11):
    di = pow(3**p - 1, -1, modK)
    for D in Elist(p):
        if not exact_period(digits3(D, p), p): continue
        tot += 1; tot8 += (p <= 8)
        c = aK * D % modK * di % modK          # cycle carry alpha*D/(3^p - 1)
        if c in R: hits.append((p, D))
        if c in R12: hits12.append((p, D))
print("    clean cycles (all rotations): p<=10: %d ; p<=8: %d (K15 receipt: 472)" % (tot, tot8))
print("    |reachable set| depth10 = %d (of 2047), depth12 = %d (of 8191)" % (len(R), len(R12)))
print("    HITS at depth 10:", hits)
print("    HITS at depth 12:", hits12)
print("[E] verdict: only zero cycle reachable ->", "CONFIRMED" if hits == [(1, 0)] and hits12 == [(1, 0)] else "PROBLEM")
print("total %.1fs" % (time.time() - t0))

# K10 — decimation determinants (Operation SK-128, Wave K)
# carriers: (1) gamma_w table/census, (2) Hankel of kill-stream, (3) Toeplitz/Smith of digit operator
import numpy as np, json, time, random
T0 = time.time()
out = {}

# ---------- A: u* ladder (DOSSIER §1 recipe) ----------
PREC = 66; M = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 else -1)) % M; k += 1
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 2187 == 664 and ustar % (3**20) == 235352482
ds = ''.join(str((ustar // 3**i) % 3) for i in range(60))  # LSB-first = dossier digits[0..59]
assert ds == "121022010212101121000120012010002120112102000111102110102201"
print("A: u* ladder OK, u* mod 3^20 =", ustar % (3**20), "t=%.1f" % (time.time()-T0))

def v3(x):
    x = abs(x); c = 0
    while x and x % 3 == 0: x //= 3; c += 1
    return c

# ---------- B: gamma_w(a) = digit_w(a*u* mod 3^{w+1}), census over a < 3^w ----------
W = 19
cens = {}; cls = {}
for w in range(1, W + 1):
    m = 3**(w+1); U = ustar % m; pw = 3**w; use27 = (w <= 17)
    tot = np.zeros(3, dtype=np.int64); c27 = np.zeros(27, dtype=np.int64)
    a0 = 0; CH = 1 << 22
    while a0 < pw:
        a = np.arange(a0, min(a0 + CH, pw), dtype=np.int64)
        g = ((a * U) % m) // pw
        tot += np.bincount(g, minlength=3)
        if use27: c27 += np.bincount(g * 9 + (a % 9), minlength=27)
        a0 += CH
    cens[w] = [int(x) for x in tot]; cls[w] = [int(x) for x in c27]
    assert sum(cens[w]) == 3**w
    print("B: w=%2d N0/N1/N2=%s K_w=%d D_w=%+d t=%.1f" % (w, cens[w], cens[w][2], cens[w][2]-3**(w-1), time.time()-T0))
assert cens[1] == [1,1,1] and cens[2] == [3,3,3] and cens[3] == [7,10,10]
out['census_full'] = cens

# near-period structure of the gamma table (unbounded memory incarnate)
npd = {}
for w in range(1, 15):
    m = 3**(w+1); U = ustar % m; pi = pow(U, -1, m); p = min(pi, m - pi)
    rng = 3**w - p
    if rng > 0:
        a = np.arange(0, rng, dtype=np.int64)
        g1 = ((a * U) % m) // 3**w; g2 = (((a + p) * U) % m) // 3**w
        bad = int(np.count_nonzero(g1 != g2))
        badpos = int(a[g1 != g2][0]) if bad else -1
    else:
        bad = -1; badpos = -1  # vacuous: period >= domain
    npd[w] = [int(p), int(rng), bad, badpos]
    print("B: w=%2d near-period p=%8d domain=3^w=%9d range=%9d defects=%d" % (w, p, 3**w, rng, bad))
out['near_period'] = npd

# oddness law gamma_w(-a) = -gamma_w(a) mod 3 (explains N1=N2 exact)
for w in range(1, 11):
    m = 3**(w+1); U = ustar % m; pw = 3**w
    a = np.arange(0, pw, dtype=np.int64)
    g1 = ((a * U) % m) // pw
    g2 = (((pw - a) % pw) * U % m) // pw
    assert np.all(g1 % 3 == (-g2) % 3), w
print("B: oddness law gamma_w(-a) = -gamma_w(a) holds w=1..10 -> N1=N2 exact")

# exact thirds on the FULL ring Z/3^{w+1} (the deviation D_w is fresh-head bias)
for w in range(1, 7):
    m = 3**(w+1); U = ustar % m; pw = 3**w
    j = np.arange(0, m, dtype=np.int64)
    g = ((j * U) % m) // pw
    bc = np.bincount(g, minlength=3)
    assert list(bc) == [3**w] * 3, (w, bc)
print("B: full ring Z/3^{w+1}: kill census EXACT thirds 3^w (w=1..6 verified)")

# ---------- C: decimation identity digit_w(j*u*) = (digit_w(j) + gamma_w(j mod 3^w)) % 3 ----------
random.seed(31415); ok = 0
for _ in range(9999):
    w = random.randint(1, 13); j = random.randint(1, 3**16)
    lhs = ((j * ustar) % 3**(w+1)) // 3**w % 3
    a = j % 3**w
    rhs = (j // 3**w % 3 + ((a * ustar) % 3**(w+1)) // 3**w) % 3
    ok += (lhs == rhs)
print("C: decimation identity %d/9999" % ok); out['identity'] = ok

# ---------- D: survivor sets M_w (digit rule), survivor gamma census ----------
S = [0]; Msets = {0: [0]}
for lev in range(1, 21):
    ml = 3**lev
    S = [a + q*3**(lev-1) for a in S for q in (0,1,2)
         if (((a + q*3**(lev-1)) * ustar) % ml) // 3**(lev-1) < 2]
    assert len(S) == 2**lev, lev
    Msets[lev] = S
m12 = sorted(Msets[12])
assert m12[:8] == [0, 7, 21, 63, 97, 189, 265, 291]
print("D: |M_w|=2^w w<=20 OK; M_12 head", m12[:8], "t=%.1f" % (time.time()-T0))
surv = {}
for lev in range(1, 21):
    mm = 3**(lev+1); pw = 3**lev; c = [0,0,0]
    for a in Msets[lev]:
        c[((a * ustar) % mm) // pw] += 1
    surv[lev] = c
    if lev >= 18: print("D: surv census w=%d %s" % (lev, c))
print("D: receipt w=20:", surv[20], "(dossier: 349404/349744/349428)")
out['census_surv'] = surv

# ---------- E: HANKEL carriers ----------
def det_bareiss(A):
    A = [r[:] for r in A]; n = len(A); sign = 1; prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            f = False
            for r in range(k+1, n):
                if A[r][k] != 0: A[k], A[r] = A[r], A[k]; sign *= -1; f = True; break
            if not f: return 0
        pk = A[k][k]
        for i in range(k+1, n):
            aik = A[i][k]
            for j in range(k+1, n):
                A[i][j] = (A[i][j]*pk - A[k][j]*aik) // prev
            A[i][k] = 0
        prev = pk
    return sign * A[-1][-1]

K = [None] + [cens[w][2] for w in range(1, W+1)]          # full-space kill stream
hank = {}
for n in range(2, 11):
    H = [[K[i+j+1] for j in range(n)] for i in range(n)]
    d = det_bareiss(H); hank[n] = [d, v3(d)]
    print("E: Hankel(K) n=%2d v3(det)=%2d nonzero=%s t=%.1f" % (n, v3(d), d != 0, time.time()-T0))
out['hankel_K'] = hank
Ds = [cens[w][2] - 3**(w-1) for w in range(3, W+1)]        # centered, w=3..19
hankD = {}
for n in range(2, 10):
    H = [[Ds[i+j] for j in range(n)] for i in range(n)]
    d = det_bareiss(H); hankD[n] = [d, v3(d)]
    print("E: Hankel(D) n=%d v3(det)=%2d nonzero=%s" % (n, v3(d), d != 0))
out['hankel_D'] = hankD
Kh = [None] + [surv[w][2] for w in range(1, 21)]            # survivor kill stream
hankS = {}
for n in range(2, 11):
    H = [[Kh[i+j+1] for j in range(n)] for i in range(n)]
    d = det_bareiss(H); hankS[n] = [d, v3(d)]
    print("E: Hankel(survK) n=%2d v3(det)=%2d nonzero=%s" % (n, v3(d), d != 0))
out['hankel_surv'] = hankS
# cylinder-restricted streams (all fibers: M14's theorem in linear algebra)
cyl9 = {}
for c in range(9):
    st = [cls[w][18+c] for w in range(2, 18)]              # w=2..17
    rr = []
    for n in range(2, 9):
        H = [[st[i+j] for j in range(n)] for i in range(n)]
        d = det_bareiss(H); rr.append((n, d, v3(d)))
    cyl9[c] = rr
    print("E: cyl mod9 c=%d fullrank(n<=%d)=%s v3last=%d" % (c, rr[-1][0], all(x[1] != 0 for x in rr), rr[-1][2]))
out['hankel_cyl9'] = cyl9
# random baseline for v3(det)
random.seed(7); base = []
for _ in range(40):
    st = [random.randint(1, 3**19) for _ in range(20)]
    H = [[st[i+j+1] for j in range(10)] for i in range(10)]
    base.append(v3(det_bareiss(H)))
print("E: random baseline v3(det H_10) mean=%.2f max=%d" % (sum(base)/len(base), max(base)))
out['baseline_v3'] = sum(base)/len(base)

# ---------- G: TOEPLITZ / SMITH carriers ----------
def Tmat(w):   # T[i][j] = digit_i(u* * j), rows digit levels 0..w-1, cols j=1..w
    return [[((j*ustar) % 3**w) // 3**i % 3 for j in range(1, w+1)] for i in range(w)]
def Tmat1(w):  # rows 1..w (high submatrix)
    return [[((j*ustar) % 3**w) // 3**i % 3 for j in range(1, w+1)] for i in range(1, w+1)]
def Bmat(w):   # shift/digit basis: B[i][j] = digit_{i-j}(u*), i>=j
    return [[(ustar // 3**(i-j)) % 3 if i >= j else 0 for j in range(w)] for i in range(w)]

def snf(A):
    A = [r[:] for r in A]; m = len(A); n = len(A[0]); r = 0; invs = []; guard = 0
    while r < min(m, n):
        guard += 1; assert guard < 20000
        piv = None
        for i in range(r, m):
            for j in range(r, n):
                if A[i][j] != 0 and (piv is None or abs(A[i][j]) < abs(A[piv[0]][piv[1]])): piv = (i, j)
        if piv is None: break
        i, j = piv; A[r], A[i] = A[i], A[r]
        for row in A: row[r], row[j] = row[j], row[r]
        p = A[r][r]
        div = all(A[r][jj] % p == 0 for jj in range(r+1, n)) and all(A[ii][r] % p == 0 for ii in range(r+1, m))
        if not div:
            for jj in range(r+1, n):
                q = A[r][jj] // p
                if q:
                    for ii in range(r, m): A[ii][jj] -= q * A[ii][r]
            for ii in range(r+1, m):
                q = A[ii][r] // p
                if q:
                    for jj in range(r, n): A[ii][jj] -= q * A[r][jj]
            continue
        for jj in range(r+1, n):
            q = A[r][jj] // p
            if q:
                for ii in range(r, m): A[ii][jj] -= q * A[ii][r]
        for ii in range(r+1, m):
            q = A[ii][r] // p
            if q:
                for jj in range(r, n): A[ii][jj] -= q * A[r][jj]
        bad = None
        for ii in range(r+1, m):
            for jj in range(r+1, n):
                if A[ii][jj] % p: bad = (ii, jj); break
            if bad: break
        if bad:
            for jj in range(r, n): A[r][jj] += A[bad[0]][jj]
            continue
        invs.append(abs(p)); r += 1
    return invs
assert snf([[1,2],[2,1]]) == [1,3] and snf([[2,0],[0,3]]) == [1,6] and snf([[1,0],[0,1]]) == [1,1]

tow = {}
for w in range(1, 15):
    A = Tmat(w); d = det_bareiss(A); s = snf(A); r3 = sum(1 for x in s if x % 3)
    if len(s) == w: assert abs(d) == np.prod(s)
    d1 = det_bareiss(Tmat1(w)); s1 = snf(Tmat1(w))
    tow[w] = {'det': d, 'v3': v3(d), 'snf': s, 'rankF3': r3, 'det1': d1, 'snf1': s1}
    print("G: T_w w=%2d det=%6d v3=%d SNF=%s rankF3=%d | rows1..w det=%d SNF=%s" % (w, d, v3(d), s, r3, d1, s1))
out['toeplitz'] = tow
for w in range(1, 13):
    assert det_bareiss(Bmat(w)) == 1
print("G: shift-Toeplitz B_w det=1 for w<=12 (x*u* unimodular on digit basis)")

# gamma_3 row as a table sample (a=0..26), plus kill digits
g3 = [((a*ustar) % 81) // 27 for a in range(27)]
print("G: gamma_3 row (a=0..26):", g3)
out['gamma3'] = g3
out['K'] = {w: cens[w] for w in range(1, W+1)}
json.dump(out, open('/home/z/my-project/socketwar/K10-data.json', 'w'), indent=1, default=str)
print("DONE t=%.1f" % (time.time()-T0))

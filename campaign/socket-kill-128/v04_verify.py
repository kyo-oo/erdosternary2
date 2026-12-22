#!/usr/bin/env python3
"""V04 — Operation SK-128, Wave V. Independent verification (own code, exact big-int).
(1) Iron Law constant: consecutive clusters, 3-free part vs 4^C(n,2), fit at n=5,6,7.
(2) S04 Phi-basis: own exp3 construction, 8x8 champion-tree matrix, det = +-3^3?
(3) D01 finite-W correction: W=8 exact budget, 25-trit gap.
Only DOSSIER.md / K06.md / S04.md / D01.md were read; all numbers re-derived here."""
import math, itertools, random

L3, L4 = math.log(3), math.log(4)
log3 = lambda x: math.log(x)/L3

def v3(m):
    v = 0
    while m % 3 == 0: m //= 3; v += 1
    return v

def f3(m): return (4**m - 1)//3**(1+v3(m))   # 3-free part of 4^m-1 (unit scaled)

print("="*74)
print("PART 1 — IRON LAW CONSTANT (consecutive clusters, exact big-int)")
K06 = {3:6.512, 4:17.320, 5:37.218, 6:68.735, 7:113.393}
tab = {}
ok_lte = ok_fact = ok_bound = True
for n in range(3, 8):
    for s in (1, 2, 3, 4):                     # cluster {s, s+1, ..., s+n-1}
        J = list(range(s, s+n))
        D = 1
        for a, b in itertools.combinations(J, 2):
            D *= 4**b - 4**a
            ok_lte &= (v3(4**b - 4**a) == 1 + v3(b - a))
        v = v3(abs(D)); U = abs(D)//3**v
        Uf, vf = 1, 0
        for a, b in itertools.combinations(J, 2):
            Uf *= 4**a*f3(b-a); vf += 1 + v3(b-a)
        ok_fact &= (Uf == U and vf == v)
        ok_bound &= (U >= 4**(n*(n-1)//2))
        if s == 1: tab[n] = log3(U)
print("LTE v3(4^b-4^a) = 1+v3(b-a), every pair, all clusters:", ok_lte)
print("exact identity |Delta| = 3^v * U, U = prod 4^{j_i}*f(gap):", ok_fact)
print("3-free part U >= 4^C(n,2) (n=3..7, starts s=1..4):", ok_bound)
print("f(1..9) =", [f3(m) for m in range(1,10)], "(K06: 1,5,7,85,341,455,5461,21845,9709)")
print("c_n (s=1):", {n: round(tab[n],3) for n in sorted(tab)}, "| K06 table match:",
      all(abs(tab[n]-K06[n]) < 5e-4 for n in tab))

def c_exact(n):
    D = 1
    for a, b in itertools.combinations(range(1, n+1), 2): D *= 4**b - 4**a
    return abs(D)//3**v3(abs(D))
c8, c9 = log3(c_exact(8)), log3(c_exact(9))
print(f"c_8 = {c8:.3f} (K06/D01: 174.718);  c_9 = {c9:.3f} (D01: 255.232)")

def c_form(n):  # exact identity form: C(n+1,3)*log3(4) + sum (n-m) log3 f(m)
    return math.comb(n+1,3)*log3(4) + sum((n-m)*log3(f3(m)) for m in range(1, n))
print("formula identity vs exact big-int (n=3..9):",
      all(abs(c_form(n) - log3(c_exact(n))) < 1e-9 for n in range(3, 10)))

print("FIT at n=5,6,7:")
print("  raw c_n/n^3 =", {n: round(tab[n]/n**3, 4) for n in (5, 6, 7)},
      "(D01: 0.298, 0.318, 0.331 — below 0.4206)")
def S(n):  return sum((n-m)*(1+v3(m))   for m in range(1, n))
def Rf(n): return sum((n-m)*log3(1-4.0**(-m)) for m in range(1, n))
xs, ys = [], []
for n in (5, 6, 7):
    xs.append((n**3-n)/3.0); ys.append(tab[n] + S(n) - Rf(n))
slope = sum(x*y for x, y in zip(xs, ys))/sum(x*x for x in xs)
resid = max(abs(y-(L4/L3)*x) for x, y in zip(xs, ys))
print(f"  structure fit c_n = a*(n^3-n)/3 - S(n) + R(n): a = {slope:.6f} = log3(4) = {L4/L3:.6f};")
print(f"  => cubic coefficient a/3 = {slope/3:.6f} vs log3(4)/3 = {L4/L3/3:.6f} (residual {resid:.1e}, identity exact)")
print("  trend c_n/n^3 (n=9,14,30,60,100,200):",
      {n: round(c_form(n)/n**3, 3) for n in (9, 14, 30, 60, 100, 200)},
      "(D01: 0.350, 0.372, 0.398, 0.409, 0.413, 0.417 -> 0.42062 from below)")

print("="*74)
print("PART 2 — S04 PHI-BASIS (own exp3 construction)")
def s3d(k):
    s = 0
    while k: s += k % 3; k //= 3
    return s

def exp3_3x(x, W):
    """exp_3(3x) mod 3^W: exact 3-adic series, 3s carried out of k!.
    NOTE: e_k = k - v3(k!) = (k+s3(k))/2 is NOT monotone (dips at k=3^j),
    so never early-break; since e_k >= (k+1)/2, k <= 2W+1 suffices."""
    M = 3**W; x %= M; d = 1; s = 1
    for k in range(1, 2*W+2):
        d *= k
        while d % 3 == 0: d //= 3          # d = k!/3^v3(k!) exactly
        e = k - (k - s3d(k))//2            # k - v3(k!)
        if e < W:
            s = (s + pow(3, e, M)*pow(x, k, M)*pow(d, -1, M)) % M
    return s

def Phi(w, x): return (exp3_3x(x, w+1)//3**w) % 3

def make_ustar(P=131):                      # u* = log(4)/3 in Z_3 (own ladder)
    M = 3**P; L = 0; k = 1
    while k < P+5:
        kk = k; v = 0
        while kk % 3 == 0: kk //= 3; v += 1
        L = (L + (1 if k % 2 else -1)*pow(3, k-v, M)*pow(kk, -1, M)) % M; k += 1
    return L//3
us = make_ustar()
print("u* mod 3^20 =", us % 3**20, "== 235352482:", us % 3**20 == 235352482)
print("exp3(3u*) mod 3^40 == 4:", exp3_3x(us, 40) == 4)
# multiplicative law exp3(3m*u*) = 4^m mod 3^W (receipt incl. formerly bug-prone W=6,20)
print("exp3(3m*u*) == 4^m mod 3^W, m=1..6, W in {6,7,9,12,20,40}:",
      all(exp3_3x(m*us, W) == pow(4, m, 3**W) for m in range(1, 7) for W in (6, 7, 9, 12, 20, 40)))

okw = True
for w in range(1, 6):                       # well-defined on Z/3^{w+2}: exhaustive
    M = 3**(w+2)
    for x in range(M): okw &= (Phi(w, x) == Phi(w, x + M))
rng = random.Random(128)
for w in range(6, 9):                       # random spot checks
    for _ in range(300):
        x = rng.randrange(3**13); t = rng.randrange(10**6)
        okw &= (Phi(w, x) == Phi(w, x + t*3**(w+2)))
print("Phi_w well-defined on Z/3^{w+2} (exhaustive w<=5, random w<=8):", okw)
print("socket shape Phi_w(m*u*) = digit_w(4^m), m=1..6, w=1..8 (48/48):",
      all(Phi(w, m*us) == (4**m//3**w) % 3 for m in range(1, 7) for w in range(1, 9)))

def is_clean(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True
nodes = [x for x in range(1, 100) if is_clean(x)][:8]
print("champion-tree nodes (8 smallest clean):", nodes, "(D01: 1,3,4,9,10,12,13,27)")
print("guards Phi_1(e)=eps0, Phi_2(e)=(eps1+eps0)%3 on all 8 nodes:",
      all(Phi(1, e) == e % 3 and Phi(2, e) == ((e//3)+(e % 3)) % 3 for e in nodes))

def det_bareiss(A):
    A = [r[:] for r in A]; n = len(A); sign = 1; prev = 1
    for i in range(n-1):
        if A[i][i] == 0:
            for r in range(i+1, n):
                if A[r][i] != 0: A[i], A[r] = A[r], A[i]; sign = -sign; break
            else: return 0
        for r in range(i+1, n):
            for c in range(i+1, n):
                A[r][c] = (A[r][c]*A[i][i] - A[r][i]*A[i][c])//prev
            A[r][i] = 0
        prev = A[i][i]
    return sign*A[n-1][n-1]

Mx = [[Phi(w, e) for w in range(1, 9)] for e in nodes]
d = det_bareiss(Mx)
print(f"8x8 det[Phi_w(node)], cols w=1..8: det = {d}; |det| = {abs(d)}; v3 = {v3(abs(d)) if d else 0};",
      f"log3|det| = {log3(abs(d)):.4f}; sep = {v3(abs(d))-log3(abs(d)):.4f}" if d else "det = 0")

# cross-receipts of the construction against banked dets (champions / ladder)
def Dfirst(j, L=32):
    t = (j*us) % 3**L
    for i in range(L):
        if (t//3**i) % 3 == 2: return i
    return L
champs = [2037, 6111, 4111, 12333, 36999, 10363, 31089, 5215]     # DOSSIER w=20..27
print("D(j) of champions w=20..27:", [Dfirst(m) for m in champs], "== 20..27:",
      [Dfirst(m) for m in champs] == list(range(20, 28)))
d5 = det_bareiss([[Phi(w, m*us) for w in range(1, 6)] for m in champs[:5]])
d6 = det_bareiss([[Phi(w, m*us) for w in range(1, 7)] for m in champs[:6]])
print(f"champions 5x5 det = {d5} (D01: -1); 6x6 det = {d6} (D01: +1)")
ladder = [12, 36, 22, 43, 129, 387, 346, 1038]                    # D01: min{j: D(j)=d}, d=4..11
print("D(ladder) =", [Dfirst(m) for m in ladder], "== 4..11:",
      [Dfirst(m) for m in ladder] == list(range(4, 12)))
dl = det_bareiss([[Phi(w, m*us) for w in range(1, 9)] for m in ladder])
print(f"ladder 8x8 det = {dl} (D01: 2, sep -0.631); sep = {v3(abs(dl))-log3(abs(dl)):.3f}" if dl else "ladder det = 0")

print("="*74)
print("PART 3 — W=8 EXACT BUDGET (D01 finite-W correction)")
# translation law receipt: U(J-1) = U(J)/4^C(n,2) exact
Jt = (3, 5, 8, 13, 21, 34, 55, 89)
Uof = lambda J: abs(math.prod(4**b-4**a for a, b in itertools.combinations(J, 2)))//3**v3(abs(math.prod(4**b-4**a for a, b in itertools.combinations(J, 2))))
print("translation law U(J-1)*4^C(8,2) == U(J) exact:",
      Uof(tuple(j-1 for j in Jt))*4**28 == Uof(Jt))
best = None
for rest in itertools.combinations(range(2, 17), 7):   # j1=1 by translation law
    J = (1,)+rest
    c = sum(log3(4**a*f3(b-a)) for a, b in itertools.combinations(J, 2))
    if best is None or c < best[0]: best = (c, J)
print("exhaustive argmin (j1=1<j2<..<j8<=16):", best[1], "== consecutive {1..8}:",
      best[1] == tuple(range(1, 9)))
asym = (L4/L3/3)*512
Sigma = (1/6 + 0.025 + 0.1)*512
print(f"W=8 exact budget c_8 = {c8:.3f} = {c8/512:.4f}*8^3 (0.341); asymptotic 0.4206*8^3 = {asym:.2f}")
print(f"earnings Sigma = (1/6+0.025+0.1)*512 = {Sigma:.2f} (0.2917*8^3 = {0.2917*512:.2f})")
print(f"true W=8 gap = c_8 - Sigma = {c8-Sigma:.1f} trits (D01: 25.3 — '25 trits');",
      f"old asymptotic-ledger gap = {asym-Sigma:.1f} (the overstated 66)")

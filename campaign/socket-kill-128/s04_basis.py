#!/usr/bin/env python3
# S04 — FUNCTION-SIDE DIVISIBILITY BASIS HUNT (Operation SK-128, Wave S)
# A: falling factorial (z)_k on clean z | B: Phi_w digit reads | C: Newton/Gregory
import math, random
from fractions import Fraction

VINF = 1 << 30
def v3(n):
    if n == 0: return VINF
    n = abs(n); v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
def inv(a, m): return pow(a, -1, m)
def l3(x): return math.log(abs(x), 3) if x else float('nan')

# ---- u* ladder (DOSSIER §1) ----
PREC = 46; MP = 3**PREC
L4 = 0
for k in range(1, PREC + 5):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    L4 = (L4 + (1 if k % 2 else -1) * pow(3, k - v, MP) * inv(k2, MP)) % MP
ustar = L4 // 3
assert ustar % 3**20 == 235352482, ustar % 3**20
print("u* ok mod 3^20:", ustar % 3**20)

def clean_depth(x, W):
    for t in range(W):
        if (x // 3**t) % 3 > 1: return t
    return W
def digits3(x, W): return [(x // 3**t) % 3 for t in range(W)]
def E_list(w):
    E = [0]
    for t in range(w): E += [e + 3**t for e in E]
    return sorted(E)
def bareiss(mat):
    n = len(mat); A = [row[:] for row in mat]
    sign, prev = 1, 1
    for i in range(n - 1):
        if A[i][i] == 0:
            for r in range(i + 1, n):
                if A[r][i] != 0:
                    A[i], A[r] = A[r], A[i]; sign = -sign; break
            else: return 0
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                A[r][c] = (A[r][c]*A[i][i] - A[r][i]*A[i][c]) // prev
        prev = A[i][i]
    return sign * A[-1][-1]
def vdm(zs):
    p = 1
    for a in range(len(zs)):
        for b in range(a+1, len(zs)): p *= zs[b] - zs[a]
    return p
def sepn(D): return v3(D) - l3(D) if D else float('nan')

# ================= PART A: falling factorial =================
print("\n=== A: falling factorial (z)_k, v3 at clean z vs socket z vs random ===")
def mean_vk(Z, kmax):
    out = []
    for k in range(1, kmax+1):
        tot = 0; cnt = 0
        for z in Z:
            if z < k: continue
            p = 1
            for i in range(k): p *= (z - i)
            tot += v3(p); cnt += 1
        out.append(tot/cnt)
    return out
E8, E10, E12 = E_list(8), E_list(10), E_list(12)
random.seed(7); RAND = [random.randrange(3**12) for _ in range(4096)]
invu8 = inv(ustar % 3**8, 3**8)
M8 = sorted((e*invu8) % 3**8 for e in E8)
mA8, mA12, mR, mM8 = mean_vk(E8,12), mean_vk(E12,12), mean_vk(RAND,12), mean_vk(M8,12)
def fth(i, w=12):
    return sum(2.0**-t for t in range(1, w+1) if clean_depth(i, t) >= t)
th = [sum(fth(i) for i in range(k)) for k in range(1,13)]
print("k         :", list(range(1,13)))
print("E8        :", [round(x,3) for x in mA8])
print("E12       :", [round(x,3) for x in mA12])
print("M8 socket :", [round(x,3) for x in mM8])
print("random    :", [round(x,3) for x in mR])
print("theory f  :", [round(x,3) for x in th])
print("E12 bonus :", [round(a-b,3) for a,b in zip(mA12,mR)])
print("f(i) i=0..26:", [round(fth(i),3) for i in range(27)])
print("all-clean i<=26:", [i for i in range(27) if clean_depth(i,4)>=4])
zs = [5,14,23,41,59]
FF = [[math.prod(zs[i]-t for t in range(k)) for k in range(5)] for i in range(5)]
print("blindness det[(z)_k]/VdM =", bareiss(FF)//vdm(zs))
BB = [[math.comb(zs[i], k) for k in range(5)] for i in range(5)]
print("blindness det[C(z,k)]*prod(k!)/VdM =",
      bareiss(BB)*math.prod(math.factorial(k) for k in range(5))//vdm(zs))

# ================= PART B: Phi_w digit reads =================
print("\n=== B: Phi_w(x) = digit_w(exp_3(3x)) — the exp3 read basis ===")
def exp3_3x(x, WM):
    M = 3**WM; s = 1 % M
    for k in range(1, 4*WM+4):
        v = 0; k2 = k
        while k2 % 3 == 0: k2 //= 3; v += 1
        if k - v >= WM: break
        s = (s + pow(x, k, M)*pow(3, k-v, M)*inv(k2, M)) % M
    return s
print("exp_3(3u*) == 4 mod 3^40:", exp3_3x(ustar % 3**41, 40) == 4)
ok1 = ok2 = True
for e in E_list(6):
    eps = digits3(e, 6); v = exp3_3x(e, 8)
    ok1 &= ((v//3) % 3 == eps[0])
    ok2 &= ((v//9) % 3 == (eps[1] + 2*eps[0]) % 3)
print("guard: Phi_1(e)=eps_0:", ok1, "| Phi_2(e)=(eps_1+2eps_0)%3:", ok2)

print("-- B3: census matrix [Phi_j(e)], rows E_w\\{0}, cols j=1..2^w-1 --")
resB3 = []
for w in [2,3,4,5]:
    n = 2**w - 1
    rows = []
    for e in E_list(w):
        if e == 0: continue
        v = exp3_3x(e, n+2)
        rows.append([(v//3**j) % 3 for j in range(1, n+1)])
    D = bareiss(rows)
    resB3.append((n, D))
    print(f"w={w} n={n}: " + (f"v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f}" if D else "det=0 DEGENERATE"))
print("high-read variant (cols n+1..2n):")
for w in [3,4]:
    n = 2**w - 1
    rows = []
    for e in E_list(w):
        if e == 0: continue
        v = exp3_3x(e, 2*n+2)
        rows.append([(v//3**j) % 3 for j in range(n+1, 2*n+1)])
    D = bareiss(rows)
    print(f"w={w} n={n}: " + (f"v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f}" if D else "det=0 DEGENERATE"))

print("-- B1: champion grid [digit_j(4^m)], champs w=20..30 --")
champs = [2037,6111,4111,12333,36999,10363,31089,5215,15645,46935,140805]
for n in range(4, 12):
    WM = n+2
    rows = []
    for m in champs[:n]:
        v = pow(4, m, 3**WM)
        rows.append([(v//3**j) % 3 for j in range(1, n+1)])
    D = bareiss(rows); V = vdm(champs[:n])
    s = f"v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f}" if D else "det=0"
    print(f"n={n}: Phi: {s} | VdM: v3={v3(V)} log3={l3(V):.2f} sep={sepn(V):.2f}")

print("-- B2: survivor tree window (depth>=8, branch of 2037 mod 81) --")
K = 15; MK = 3**K; uK = ustar % MK
surv = []; r = 0
for j in range(1, 200001):
    r = (r + uK) % MK
    d = 0; x = r
    while x % 3 <= 1 and d < K: x //= 3; d += 1
    if d >= 8: surv.append(j)
print("survivors depth>=8 in [1,2e5]:", len(surv))
rb = 2037 % 81
cls = {}
for j in surv: cls[j % 81] = cls.get(j % 81, 0) + 1
if cls.get(rb, 0) < 16:
    rb = max(cls, key=cls.get)
win = sorted(j for j in surv if j % 81 == rb)[:16]
print("branch", rb, "(in M_4:", clean_depth((rb*ustar) % 3**4, 4) >= 4, ") count", cls[rb], "window:", win)
V = vdm(win)
print(f"window VdM(16): v3={v3(V)} log3={l3(V):.2f} sep={sepn(V):.2f}")
for n in [8, 12, 16]:
    WM = n+2
    rows = []
    for m in win[:n]:
        v = pow(4, m, 3**WM)
        rows.append([(v//3**j) % 3 for j in range(1, n+1)])
    D = bareiss(rows); Vn = vdm(win[:n])
    s = f"v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f}" if D else "det=0"
    print(f"n={n}: Phi: {s} | VdM: v3={v3(Vn)} log3={l3(Vn):.2f} sep={sepn(Vn):.2f}")

# ================= PART C: Newton / Gregory =================
print("\n=== C: Newton/Gregory ===")
K2 = 19; MK2 = 3**K2; uK2 = ustar % MK2
champ = [None]*(K2+2); best = 0; r = 0
for j in range(1, 6000):
    r = (r + uK2) % MK2
    d = 0; x = r
    while x % 3 <= 1 and d < K2: x //= 3; d += 1
    if d > best:
        for t in range(best+1, d+1): champ[t] = j
        best = d
print("champions w=1..18:", [champ[w] for w in range(1,19)])
print("v3 of champions  :", [v3(champ[w]) for w in range(1,19)])

print("-- C-i: Newton table of champion stream (nodes x_w=w, data m_w): v3(dd) --")
W = 10
xs = list(range(1, W+1)); ys = [champ[w] for w in xs]
dd = [[Fraction(y) for y in ys]]
for k in range(1, W):
    prev = dd[-1]; cur = []
    for i in range(len(prev)-1):
        cur.append((prev[i+1]-prev[i]) / Fraction(xs[i+k]-xs[i]))
    dd.append(cur)
for k in range(W):
    row = []
    for d in dd[k]:
        row.append('ZERO' if d == 0 else v3(d.numerator)-v3(d.denominator))
    print(f"k={k}:", row)

print("-- C-ii: Newton-basis det on tree window (≡ VdM) + u*-stream dd table --")
N = 8
nodes = win[:N]
NB = [[math.prod([nodes[i]-nodes[t] for t in range(j)]) for j in range(N)] for i in range(N)]
print("Newton det / VdM =", bareiss(NB)//vdm(nodes), "(±1 => blindness)")
ysw = [(m*ustar) % 3**13 for m in nodes]
ddw = [[Fraction(y) for y in ysw]]
for k in range(1, N):
    prev = ddw[-1]; cur = []
    for i in range(len(prev)-1):
        cur.append((prev[i+1]-prev[i]) / Fraction(nodes[i+k]-nodes[i]))
    ddw.append(cur)
for k in range(N):
    row = []
    for d in ddw[k]:
        row.append('ZERO' if d == 0 else v3(d.numerator)-v3(d.denominator))
    print(f"stream dd k={k}:", row)
print("pair depths v3(win_b - win_a), a<b<8:")
print([[v3(nodes[b]-nodes[a]) for b in range(a+1,N)] for a in range(N-1)])

print("-- C-iii: champion path nested chain e_w = 2037*u* mod 3^(w+1) --")
path = [(2037*ustar) % 3**(w+1) for w in range(20)]
print("path clean depth by w:", [clean_depth(path[w], w+1) for w in range(20)])
pd = [[v3(path[b]-path[a]) for b in range(a+1,20)] for a in range(19)]
print("min pair depth by a:", [min(pd[a]) for a in range(19)])
for L in [8,12,16,20]:
    V = vdm(path[:L])
    print(f"path VdM L={L}: v3={v3(V)} log3={l3(V):.2f} sep={sepn(V):.2f}")
print("\nmarginal sep rates:")
if len(resB3) > 2 and all(D for _,D in resB3):
    (n1,D1),(n2,D2) = resB3[-2], resB3[-1]
    print(f"B3 census: dsep/dn = ({sepn(D2):.2f}-{sepn(D1):.2f})/{n2-n1} = {(sepn(D2)-sepn(D1))/(n2-n1):.3f}/order")

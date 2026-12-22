# K09 — mixed-level Vandermonde on ONE eternal clean stream (dual grid + rescue)
import math
from fractions import Fraction

PREC = 45; M = 3**PREC
inv = lambda a, m: pow(a, -1, m)
def term3(k, s):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return s * pow(3, k-v, M) * inv(k2, M) % M
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 else -1)) % M; k += 1
u = L4 // 3
assert u % 3**20 == 235352482 and u % 2187 == 664 and u % 3 == 1
x = (-inv(u, M) * inv(2, M)) % M              # x* = -u*^-1/2, all-1-address fixed point
assert (x*u + inv(2, M)) % M == 0              # x**u* = -1/2 EXACT
assert (x - (inv(u, M) + 3*x)) % M == 0        # IFS fixed point receipt
for v in range(1, PREC+1):                      # ETERNAL clean receipt, every level
    assert (x % 3**v) * u % 3**v == (3**v-1)//2
h2 = (-inv(2, M)) % M
assert all((h2//3**i) % 3 == 1 for i in range(PREC))     # -1/2 = all-1 digits
h7 = (-7 * inv(2, M)) % M
d7 = ''.join(str((h7//3**i) % 3) for i in range(10))
dig = [(x // 3**i) % 3 for i in range(PREC)]
zp  = [i for i in range(PREC) if dig[i] == 0]
y = 7*x % M
zpy = [i for i in range(PREC) if (y//3**i) % 3 == 0]
print("x* digits 0..44 :", ''.join(map(str, dig)))
print("x* zero pos(0i) :", zp)
print("7x* zero pos    :", zpy[:14], " first collapse W =", (zpy[0]+2 if zpy else None))
print("-7/2 digits     :", d7, "(eternal rider 2: 1,0,then all-1)")
print("pins: x*%243 =", x % 243, ", 7x*%243 =", y % 243, " (banked {43,58})")
assert (x % 243, y % 243) == (43, 58)

def v3(n):
    if n == 0: return None
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v

def bareiss(A):
    n = len(A); A = [r[:] for r in A]; sign = 1; prev = 1
    for kk in range(n-1):
        if A[kk][kk] == 0:
            for i in range(kk+1, n):
                if A[i][kk] != 0:
                    A[kk], A[i] = A[i], A[kk]; sign = -sign; break
            else: return 0
        for i in range(kk+1, n):
            for j in range(kk+1, n):
                A[i][j] = (A[i][j]*A[kk][kk] - A[i][kk]*A[kk][j]) // prev
        prev = A[kk][kk]
    return sign * A[-1][-1]

def grid(pts):
    W = len(pts)
    A = [[p**j for j in range(W)] for p in pts]
    D = bareiss(A)
    prod = 1
    for i in range(W):
        for j in range(i+1, W): prod *= pts[j]-pts[i]
    assert D == prod, "Bareiss != product"
    return D

def fit(d):
    Ws = sorted(d)
    X = [[Fraction(W**3), Fraction(W**2), Fraction(W)] for W in Ws]
    yv = [Fraction(d[W]) for W in Ws]
    XtX = [[sum(X[i][r]*X[i][s] for i in range(len(Ws))) for s in range(3)] for r in range(3)]
    Xty = [sum(X[i][r]*yv[i] for i in range(len(Ws))) for r in range(3)]
    AUG = [XtX[r][:] + [Xty[r]] for r in range(3)]
    for c in range(3):
        p = next(r for r in range(c, 3) if AUG[r][c] != 0)
        AUG[c], AUG[p] = AUG[p], AUG[c]
        for r in range(3):
            if r != c:
                f = AUG[r][c]/AUG[c][c]
                for cc in range(c, 4): AUG[r][cc] -= f*AUG[c][cc]
    a, b, cc = [float(AUG[r][3]/AUG[r][r]) for r in range(3)]
    return a, b, cc, max(abs(d[W]-(a*W**3+b*W**2+cc*W)) for W in Ws)

print("\n=== GRID A (mandate literal): x* residues, levels 1..W ===")
for W in range(2, 13):
    D = grid([x % 3**v for v in range(1, W+1)])
    vv = v3(D)
    if vv is None:
        print(f"W={W:2d}  Delta = 0  SINGULAR/COLLAPSED (r_4=r_5=43 zero digit)")
    else:
        lg = math.log(abs(D), 3)
        print(f"W={W:2d}  v3={vv}  formula={(W**3-W)//6}  ok={vv==(W**3-W)//6}  "
              f"log3|D|={lg:.4f}  sep={vv-lg:.4f}  |D|={abs(D)}")

print("\n=== GRID B (rider VALUE stream x=-1/2): eps_v=(3^v-1)/2 ===")
dB = {}
for W in range(2, 13):
    D = grid([(3**v-1)//2 for v in range(1, W+1)])
    vv = v3(D); f = (W**3-W)//6
    assert vv == f, (W, vv, f)          # theorem: exact at ALL W
    lg = math.log(abs(D), 3); dB[W] = vv - lg
    print(f"W={W:2d}  v3={vv:3d}  formula={f:3d} ok=True  log3|D|={lg:9.4f}  sep={dB[W]:9.4f}")

print("\n=== GRID C (M-side rescue): x* de-duplicated levels (skip coalesced) ===")
dup = {i+1 for i in zp}
dC = {}
for W in range(2, 13):
    S = [v for v in range(1, PREC) if v not in dup][:W]
    pts = [x % 3**v for v in S]
    assert len(set(pts)) == W
    D = grid(pts); vv = v3(D); lg = math.log(abs(D), 3); dC[W] = vv - lg
    print(f"W={W:2d}  Smax={S[-1]:2d}  v3={vv:3d}  naive={(W**3-W)//6:3d}  "
          f"bonus={vv-(W**3-W)//6:+3d}  log3|D|={lg:9.4f}  sep={dC[W]:9.4f}")

fa = fit({W: dB[W] for W in range(4, 13)})
fc = fit({W: dC[W] for W in range(4, 13)})
print(f"\nFIT B: a={fa[0]:.6f}  b={fa[1]:.6f}  c={fa[2]:.6f}   maxresid={fa[3]:.4f}")
print(f"FIT C: a={fc[0]:.6f}  b={fc[1]:.6f}  c={fc[2]:.6f}   maxresid={fc[3]:.4f}")
print(f"closed forms: a = -1/6 = {-1/6:.6f};  1/6+log3(2)/2 = {1/6+math.log(2,3)/2:.6f}")
print("sep sign: sep = v3(Delta) - log3|Delta| (negative = Hadamard deficit)")

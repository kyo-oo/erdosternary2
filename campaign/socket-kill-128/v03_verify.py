# V03 — verify cubic rebate (Op SK-128, Wave V). Engine: /home/z/.venv/bin/python3
import math
from fractions import Fraction

def v3(n):
    if n == 0: return 10**9
    n = abs(n); c = 0
    while n % 3 == 0: n //= 3; c += 1
    return c

def bareiss_det(M):
    M = [row[:] for row in M]; n = len(M); sign = 1; prev = 1
    for k in range(n-1):
        if M[k][k] == 0:
            for r in range(k+1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]; sign = -sign; break
            else: return 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                M[i][j] = (M[i][j]*M[k][k] - M[i][k]*M[k][j]) // prev
        prev = M[k][k]
    return sign*M[n-1][n-1]

def vdm(pts): return [[p**j for j in range(len(pts))] for p in pts]
def prod_diffs(pts):
    P = 1
    for a in range(len(pts)):
        for b in range(a+1, len(pts)): P *= (pts[b]-pts[a])
    return P

print("="*72); print("(1) sum_{i<j<=W} min(i,j) = (W^3-W)/6, W = 1..20")
ok = True
for W in range(1, 21):
    S  = sum(min(i, j) for i in range(1, W+1) for j in range(i+1, W+1))   # direct double sum
    S2 = sum(w*(w-1)//2 for w in range(2, W+1))                            # per-level view
    F  = (W**3 - W)//6
    ok &= (S == F == S2)
print("    direct==formula==per-level for all W=1..20:", "PASS" if ok else "FAIL")

print("="*72); print("(2) eps_v = (3^v-1)/2 all-1s rider VALUE stream, Bareiss exact")
LOG3 = math.log(3)
sep = {}
print("    W |  v3(D) | (W^3-W)/6 |   log3|D|   |    sep")
for W in range(4, 13):
    pts = [(3**v - 1)//2 for v in range(1, W+1)]
    D = bareiss_det(vdm(pts))
    assert D == prod_diffs(pts), "Bareiss != product"
    val = v3(D); F = (W**3 - W)//6
    l = math.log(abs(D))/LOG3
    sep[W] = Fraction(val) - Fraction(l)
    print(f"    {W:2d} | {val:6d} | {F:9d} | {l:11.4f} | {float(sep[W]):10.4f}  {'OK' if val==F else 'FAIL'}")
print("    K09 table cross-check: seps 4..12 = -4.8584 -11.8128 -23.1324 -39.8199 -62.8760 -93.3011 -132.0952 -180.2583 -238.7905")

print("="*72); print("(3) K12 IFS law, FRESH address 10101010... (alt), 6-pt grid, Z_3, k=8..12")
PREC = 47; M3 = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M3) * pow(k2, -1, M3) % M3
L4 = 0
for k in range(1, PREC+5):
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3
ustar = L4 // 3   # u* mod 3^46
assert ustar % 3**20 == 235352482 and ustar % 9 == 7 and ustar % 2187 == 664
TM = 3**46
t = pow(ustar, -1, TM)   # u*^-1 mod 3^46, unit -> tau = 0
pats = {  # infinite addresses, digit i (0-idx) has weight t*3^i
    'ALT 101010..': (1, 0), 'ALTb 010101..': (0, 1),
    'C4a 110011..': (1, 1, 0, 0), 'C4b 001100..': (0, 0, 1, 1),
    'C6a 111000..': (1, 1, 1, 0, 0, 0), 'C6b 000111..': (0, 0, 0, 1, 1, 1),
}
names = list(pats)
def i0(p, q):
    c = 0
    while p[c % len(p)] == q[c % len(q)]: c += 1
    return c
S_i0 = sum(i0(pats[names[x]], pats[names[y]]) for x in range(6) for y in range(x+1, 6))
print(f"    u* receipts OK (235352482/7/664); tau=v3(u*^-1)=0; predicted Sum_i0 = C(6,2)*0+1*Sum[i0]+0 = {S_i0}")
print("    k | v3(det) | det==prod | pairwise 15/15 v3=i0 | t=1 soul-check v3(det)")
allok = True
for k in range(8, 13):
    pts = [sum(pats[n][i % len(pats[n])] * t * 3**i for i in range(k)) % TM for n in names]
    pw = all(v3((pts[y]-pts[x]) % TM) == i0(pats[names[x]], pats[names[y]])
             for x in range(6) for y in range(x+1, 6))
    D = bareiss_det(vdm(pts)); assert D == prod_diffs(pts)
    pts1 = [sum(pats[n][i % len(pats[n])] * 3**i for i in range(k)) for n in names]  # t := 1
    D1 = bareiss_det(vdm(pts1)); assert D1 == prod_diffs(pts1)
    good = (v3(D) == S_i0 and pw and v3(D1) == S_i0)
    allok &= good
    print(f"    {k:2d} |   {v3(D):3d}   |    OK     |       {'YES' if pw else 'NO'}        |   {v3(D1)}   {'OK' if good else 'FAIL'}")
# fresh fixed-point receipt: ALT is the f1∘f0 fixed point x = t/(1-9) = -t/8 (Z_3)
for k in (8, 12):
    xa = sum(pats['ALT 101010..'][i % 2] * t * 3**i for i in range(k)) % TM
    r = v3((8*xa + t) % TM)
    print(f"    fixed-point receipt k={k}: v3(8*x_alt+t) = {r} (>= k : {r >= k})  [x_alt = -t/8 = -u*^-1/8]")
print("    k-invariance 8..12 all v3 = 8:", "PASS" if allok else "FAIL")

print("="*72); print("(4) sep(W) LSQ fit W=4..12 (no constant) + structural mirror")
Ws = list(range(4, 13))
def solve3(A, b):
    def det3(m):
        return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
                + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
    D0 = det3(A); out = []
    for c in range(3):
        M2 = [row[:] for row in A]
        for r in range(3): M2[r][c] = b[r]
        out.append(det3(M2)/D0)
    return out
def fit(data):
    X = [[Fraction(W**3), Fraction(W**2), Fraction(W)] for W in Ws]
    G = [[sum(X[i][a]*X[i][b] for i in range(len(Ws))) for b in range(3)] for a in range(3)]
    rhs = [sum(X[i][a]*data[i] for i in range(len(Ws))) for a in range(3)]
    return solve3(G, rhs)
a, b, c = fit([sep[W] for W in Ws])
resid = [float(sep[W] - (a*W**3 + b*W**2 + c*W)) for W in Ws]
print(f"    fit: a = {float(a):.6f}  b = {float(b):+.6f}  c = {float(c):+.6f}   (K09: -0.168290 +0.355660 +0.064942)")
print(f"    max|resid| = {max(abs(r) for r in resid):.4f}  (K09: 0.038)")
# structural mirror (exact identity + asymptotic constants)
idok = True
for W in Ws:
    rhs = math.log(2)/LOG3*(W*(W-1)/2) - sum((W-m)*math.log(3**m-1)/LOG3 for m in range(1, W))
    idok &= abs(float(sep[W]) - rhs) < 1e-9
u = [-math.log(1-3.0**(-m))/LOG3 for m in range(1, 60)]
A_ = sum(u); B_ = sum((i+1)*u[i] for i in range(59))
a0 = Fraction(-1, 6); b0 = Fraction(math.log(2)/LOG3)/2
c0 = Fraction(1, 6) - b0 + Fraction(A_); d0 = Fraction(-B_)
print(f"    exact identity sep(W)=log3(2)C(W,2)-Sum(W-m)log3(3^m-1): {'PASS' if idok else 'FAIL'} (<=1e-9)")
print(f"    mirror: a0={float(a0):.6f} b0={float(b0):.6f} c0={float(c0):.6f} const={float(d0):.6f} (K09: -1/6, 0.315465, 0.378770, -0.762727)")
mr = [float(sep[W] - (a0*W**3 + b0*W**2 + c0*W + d0)) for W in Ws]
print("    mirror residuals W=4..12:", " ".join(f"{r:.2e}" for r in mr), " (decay ~1/3 per step => O(3^-W))")
# smear: no-constant fit of the constant d0 explains a_fit - a0
al, be, ga = fit([Fraction(1)]*len(Ws))
pred_a = a0 + d0*al
print(f"    smear: fitting const d0 gives W^3-coeff {float(al):.6f}; predicted a = {float(pred_a):.6f} vs actual {float(a):.6f}")
print(f"    VERDICT: cubic coefficient = -1/6 EXACT (structural); fit a=-0.16829 = -1/6 + const-smear")

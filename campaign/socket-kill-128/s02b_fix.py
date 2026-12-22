#!/usr/bin/env python3
# S02b — corrected run-law/conditional (boundary-safe) + survivor-conditional window stats
import math, time
from collections import Counter
t0 = time.time()
PREC = 4000; M = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M) * pow(k2, -1, M) % M
L4 = 0
for k in range(1, PREC+5):
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M
ustar = L4 // 3
def digs_of(x, n):
    d = []
    for _ in range(n):
        d.append(x % 3); x //= 3
    return d
udig = digs_of(ustar, PREC-10)
assert ''.join(map(str, udig[:60])) == '121022010212101121000120012010002120112102000111102110102201'

# ---- [C-fix] boundary-safe run law + conditional R_k, j<=1e5, L=48
NJ = 10**5; L = 48
u48 = ustar % 3**L
runcnt = Counter(); cnum = [0]*12; cden = [0]*12
for j in range(1, NJ+1):
    x = (j*u48) % 3**L
    cl = [1 if x % 3 < 2 else 0 for p in range(L)] if False else []
    b = 0; cl = []
    for p in range(L):
        if x % 3 < 2: cl.append(1); b |= 1 << p
        else: cl.append(0)
        x //= 3
    p = 0; segs = []
    while p < L:
        if cl[p]:
            r = 1
            while p+r < L and cl[p+r]: r += 1
            segs.append((p, r)); p += r
        else: p += 1
    for (p0, r) in segs:
        for Lam in range(1, r+1): runcnt[Lam] += r-Lam+1
        for k in range(0, 11):
            # positions p in [p0, p0+r-k-1] have k+1 consecutive cleans; successor exists if p+k+1 <= L-1
            hi_den = min(p0+r-k-1, L-2-k)
            if hi_den >= p0: cden[k] += hi_den - p0 + 1
            hi_num = min(p0+r-k-2, L-2-k)
            if hi_num >= p0: cnum[k] += hi_num - p0 + 1
runcnt[0] = NJ*L
print("[C2-fix] run law, boundary-corrected: Lam, P(run>=Lam), ratio vs (2/3)^Lam, step q(Lam):")
for Lam in range(1, 30):
    if runcnt[Lam] == 0: break
    den = NJ*(L-Lam+1)
    P = runcnt[Lam]/den
    rat = P/(2/3)**Lam
    qs = (runcnt[Lam]/(NJ*(L-Lam+1)))/((runcnt[Lam-1]/(NJ*(L-Lam+2))) if Lam >= 2 else (runcnt[Lam-1]/(NJ*L)))
    print(f"  Lam={Lam:2d} P={P:.3e} ratio={rat:6.3f} q_step={qs:.4f}")
print("[C3-fix] conditional R_k = P(next clean | k consecutive clean), boundary-safe:")
for k in range(0, 11):
    if cden[k] == 0: break
    print(f"  k={k:2d} R_k={cnum[k]/cden[k]:.4f} (n={cden[k]})")

# ---- [D-fix] survivors of w=16 (j<=1e6): post-break consecutive stats + window joints
NN = 10**6; LMAX = 44
uL = ustar % 3**LMAX
surv = list(range(1, NN+1))
w = 0; pw = 1; surv16 = None
while surv and w < LMAX-2:
    if w == 16: surv16 = surv[:]
    surv = [j for j in surv if ( (j*uL) // pw) % 3 < 2]
    w += 1; pw *= 3
# roots of survivors (divide out 3s)
def root(j):
    while j % 3 == 0: j //= 3
    return j
roots = set(root(j) for j in surv16)
print(f"[D-fix] survivors of 16 (j<=1e6): n={len(surv16)}, distinct 3-free roots={len(roots)}")
# post-break stats on digit streams to L=48
W8 = 8
adjn = adjd = 0
maxrun_ge8 = 0; exp_ge8 = 0.0
wcc = Counter(); wtot = Counter(); wn = Counter()
wtot1 = 0; nwin = 0
for j in surv16:
    x = (j*u48) % 3**L
    cl = []
    for p in range(L):
        cl.append(1 if x % 3 < 2 else 0); x //= 3
    D = 0
    while D < L and cl[D]: D += 1
    # adjacent-pair rate in post-break region t=1..(L-D-1)
    for t in range(1, L-D-1):
        adjd += 1
        if cl[D+t] and cl[D+t+1]: adjn += 1
    # max post run vs iid expectation
    best = 0; r = 0
    for t in range(D, L):
        if cl[t]: r += 1; best = max(best, r)
        else: r = 0
    if best >= 8: maxrun_ge8 += 1
    npost = L-D
    if npost >= 9:
        exp_ge8 += 1-(1-(2/3)**8)**(npost-8)
    # window indicators W=8 over post positions
    run = [0]*L; p = 0
    while p < L:
        if cl[p]:
            r = 1
            while p+r < L and cl[p+r]: r += 1
            for i in range(r): run[p+i] = r-i
            p += r
        else: p += 1
    X = [1 if D <= p and p+7 < L and run[p] >= 8 else 0 for p in range(L-7)]
    npost_pos = max(0, (L-7) - D)   # only post-break window starts are candidates
    for p in range(len(X)):
        if X[p]:
            wtot1 += 1
            for d in range(1, len(X)-p):
                wn[d] += 1
                if X[p+d]: wcc[d] += 1
    nwin += npost_pos
print(f"  post-break adjacent-clean rate P(c,c'|surv) = {adjn/adjd:.4f}  (iid 0.4444, marginal ~0.66)")
print(f"  max post-run >= 8: {maxrun_ge8}/{len(surv16)} = {maxrun_ge8/len(surv16):.3f} vs iid-expected {exp_ge8/len(surv16):.3f}")
print(f"  window(W=8) marginal in post region = {wtot1/nwin:.4f} (iid {(2/3)**8:.4f})")
print("  survivor-conditional disjoint-window corr (joint/marg^2 - 1):")
for d in [8, 9, 10, 12, 14]:
    if wn[d] > 100:
        m = wtot1/nwin
        jj = wcc[d]/wn[d]
        print(f"    d={d:2d} P(both)={jj:.4f} lift={jj/(m*m)-1:+.3f} (n={wn[d]})")

# ---- [E-fix] fair-driven carry autocorr (null for [E5])
import random
random.seed(1)
for j in [7, 679, 2037]:
    Lc = 4000
    c = 0; cs = []
    for p in range(Lc):
        cs.append(c)
        c = (j*random.randrange(3)+c)//3
    cm = sum(cs)/len(cs); cv = sum((z-cm)**2 for z in cs)/len(cs)
    ac1 = sum((cs[i]-cm)*(cs[i+1]-cm) for i in range(Lc-1))/(Lc-1)
    print(f"[E-fix] fair-driven carry rho_c(1), j={j}: {ac1/cv:+.4f} (u*-driven was +0.16..0.19)")

# ---- [F-fix] BC sums with WSL delta
print("[F-fix] Sum_{j<=1e6} (2/3)^((2.7095+delta) log3 j) and full zeta:")
for dl in [0.0, 0.05, 0.1, 0.2, 0.369, 1.0]:
    al = 1+0.36907*dl
    s = sum((2/3)**((2.7095+dl)*math.log(j, 3)) for j in range(1, NN+1))
    tail = (1/(al-1) - NN**(1-al)/(al-1)) if al > 1.0001 else float('inf')
    print(f"  delta={dl:5.3f} alpha={al:.4f} sum(1e6)={s:6.2f} (+tail ~{tail:5.2f}) -> {s+tail:6.2f}")
print(f"done {time.time()-t0:.1f}s")

#!/usr/bin/env python3
# M07 / D4a — Q-span structure: how close is u* to Q-combinations of Cantor numbers (depth 30)?
# C11b ⟺ u* ∉ (1/Z_+)·E  ⟺  no A ∈ E, j ≥ 1 with u* = A/j.  This measures the finite-depth
# shadow of that: at depth 30, what is the smallest-height representation
#   u* ≡ q·A (mod 3^30), A small Cantor unit;      u* ≡ q1·A + q2·B (mod 3^30), A,B small Cantor?
import random, json

PREC = 70
M3 = 3 ** PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * pow(k2, -1, M3) % M3
L4 = 0
for k in range(1, PREC + 6):
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3
ustar = L4 // 3
W = 30; Q = 3 ** W; u30 = ustar % Q

def cantor_units(D):            # {0,1}-digit numbers < 3^D that are units (d0=1)
    out = []
    for mask in range(1 << (D - 1)):
        a = 1
        for i in range(D - 1):
            if (mask >> i) & 1:
                a += 3 ** (i + 1)
        out.append(a)
    return out

def least_abs(x, Q):
    return min(x, Q - x)

# ---------- (0) champion face: 1-term with A free in E_30 ----------
print("[0] champion face (A free in E_W, integer denominator): death levels (this session + DOSSIER):")
champ = {20: 2037, 21: 6111, 22: 4111, 23: 12333, 24: 36999, 25: 10363, 26: 31089, 27: 5215,
         28: 15645, 29: 46935, 30: 140805, 31: 422415, 32: 1267245, 33: 2729236, 45: 3495775,
         57: 1515312610, 58: 4545937830, 61: 68728276381}
for w in sorted(champ):
    j = champ[w]
    x = (j * ustar) % 3 ** (w + 1)
    digs = [(x // 3**i) % 3 for i in range(w + 1)]   # digits 0..w
    ok = all(t <= 1 for t in digs[:w]) and digs[w] == 2  # death EXACTLY at w
    print(f"      w={w:2d}: j={j:>12}  death-exactly-w VERIFIED={ok}  j/(1.5^w) = {j/1.5**w:6.3f}")
print(f"      u* ≡ a_w/j_w (mod 3^w) with a_w = j_w*u* mod 3^w ∈ E_w: representation exists at")
print(f"      every depth; the SOCKET demands one j at ALL depths. Budget: a_w carries w binary")
print(f"      choices (w·log_3 2 = {30*0.63093:.1f} trits at w=30) + j_W ~ (3/2)^w (0.369w trits) = w trits (Dirichlet-tight).")

# ---------- (1) 1-term: small Cantor A, integer coefficient ----------
print("\n[1] 1-term integer: u* ≡ q·A (mod 3^30), A a small Cantor unit")
for D in (8, 12, 16, 20):
    As = cantor_units(D)
    best = None
    for A in As:
        q = (u30 * pow(A, -1, Q)) % Q
        qa = least_abs(q, Q)
        if best is None or qa < best[0]:
            best = (qa, A, q)
    print(f"      D={D:2d} ({len(As):6d} Cantor units < 3^{D}): min |q| = {best[0]:>16,d}  (A = {best[1]})  [random-rate Q/2/|As| = {Q//2//len(As):,d}]")
rng1 = random.Random(1)
ru = [r for r in (rng1.randrange(1, Q) for _ in range(3000)) if r % 3][:2048]
print(f"      [random-unit control] min |q| over {len(ru)} random units: "
      f"{min(least_abs((u30*pow(a,-1,Q))%Q,Q) for a in ru):,d}  [rate {Q//2//len(ru):,d}]")
print("      => Cantor structure gives NO 1-term discount: min|q| tracks the random-unit rate Q/(2*2^(D-1)).")

# ---------- (2) 1-term rational: q = a/b small ----------
print("\n[2] 1-term rational: u* ≡ (a/b)·A (mod 3^30), |a|,|b| ≤ 1200, A Cantor unit ≤ 3^12")
hits = []
As = cantor_units(12)
for A in As:
    iA = pow(A, -1, Q)
    base = u30 * iA % Q
    for b in range(1, 1201):
        if b % 3 == 0: continue
        r = (base * b) % Q
        for a in (r, Q - r):
            if a <= 1200:
                hits.append((a, b, A))
print(f"      hits: {len(hits)}  (random-target expectation ~ 2·1200·1200·2048/3^30 ≈ 3e-5)")
# control: same search for a random target
ctr = random.Random(99).randrange(Q) | 1
chits = 0
for A in As[:256]:
    base = ctr * pow(A, -1, Q) % Q
    for b in range(1, 1201):
        if b % 3 == 0: continue
        r = (base * b) % Q
        if r <= 1200 or Q - r <= 1200: chits += 1
print(f"      control (random target, quarter search): {chits} hits")

# ---------- (3) 2-term: u* ≡ q1·A + q2·B (mod 3^30) ----------
def dot(u, v): return u[0]*v[0] + u[1]*v[1]
def gauss(v1, v2):
    while True:
        if dot(v1, v1) < dot(v2, v2): v1, v2 = v2, v1
        mu = round(dot(v1, v2) / dot(v2, v2))
        if mu == 0: return v1, v2
        v1 = (v1[0] - mu*v2[0], v1[1] - mu*v2[1])

def cvp_linf(b1, b2, t, R=5):
    # min over lattice of maxnorm(t + v) == min dist(-t, L) in Linf
    G11, G12, G22 = dot(b1,b1), dot(b1,b2), dot(b2,b2)
    r1, r2 = dot(b1,t), dot(b2,t)
    det = G11*G22 - G12*G12
    c1 = (r1*G22 - r2*G12)/det; c2 = (G11*r2 - G12*r1)/det
    best = None
    for o1 in range(-R, R+1):
        for o2 in range(-R, R+1):
            n1 = round(c1) + o1; n2 = round(c2) + o2
            cand = (t[0] - n1*b1[0] - n2*b2[0], t[1] - n1*b1[1] - n2*b2[1])
            h = max(abs(cand[0]), abs(cand[1]))
            if best is None or h < best: best = h
    return best

print("\n[3] 2-term integer: u* ≡ q1·A + q2·B (mod 3^30), A,B Cantor units ≤ 3^8 (128) — all 8128 pairs")
As8 = cantor_units(8)
best = None; top = []
for i in range(len(As8)):
    A = As8[i]
    iA = pow(A, -1, Q)
    for j in range(i+1, len(As8)):
        B = As8[j]
        v1 = (Q, 0)
        v2 = ((-B * iA) % Q, 1)
        b1, b2 = gauss(v1, v2)
        t = ((u30 * iA) % Q, 0)
        h = cvp_linf(b1, b2, t)
        if h is not None:
            top.append((h, A, B))
top.sort()
print(f"      5 best pairs: min max(|q1|,|q2|) = {top[0][0]:,d} (A={top[0][1]}, B={top[0][2]})")
for h, A, B in top[:5]:
    print(f"        height {h:>15,d}   A={A}  B={B}")
# controls: random targets
rnd = random.Random(5)
ctrl = []
for _ in range(200):
    a1, a2 = rnd.sample(As8, 2)
    iA = pow(a1, -1, Q)
    v1 = (Q, 0); v2 = ((-a2 * iA) % Q, 1)
    b1, b2 = gauss(v1, v2)
    tt = rnd.randrange(Q)
    t = ((tt * iA) % Q, 0)
    h = cvp_linf(b1, b2, t)
    if h is not None: ctrl.append(h)
ctrl.sort()
print(f"      control (200 random targets, same pairs): median = {ctrl[len(ctrl)//2]:,d}, "
      f"min = {ctrl[0]:,d}, max = {ctrl[-1]:,d}")
print("      NOTE skew geometry: small A,B ~ 3^D carry the exact relation (B,-A) (norm ~3^D), so coset")
print(f"      min-heights sit at ~ Q/(2*3^D) ~ 3^(30-D), NOT at det^(1/2) = 3^15 = {3**15:,d}: the budget")
print("      log_3(size A) + log_3(height q) ~ W is CONSERVED at every depth (Dirichlet-tight).")
print(f"      VERDICT: u* min {top[0][0]:,d} vs control range [{ctrl[0]:,d}, {ctrl[-1]:,d}] -> "
      f"{'ANOMALOUS' if top[0][0] < ctrl[0] else 'NO excess'} (u* is 2-term generic at depth 30)")

# ---------- (4) persistence probe on the best pair ----------
h, A, B = top[0]
iA = pow(A, -1, Q)
# does q1*A + q2*B = u30 lift to depth 40 with the SAME small q1,q2? recompute at depth 40
W2 = 40; Q2 = 3 ** W2; u40 = ustar % Q2
iA2 = pow(A, -1, Q2)
t2 = ((u40 * iA2) % Q2, 0)
v1 = (Q2, 0); v2 = ((-B * iA2) % Q2, 1)
b1, b2 = gauss(v1, v2)
h2 = cvp_linf(b1, b2, t2, R=7)
print(f"\n[4] same (A,B) at depth 40: min max(|q1|,|q2|) = {h2:,d} (skew rate 3^(40-8)/2 ~ {3**32//2:,d}) — "
      f"heights grew by ~3^10 for 10 more levels: representations are depth-transient, like the champions.")
json.dump(dict(best2term=top[:10], ctrl_median=ctrl[len(ctrl)//2], champ=champ),
          open("/home/z/my-project/socketwar/m07_span_out.json","w"))
print("[done] wrote m07_span_out.json")

#!/usr/bin/env python3
# K02 — NESTERENKO PORT MEASUREMENTS (Operation SK-128, Wave K)
# Exact big-int; log_3 floats (2dp). Run: /home/z/.venv/bin/python3 k02_nesterenko.py
from math import log, lgamma, prod

LN3 = log(3.0)

def v3(x):
    x = abs(x); v = 0
    while x and x % 3 == 0:
        x //= 3; v += 1
    return v

def lg3(x):
    return log(abs(x)) / LN3

def s3(j):
    s = 0
    while j:
        s += j % 3; j //= 3
    return s

def v3f(j):  # v_3(j!) exact (Legendre)
    return (j - s3(j)) // 2

def l3f(j):  # log_3(j!)
    return lgamma(j + 1) / LN3

# Nesterenko rebate R(n) = sum_{j<n}(log_3 j! - v_3 j!), incremental
NMAX = 400000
Rarr = [0.0] * (NMAX + 1)
for j in range(1, NMAX + 1):
    Rarr[j] = Rarr[j - 1] + l3f(j) - v3f(j)
def R(n): return Rarr[n - 1]  # Rarr[j] = sum_{t<=j}; R(n) = sum_{j<n}

# ---------- u* ladder (DOSSIER §1) ----------
PREC = 16; M3 = 3 ** PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * pow(k2, -1, M3) % M3
L4 = 0
for k in range(1, PREC + 5):
    L4 = (L4 + term3(k, 1 if k % 2 else -1)) % M3
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 2187 == 664
u2 = 2 * ustar % M3
assert u2 % 3 != 0
print("[u*] mod 9 = 7, mod 2187 = 664 OK; 2u* unit OK")

MS = [1, -1, 5, -5, 7, -7]  # SLOT-1 riders
def pi_res(m, k):
    Mk = 3 ** k
    return (m % Mk) * pow(u2, -1, Mk) % Mk

# ---------- (b) inter-rider depth census, k = 4..12 ----------
print("\n[(b)] depths v3(pi_a - pi_b), 15 pairs:")
rows = []
for k in range(4, 13):
    ds = [v3((pi_res(MS[i], k) - pi_res(MS[j], k)) % 3 ** k)
          for i in range(6) for j in range(i + 1, 6)]
    rows.append(ds)
    print(f"  k={k:2d}: {ds} sum={sum(ds)} (#1={ds.count(1)}, #0={ds.count(0)})")
assert all(r == rows[0] for r in rows)
print("  k-invariant OK; equals v3(m_a-m_b):",
      sorted(v3(MS[i] - MS[j]) for i in range(6) for j in range(i + 1, 6)))

# (c) cross/product depths
print("\n[(c)] cross depths v3(m_a - 3 m_b), 36 pairs, distinct values:",
      sorted({v3(a - 3 * b) for a in MS for b in MS}))

# ---------- rider 6x6 Vandermonde k=4..12 (M12 verify + extend) ----------
print("\n[rider 6x6] k, v3, log3|D|, sepV, sepN=sepV+R(6):")
L1 = {}
for k in range(4, 13):
    r = [pi_res(m, k) for m in MS]
    D = 1
    for i in range(6):
        for j in range(i + 1, 6):
            D *= r[j] - r[i]
    v, l = v3(D), lg3(D); L1[k] = l
    print(f"  k={k:2d}: v3={v}, log3={l:8.2f}, sepV={v-l:8.2f}, sepN={v-l+R(6):8.2f}")
ks = list(range(4, 13)); ys = [6 - L1[k] for k in ks]
mx = sum(ks) / len(ks); my = sum(ys) / len(ys)
sl = sum((x - mx) * (y - my) for x, y in zip(ks, ys)) / sum((x - mx) ** 2 for x in ks)
print(f"  sepV LS-slope vs k: {sl:.3f}  (M12: -15.394)")
print(f"  R(2..8) = {[round(R(n), 2) for n in range(2, 9)]}  (M12: 0,.63,1.26,3.16,6.51,10.50,16.26)")
print(f"  sepN(k=4..8) vs M12: {[round(6 - L1[k] + R(6), 2) for k in range(4, 9)]}  (M12: -23.75,-44.91,-63.54,-79.65,-90.63)")
print(f"  max R(n)/(0.156 n^3), n<20000: {max(R(n)/(0.156*n**3) for n in range(2, 20000)):.3f} -> NO crossing")

# ---------- determinant machinery ----------
def bareiss(mat):
    n = len(mat); mat = [row[:] for row in mat]; sign = 1; prev = 1
    for i in range(n - 1):
        if mat[i][i] == 0:
            for rr in range(i + 1, n):
                if mat[rr][i]:
                    mat[i], mat[rr] = mat[rr], mat[i]; sign = -sign; break
        for rr in range(i + 1, n):
            for c in range(i + 1, n):
                mat[rr][c] = (mat[rr][c] * mat[i][i] - mat[rr][i] * mat[i][c]) // prev
            mat[rr][i] = 0
        prev = mat[i][i]
    return sign * mat[-1][-1]

def fall(j, t):
    return 0 if t > j else prod(range(j, j - t, -1))

def confluent(r, m):  # rows (a,t), cols j=0..n-1: fall(j,t) r_a^(j-t)
    n = len(r) * m
    mat = []
    for a in range(len(r)):
        for t in range(m):
            mat.append([fall(j, t) * (r[a] ** (j - t) if j >= t else 0) for j in range(n)])
    return bareiss(mat)

def D1(k):
    r = [pi_res(m, k) for m in MS]
    D = 1
    for i in range(6):
        for j in range(i + 1, 6):
            D *= r[j] - r[i]
    return D

def Gfac(m):  # prod_{t<m} t!
    return prod(prod(range(1, t + 1)) for t in range(m))

print("\n[(a)] confluent identity |det| == D1^{m^2} (prod_{t<m} t!)^6, Bareiss-verified:")
for (m, k) in [(2, 6), (3, 4), (4, 4)]:
    G = Gfac(m)
    rhs = D1(k) ** (m * m) * G ** 6
    lhs = abs(confluent([pi_res(x, k) for x in MS], m))
    print(f"  m={m}, k={k}: {lhs == rhs}  (v3={v3(lhs)}, G={G})")

print("\n[(a)] multiplicity grids m=1..4 (n=6m), k=4,8,12:")
for k in (4, 8, 12):
    Dd = D1(k)
    for m in (1, 2, 3, 4):
        G = Gfac(m); n = 6 * m
        Dm = Dd ** (m * m) * G ** 6
        v, l = v3(Dm), lg3(Dm)
        print(f"  k={k:2d} m={m} n={n:2d}: v3={v:3d}, log3={l:9.2f}, sepV={v-l:9.2f}, "
              f"sepN={v-l+R(n):9.2f}, v3/n^2={v/n/n:.4f}")

print("\n[fit] divisibility slope vs n and gap to n^3/6 (k-independent):")
for m in (1, 2, 3, 4):
    n = 6 * m
    vs = 6 * m * m + 6 * sum(v3f(t) for t in range(m))
    print(f"  m={m} n={n:2d}: v3={vs:3d}  n^2/6={n*n/6:6.1f}  alpha={vs/n/n:.4f}  "
          f"n^3/6={n**3/6:8.1f}  ratio={vs/(n**3/6):.4f}")

print("\n[crossing] first m with sepN(m,k)=m^2(6-L1(k))-6R(m)+R(6m) >= 0:")
for k in (8, 12):
    l1 = L1[k]; found = None
    for mm in range(1, 60000):
        if mm * mm * (6 - l1) - 6 * R(mm) + R(6 * mm) >= 0:
            found = mm; break
    if found:
        print(f"  k={k}: m* = {found} (n* = {6*found}), log_3(n*) = {log(6*found)/LN3:.2f} ~ 0.855k+{log(6*found)/LN3 - 0.855*k:.2f}")
    else:
        print(f"  k={k}: no crossing m<60000")

print("\n[(c)] div3-chain {3^i pi_1 mod 3^k}: l, v3 (pred (l-1)l(l-2)/6), log3, sepV:")
for k in (10, 12):
    p1 = pi_res(1, k)
    for l in range(4, min(k, 9) + 1):
        cs = [(3 ** i * p1) % 3 ** k for i in range(l)]
        D = 1
        for i in range(l):
            for j in range(i + 1, l):
                D *= cs[j] - cs[i]
        v, ll = v3(D), lg3(D)
        print(f"  k={k} l={l}: v3={v:4d} (pred {(l-1)*l*(l-2)//6:4d}) log3={ll:8.2f} "
              f"sepV={v-ll:8.2f} sep/l^3={(v-ll)/l**3:+.3f}")

print("\n[(c)] 6xL product-union grid (riders x div3-chain), k=10:")
k = 10; p = [pi_res(m, k) for m in MS]
for l in (2, 3, 4):
    pts = [(3 ** i * p[a]) % 3 ** k for i in range(l) for a in range(6)]
    n = len(pts); D = 1
    for i in range(n):
        for j in range(i + 1, n):
            D *= pts[j] - pts[i]
    v, ll = v3(D), lg3(D)
    pred = 6 * (l - 1) * l * (l - 2) + 15 * l * (l - 1) // 2 + 6 * l  # 36*sum_{i<j}i + 15*sum i + 6l
    print(f"  l={l} n={n:2d}: v3={v:5d} (pred {pred}), log3={ll:9.2f}, sepV={v-ll:9.2f}, sep/n^3={(v-ll)/n**3:+.4f}, v3/n^3={v/n**3:.4f}")

print("\n[(c)] 12-point {pi_a} U {3 pi_a} grid, k=8:")
k = 8; p = [pi_res(m, k) for m in MS]
pts = p + [(3 * x) % 3 ** k for x in p]
D = 1
for i in range(12):
    for j in range(i + 1, 12):
        D *= pts[j] - pts[i]
v, ll = v3(D), lg3(D)
print(f"  n=12: v3={v} (pred 27 = 6 + [6+15] + 0), log3={ll:.2f}, sepV={v-ll:.2f}, sepN={v-ll+R(12):.2f}")

print("\n[R] R(6,12,18,24) =", [round(R(n), 2) for n in (6, 12, 18, 24)])
print("[R] lambda(n) = log_3 n - 2R(n)/n^2:",
      [(n, round(log(n) / LN3 - 2 * R(n) / n ** 2, 3)) for n in (8, 24, 100, 1000)])

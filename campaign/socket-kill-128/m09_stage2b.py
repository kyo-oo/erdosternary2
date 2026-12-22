#!/usr/bin/env python3
# M09 stage 2b: true depth of the deep champions; extended scan; exhibits.
import time, math

PREC = 220
M = 3 ** PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M
L4 = 0
for k in range(1, PREC + 5):
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M
ustar = L4 // 3
uinv = inv(ustar, M)

def digs(x, k):
    d = []
    for _ in range(k):
        d.append(x % 3); x //= 3
    return d

def depth(n, W):
    t = n * (ustar % 3 ** W) % 3 ** W
    d = 0
    while d < W and t % 3 != 2:
        t //= 3; d += 1
    return d

print("[deep] true depths (W=100):", flush=True)
for n in (7, 5215, 2729236, 3495775):
    print("   n=%-8d depth=%d" % (n, depth(n, 100)), flush=True)
n = 3495775
e = n * ustar % 3 ** 60
print("[deep] 3495775*u* digits 1..48 (LSD first):", ''.join(map(str, digs(e, 48))), flush=True)
print("[deep] e := 3495775*u* mod 3^48 is Cantor-clean:", all(d != 2 for d in digs(e, 48)), flush=True)
print("[deep] v_3(3495775*u* - e) exact = depth; v_3(3495775) = 0; u* - e/n distance =", depth(n, 100), flush=True)

# exhibit: best small approximation n=7
e7 = 7 * ustar % 3 ** 16
print("[exhibit] 7*u* mod 3^14 digits:", ''.join(map(str, digs(e7, 14))), " clean14:", all(d != 2 for d in digs(e7, 14)), flush=True)
print("[exhibit] => u* = (7u*)/7 + O(3^-14): v_3(u* - e/7) = 14 with n = 7", flush=True)

# extended scan N=3e7, W=60: cumulative champions + exact-depth table
t0 = time.time()
N = 30_000_000
W = 60
MW = 3 ** W
uW = ustar % MW
best = {}
rec = 0
firstexact = {}
for n in range(1, N + 1):
    t = n * uW % MW
    d = 0
    while d < W and t % 3 != 2:
        t //= 3
        d += 1
    if d > rec:
        for w in range(rec + 1, d + 1):
            best[w] = n
        rec = d
    if d >= 20 and d not in firstexact:
        firstexact[d] = n
print("[scan2] N=3e7 t=%.0fs max depth=%d" % (time.time() - t0, rec), flush=True)
def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v
print("[champ>=w] w m_w dist=depth-v3(m_w) m_w/1.5^w", flush=True)
for w in sorted(best):
    m = best[w]
    print("   %2d %-9d %-3d %.3f" % (w, m, w - v3(m), m / 1.5 ** w), flush=True)
print("[exact-w] min n with depth exactly w (w>=25):", {w: firstexact[w] for w in sorted(firstexact) if w >= 25}, flush=True)
print("[dossier-match] exact-depth mins == dossier w=25..30?",
      all(firstexact.get(w) == v for w, v in {25: 10363, 26: 31089, 27: 5215, 28: 15645, 29: 46935, 30: 140805}.items()), flush=True)
print("[extinct] ln(N)/ln(1.5) for N=3e7: %.2f" % math.log(N, 1.5), flush=True)

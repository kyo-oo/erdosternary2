import numpy as np, math

PREC = 64; M = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M) * pow(k2, -1, M) % M
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 else -1)) % M; k += 1
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 2187 == 664 and ustar % 3**20 == 235352482
x = ustar; digs = []
for i in range(60): digs.append(str(x % 3)); x //= 3
assert ''.join(digs) == "121022010212101121000120012010002120112102000111102110102201"
print("u* receipts: OK (7 mod 9, 664 mod 2187, mod 3^20, digits[0..59])")

def depth_prof(jv, L=40):
    x = (jv * ustar) % 3**L; d = []
    for i in range(L): d.append(x % 3); x //= 3
    return d
for jv in (7, 2037):
    d = depth_prof(jv); D = -1
    for i in range(len(d)):
        if d[i] in (0,1): D = i
        else: break
    print(f"j={jv}: digits 0..{D} of j*u* clean (champion level {D})")

Emasks = [np.array([True])]
for t in range(1, 15):
    p = 3**(t-1); m = np.zeros(3**t, dtype=bool)
    m[:p] = Emasks[-1]; m[p:2*p] = Emasks[-1]
    Emasks.append(m)
for t in range(2, 14):
    E = np.nonzero(Emasks[t])[0]; assert set(E.tolist()) & set(((-E) % 3**t).tolist()) <= {0}
print("E cap -E = {0} verified (t=2..13)")

rows = []
for w in range(1, 13):
    W = w + 1; U = ustar % 3**W
    j = np.arange(3**W, dtype=np.int64); T = (j * U) % 3**W
    Lcard = int(Emasks[W][T].sum())
    minper = W
    for s in range(W):
        if np.array_equal(Emasks[W][T], Emasks[W][(T + (3**s)*U) % 3**W]): minper = s; break
    ak = []
    for k in range(W):
        Tk = T[:3**k]; low = Tk % 3**k
        clean = Emasks[k][low]; carry = Tk // 3**k
        ak.append(int(np.unique(carry[clean]).size))
    dfa = 2 + sum(ak)
    mins = [min(2**k, 3**(W-k)) for k in range(W)]
    dev = [(k, ak[k], mins[k]) for k in range(W) if ak[k] != mins[k]]
    rows.append((w, W, Lcard, minper, dfa, ak, dev))

print("\nw  W  |L_w|  minPer  DFA  a_k  deviations(a_k vs min)")
for (w, W, Lc, mp, dfa, ak, dev) in rows:
    print(f"{w:2d} {W:2d} {Lc:5d}={2**W} 3^{mp}  {dfa:4d}  {ak}  dev={dev}")

print("\nratios:", [round(rows[i][4]/rows[i-1][4], 4) for i in range(1, len(rows))])
ws = np.array([r[0] for r in rows], float); ys = np.array([math.log(r[4]) for r in rows], float)
A = np.vstack([ws, np.ones_like(ws)]).T
slope, inter = np.linalg.lstsq(A, ys, rcond=None)[0]
print(f"log-fit: base = exp(slope) = {math.exp(slope):.4f}  (log_6 3 -> base 2^0.6131 = {2**(math.log(3)/math.log(6)):.4f})")

def moore(W, U, EW):
    off = [0]
    for k in range(W): off.append(off[-1] + 3**k)
    ACC = off[W]; REJ = ACC+1; N = REJ+1
    tg = np.zeros((N,3), dtype=np.int64)
    for k in range(W-1):
        v = np.arange(3**k)
        for d in range(3): tg[off[k]+v, d] = off[k+1] + v + d*3**k
    pw = 3**(W-1); v = np.arange(pw)
    for d in range(3):
        mem = EW[((v + d*pw) * U) % 3**W]
        tg[off[W-1]+v, d] = np.where(mem, ACC, REJ)
    for d in range(3): tg[ACC, d] = ACC; tg[REJ, d] = REJ
    acc = np.zeros(N, dtype=bool)
    for k in range(W):
        v = np.arange(3**k); acc[off[k]+v] = EW[(v*U) % 3**W]
    acc[ACC] = True
    block = acc.astype(np.int64); nb = 2
    while True:
        key = ((block*4 + block[tg[:,0]])*4 + block[tg[:,1]])*4 + block[tg[:,2]]
        uq, inv = np.unique(key, return_inverse=True)
        if len(uq) == nb: break
        nb = len(uq); block = inv
    return nb

print("\nMoore cross-check (w, Moore, formula):")
for w in range(1, 9):
    W = w + 1; U = ustar % 3**W
    m = moore(W, U, Emasks[W])
    print(w, m, rows[w-1][4], "OK" if m == rows[w-1][4] else "MISMATCH")

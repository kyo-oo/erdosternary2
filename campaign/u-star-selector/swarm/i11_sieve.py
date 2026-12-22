# I11 — THE 2-ADIC SIEVE ON CANTOR WORDS — numerical laboratory
# N_k(L) = #{clean words w = sum eps_i 3^i, eps in {0,1}, i < L  (i.e. 0 <= w < 3^L):  2^k | w}
import numpy as np, itertools, math, sys
from math import comb

def build_half(idxs, mod):
    arr = np.zeros(1, dtype=np.uint64)
    m1 = np.uint64(mod - 1)
    for i in idxs:
        p = np.uint64(pow(3, i, mod))
        arr = np.concatenate([arr, arr + p])
        arr &= m1
    return arr

def counts_L(L, kmax=None):
    """dict k -> N_k(L), exact, by meet-in-the-middle."""
    if kmax is None: kmax = 2 * L
    h = (L + 1) // 2
    big = 1 << (2 * L)          # work modulus 2^{2L}
    A = build_half(range(h), big)
    B = build_half(range(h, L), big)
    out = {}
    for k in range(1, kmax + 1):
        m = 1 << k
        mask = np.uint64(m - 1)
        a = (A & mask).astype(np.int64)
        b = np.sort((B & mask).astype(np.int64))
        tgt = (m - a) % m
        i1 = np.searchsorted(b, tgt, 'left')
        i2 = np.searchsorted(b, tgt, 'right')
        out[k] = int((i2 - i1).sum())
    return out

def fan(k, L):
    """paid degeneracy fan: {4^m' * 3^a : m' in {0,1,4}, 2^(2m') | 2^k needs 2m' >= k, w < 3^L}"""
    c = 0
    for m0, v in [(1, 2), (4, 8)]:
        if k <= v:
            w0 = 4 ** m0; a = 0
            while w0 * 3 ** a < 3 ** L:
                c += 1; a += 1
    return c

def digits3(x):
    d = []
    while x: d.append(x % 3); x //= 3
    return d or [0]

def clean(x): return all(d <= 1 for d in digits3(x))
def ndig3(x): return len(digits3(x))
def v2(x): return (x & -x).bit_length() - 1 if x else 10**9

print("="*100)
print("PART 1: THE EXTINCTION CURVE  N_k(L), L=1..30, k=1..2L  (exact, meet-in-the-middle)")
print("="*100)
allC = {}
for L in range(1, 31):
    allC[L] = counts_L(L)
    pass

# 1a. Sub-diagonal law: for k >= L:  N_k(L) == 1 + fan(k,L)?
viol = []
for L in range(1, 31):
    for k in range(L, 2 * L + 1):
        if allC[L][k] != 1 + fan(k, L):
            viol.append((L, k, allC[L][k], 1 + fan(k, L)))
print("SUB-DIAGONAL LAW (k>=L): N_k(L) = 1 + fan(k,L)?  violations:", viol if viol else "NONE (L<=30, all k in [L,2L])")

# 1b. DIAGONAL SIEVE: N_L(L) = 1 + fan(L,L)?
ds = [(L, allC[L][L], 1 + fan(L, L)) for L in range(1, 31)]
bad = [t for t in ds if t[1] != t[2]]
print("DIAGONAL SIEVE at k=L: N_L(L) vs 1+fan:", "PASS all L<=30" if not bad else f"FAIL {bad}")
print("   N_L(L) values L=1..30:", [allC[L][L] for L in range(1, 31)])

# 1c. Champion law: N_{L+3}(L) = 1 and N_{L+2}(L) = 1 + [L in {6,7}]?
ch = []
for L in range(1, 28):
    ch.append((L, allC[L].get(L + 3), allC[L].get(L + 2)))
ok = all(t[1] == 1 and t[2] == (2 if t[0] in (6,7) else 1) for t in ch)
print("CHAMPION LAW: N_{L+3}(L)=1 and N_{L+2}(L)=2 iff L in {6,7}:", "PASS L<=27" if ok else ch)

# 1d. transition table: sporadic excess eps(L,k) = N_k(L) - 1 - fan(k,L) for k = L-j
print("\nTRANSITION: sporadic excess eps(L,k)=N_k(L)-1-fan(k,L), rows L, cols k=L-j (j=0..6); 'rnd' = 2^j-1")
hdr = "L    " + "".join(f"k=L-{j:<2}" for j in range(0, 7)) + " | 2^j-1 for j=1..6"
print(hdr)
for L in range(8, 31):
    row = f"{L:<5}"
    for j in range(0, 7):
        k = L - j
        if k >= 1:
            e = allC[L][k] - 1 - fan(k, L)
            row += f"{e:<7}"
    print(row)
print("rand-model col j:  0     1     3     7    15    31    63")

# 1e. extinction curve summary: k*(L) = max k with N_k(L) >= 2
print("\nk*(L) = max{k: N_k(L) >= 2} (last nontrivial divisibility depth):")
print([(L, max([k for k in allC[L] if allC[L][k] >= 2])) for L in range(6, 31)])

print("\n" + "="*100)
print("PART 2: COUNT LEMMA at the shadow points (L_m, 2m): N_{2m}(L_m) = 1 + [m in {0,1,4}]")
print("="*100)
ok = True
for m in range(0, 16):
    Lm = ndig3(4 ** m)
    k = 2 * m
    # need L= Lm: our table only has k<=2L; k=2m could exceed 2*Lm? 2m <= 2*Lm always. and Lm<=30 => m<=23
    if Lm <= 30 and k >= 1:
        got = allC[Lm].get(k)
        want = 2 if m in (0, 1, 4) else 1
        flag = "OK " if got == want else "VIOLATION"
        if got != want: ok = False
        print(f"m={m:2d}  L_m={Lm:2d}  k=2m={k:2d}  N={got}  expected={want}  {flag}  (4^m clean={clean(4**m)})")
print("count lemma + no-shadow m=5..15:", "PASS" if ok else "FAIL")

print("\n" + "="*100)
print("PART 3: F2-RANK of the constraint matrix [3^i mod 2^k], i<L (columns = atoms, rows = bit levels)")
print("="*100)
def gf2_rank(vecs):
    basis = []
    for v in vecs:
        x = v
        for b in basis:
            x = min(x, x ^ b)
        if x: basis.append(x)
    return len(basis)

print("rank(L,k) for k=L-2..L+4 (defect from min(L,k)):")
print("L    " + "".join(f"k={L+d:<6}" for d in range(-2, 5)))
for L in [8, 12, 16, 20, 24, 28, 32, 36, 40]:
    row = f"{L:<5}"
    for d in range(-2, 5):
        k = L + d
        if 1 <= k <= 64:
            r = gf2_rank([pow(3, i, 1 << k) for i in range(L)])
            row += f"{r}({min(L,k)-r})  "
    print(row)
print("\nsaturated defects: for L>=k+4, rank = k - s(k); for k>=L+4, rank = L (full) unless column deps:")
sat = []
for k in range(3, 25):
    L = k + 4
    r = gf2_rank([pow(3, i, 1 << k) for i in range(L)])
    sat.append((k, r, k - r))
print("k: (rank, k-rank) with L=k+4 columns:", sat)
full = []
for k in range(3, 17):
    r = gf2_rank([pow(3, i, 1 << k) for i in range(1 << (k - 2))])
    full.append((k, r, k - r))
print("FULL-PERIOD rank (L = 2^(k-2) columns): (k, rank, k-rank):", full)

print("\n" + "="*100)
print("PART 4: DEGENERACY CLASSIFICATION (paid points = low-rank degeneracies)")
print("="*100)
# 4a. clean powers of 2
pows = [2**j for j in range(0, 121) if clean(2**j)]
print("clean powers of 2 up to 2^120:", pows)
# 4b. all clean w < 3^18 with v2(w) >= digits(w) - 1
hits = []
for L in range(1, 19):
    # enumerate clean words of length L via MITM? just brute force L<=18: 2^18 = 262144 words
    arr = np.zeros(1, dtype=np.uint64)
    for i in range(L):
        arr = np.concatenate([arr, arr + np.uint64(3 ** i)])
    for w in arr.tolist():
        if w > 0 and v2(w) >= L - 1:
            hits.append((w, L, v2(w), v2(w) - L, digits3(w)[::-1]))
hits.sort(key=lambda t: (-t[3], t[0]))
print("clean w with v2(w) - digits(w) >= -1 (up to 3^18), sorted by excess:")
for w, L, v, e, ds in hits[:40]:
    print(f"   w={w:8d} digits={L:2d} v2={v:2d} excess={e:+d}  ternary={''.join(map(str,ds))}")
print("   ... total:", len(hits))
champ = [t for t in hits if t[3] >= 0]
print("clean w with v2 >= digits (the DIAGONAL SIEVE SET), up to 3^18:",
      [(t[0], t[3]) for t in champ])
# 4c. weight-4 identity: 3^a+3^b+3^c+3^d = 2^j
q4 = []
for comb4 in itertools.combinations(range(0, 50), 4):
    s = sum(3 ** i for i in comb4)
    if s & (s - 1) == 0 and s > 0:
        q4.append((comb4, s))
print("weight-4 identities 3^a+3^b+3^c+3^d = 2^j (a,b,c,d<50):", q4)
q2 = []
for comb2 in itertools.combinations(range(0, 30), 2):
    s = 3**comb2[0] + 3**comb2[1]
    if s & (s - 1) == 0:
        q2.append((comb2, s))
print("weight-2 identities (a,b<30):", q2)
# 4d. LTE receipt
ok = all(v2(3 ** (2 * j) - 1) == 3 + v2(j) for j in range(1, 3000))
print("LTE receipt v2(3^(2j)-1) = 3 + v2(j) for j<3000:", ok)

print("\n" + "="*100)
print("PART 5: FOURIER TRANSFER at extinction points (L_m, 2m)")
print("="*100)
for m in range(6, 12):
    L = ndig3(4 ** m); k = 2 * m; M = 1 << k
    t = np.arange(M, dtype=np.uint64)
    prod = np.ones(M, dtype=np.complex128)
    p = 1
    for i in range(L):
        p = p * 3 % M
        ang = ((t * np.uint64(p)) & np.uint64(M - 1)).astype(np.float64) * (2 * np.pi / M)
        prod *= (1.0 + np.exp(1j * ang))
    N = prod.sum() / M
    mx = np.abs(prod[1:]).max()
    odd = np.abs(prod[1::2]).sum()  # level increment |Delta_k| (odd characters)
    print(f"m={m:2d} L_m={L:2d} k=2m={k:2d}: N={round(N.real,6)} (want 1)  max_t|Pi_t|={mx:.3g}"
          f"  2^L={2**L}  2^k/MAXratio={mx/2**k:.3g}  |Delta(odd sum)|/2^k={odd/M:.3g}")
print("done")

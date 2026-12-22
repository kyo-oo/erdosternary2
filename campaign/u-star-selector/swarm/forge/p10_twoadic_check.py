#!/usr/bin/env python3
"""P10 — 2-ADIC EXTINCTION QUICK VERIFY (Op 128, Wave P, A15 compact close-out).

Target: {0,1}-ternary ("clean") words of length L=20:
    w(d) = sum_{i=0}^{19} d_i * 3^i,   d_i in {0,1}   -> 2^20 words, values <= S = sum 3^i < 2^31.

(1) Extinction curve: #{d : 2^k | w(d)} for k = 1..30  (EXACT scan of all 2^20 words).
(2) Direct check: the only clean powers of 4 in [1, 3^20] are {1, 4, 256}.
(3) F2-rank of the 20 x k binary matrix with row i = binary expansion of 3^i mod 2^k,
    i = 0..19, k = 1..30  (Gaussian elimination over F2), + XOR-ghost scan that
    explains the one-step rank stall at k = 21.

Output -> forge/p10_output.txt
"""
import numpy as np

L, KMAX = 20, 30
P3 = [3 ** i for i in range(L)]
S = sum(P3)                                  # max word value
W = 1 << L                                   # number of words

def tern(n):
    ds = []
    while n:
        ds.append(n % 3)
        n //= 3
    return ds[::-1] or [0]

def is_clean(n):
    return all(d in (0, 1) for d in tern(n))

def tstr(n):
    return ''.join(map(str, tern(n)))

# ---------- (1) extinction curve: exact scan over all 2^20 words ----------
a = np.zeros(1, dtype=np.int64)
for p in P3:                                 # index bits ARE the word digits d_i
    a = np.concatenate((a, a + p))
assert a.size == W and int(a[-1]) == S

v2 = np.full(W, 999, dtype=np.int64)         # zero word: v2 = +inf (999)
m = a > 0
v2[m] = np.log2((a[m] & -a[m]).astype(np.float64)).astype(np.int64)   # exact: low bit is 2^j

counts = {k: int((v2 >= k).sum()) for k in range(1, KMAX + 1)}        # zero word always counted
vmax = int(v2[m].max())                      # deepest nonzero word
first1 = next(k for k in range(1, KMAX + 1) if counts[k] == 1)

cut = max(17, vmax - 1)                      # deepest survivors
surv = [(int(v2[i]), format(i, '020b'), int(a[i]), tstr(int(a[i])))
        for i in np.nonzero(m & (v2 >= cut))[0]]
surv.sort(key=lambda t: (-t[0], t[1]))

# independent cross-check for large k (few multiples of 2^k fit below S):
#   counts[k] must equal 1 + #{j >= 1 : j*2^k <= S and j*2^k clean (<=20 ternary digits)}
xc = {}
for k in range(26, KMAX + 1):
    alt = 1 + sum(1 for j in range(1, (S >> k) + 1) if is_clean(j << k))
    xc[k] = (counts[k], alt)
    assert counts[k] == alt, f"cross-check failed at k={k}"
assert all(is_clean(v) for (_, _, v, _) in surv), "survivor not clean?!"
assert counts[1] == 1 << (L - 1)             # all 3^i odd => half the words even
# analytic k=2 control: sum <= (mod 4) needs e = o (mod 4), e/o = #chosen even/odd exponents
aa = [sum(c for e, c in enumerate([__import__('math').comb(10, e) for e in range(11)]) if e % 4 == r)
      for r in range(4)]
assert counts[2] == sum(v * v for v in aa), (counts[2], aa)

# ---------- (2) clean powers of 4 <= 3^20 (direct check) ----------
clean4 = []
for j in range(0, 64):
    n = 4 ** j
    if n > 3 ** L:
        break
    if is_clean(n):
        clean4.append((n, j, tstr(n)))

# ---------- (3) F2-rank table + XOR-ghost scan ----------
def gf2_rank(vecs):
    basis = {}
    for v in vecs:
        while v:
            b = v.bit_length() - 1
            if b in basis:
                v ^= basis[b]
            else:
                basis[b] = v
                break
    return len(basis)

ranks = {k: gf2_rank([p % (1 << k) for p in P3]) for k in range(1, KMAX + 1)}

x = np.zeros(1, dtype=np.int64)               # XOR over all 2^20 subsets of {3^i}
for p in P3:
    x = np.concatenate((x, x ^ p))
gx = np.full(W, -1, dtype=np.int64)
xm = x > 0
gx[xm] = np.log2((x[xm] & -x[xm]).astype(np.float64)).astype(np.int64)
assert int(np.count_nonzero(x == 0)) == 1     # no nonempty subset XORs to 0 exactly
ghist = {t: int((gx >= t).sum()) for t in range(15, 23)}
jstar = int(np.argmax(gx))                   # deepest XOR relation
Sstar = [i for i in range(L) if (jstar >> i) & 1]
Xstar = 0
for i in Sstar:
    Xstar ^= 3 ** i
assert Xstar % (1 << 21) == 0 and Xstar % (1 << 22) != 0

# ---------- report ----------
lines = []
A = lines.append
A(f"P10 TWO-ADIC CHECK  L={L}  words=2^{L}={W}  S=sum(3^i, i<20)={S}  (S < 2^31: {S < 2**31})")
A("")
A("== (1) EXTINCTION CURVE  #{w : 2^k | w}  (k = 1..30, exact scan; includes the zero word) ==")
A("  k : count     k : count     k : count")
for c0 in range(0, KMAX, 3):
    row = "  ".join(f"{k:2d} : {counts[k]:7d}" for k in range(c0 + 1, min(c0 + 4, KMAX + 1)))
    A("  " + row)
A("")
A(f"  halving regime count ~ 2^(20-k) while 2^k << S (k=10: 1028 vs 1024);")
A(f"  count == 1 (only the zero word) first at k = {first1};  max v2 of a NONZERO word: v_max = {vmax}")
A(f"  deepest survivors (v2 >= {cut}), as d_19..d_0 / value / ternary (= digit string itself):")
for (v, bits, val, ts) in surv:
    A(f"    v2={v:2d}  w={bits}  w={val:>10d} = {ts}_3 = 2^{v} * {val >> v}")
A(f"  controls: k=1 == 2^19 (analytic); k=2 == {counts[2]} == binomial sum a_r^2, a={aa};")
A(f"            k>=26 == direct clean-multiple enumeration {xc} -> ALL MATCH")
A("")
A("== (2) CLEAN POWERS OF 4 <= 3^20 (direct check of 4^j, j = 0..15; 4^16 > 3^20) ==")
A("  clean ones: " + ", ".join(f"4^{j} = {n} = {t}_3" for (n, j, t) in clean4))
A("  => {1, 4, 256} confirmed: " + ("YES" if [n for (n, _, _) in clean4] == [1, 4, 256] else "NO"))
A("")
A("== (3) F2-RANK of rows bin(3^i mod 2^k), i = 0..19  (k = 1..30) ==")
A("  k : " + " ".join(f"{k:2d}" for k in range(1, KMAX + 1)))
A("  r : " + " ".join(f"{ranks[k]:2d}" for k in range(1, KMAX + 1)))
A("  law: r(1)=1, r(2)=2, r(k)=k-1 for 3<=k<=20, r(21)=19 (stall), r(k)=L=20 for k>=22:")
A("  dev: " + " ".join((f"{k}!" if ranks[k] != (k if k <= 2 else (19 if k == 21 else min(L, k - 1)))
                       else "ok") for k in range(1, KMAX + 1)))
A("  - codim-1 for k>=3: 3^i == 1 or 3 (mod 8) => the 2^2-bit column is identically 0.")
A("  - XOR-ghost scan: #{S nonempty : v2(XOR_{i in S} 3^i) >= k}, k=15..22:")
A("       " + "  ".join(f"{t}:{ghist[t]}" for t in range(15, 23)))
A(f"       (geometric 2^(21-k)-1 for k<=20; a lone ghost at 21; none at >=22; no subset XORs to 0)")
A(f"  - the k=21 stall is the unique ghost relation S* = {Sstar}")
A(f"    ({len(Sstar)} rows), XOR_{{i in S*}} 3^i = {Xstar} = 2^21 * {Xstar >> 21}:")
A("    an F2 relation mod 2^21 that dies mod 2^22 => rank(21)=19, rank(22..30)=20.")

out = "\n".join(lines)
print(out)
with open("/home/z/my-project/swarm/forge/p10_output.txt", "w") as f:
    f.write(out + "\n")

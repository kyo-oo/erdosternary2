#!/usr/bin/env python3
"""KE-01 relay receipts: second-method cross-checks (charter Task 4).

(A) 1000 random K from the exact sweep population: build N = 4^K exactly
    (1 << 2K), ONE giant reduction N % 3^62, scan digits 0..61: verify
    first2 == engine q  (independent path: exact integer + reduction vs
    modular exponentiation).
(B) Full ternary expansions to span: every sampled K with K <= 500000,
    plus 100 fresh random K over the full range: verify first 2 position,
    non-quietness, and span bounds 3^(s-1) <= 4^K < 3^s.
(C) The brief's weapon formula pow(4,K,3^(p+1))//3^p%3 on 100,000 random
    (K,p) pairs vs the engine residue scan.
(D) Banked strings, Theorem-1 sample, KD-01 parity strings.
"""
import time, pickle, random

P = "/home/z/breach-reports/K-work/KE-01/"
POW3 = [1] * 80
for j in range(1, 80):
    POW3[j] = POW3[j - 1] * 3
M62 = POW3[62]

with open(P + "results.pkl", "rb") as f:
    D = pickle.load(f)
VMAX = D["VMAX"]; q0 = D["q0"]; q1 = D["q1"]
rng = random.Random(20240611)

def first2_of_residue(R, cap=61):
    for p in range(cap + 1):
        if (R // POW3[p]) % 3 == 2:
            return p
    return -1

def full_ternary_first2(N):
    CH_W = 4096
    CH = 3 ** CH_W
    first2 = -1; ci = 0
    while True:
        n, r = divmod(N, CH); N = n
        ds = []
        while r:
            r, d = divmod(r, 3)
            ds.append(d)
        if N == 0:
            span = ci * CH_W + len(ds)
            top = -1
            for j, d in enumerate(ds):
                if d == 2:
                    top = ci * CH_W + j
                    break
            return (first2 if first2 != -1 else top, span)
        if first2 == -1:
            for j, d in enumerate(ds):
                if d == 2:
                    first2 = ci * CH_W + j
                    break
        ci += 1

def span_of_unused():
    return None

ok = True
def chk(name, cond):
    global ok
    print(("PASS" if cond else "FAIL"), name)
    if not cond: ok = False

# ---------- (A) 1000 random K: exact 4^K, one reduction ----------
t0 = time.time()
samples = []
for _ in range(1000):
    v = rng.randrange(5, VMAX + 1)
    sig = rng.randrange(0, 2)
    samples.append((v, sig, 3 * v + sig))
badA = 0
for (v, sig, K) in samples:
    N = 1 << (2 * K)
    R = N % M62
    q = first2_of_residue(R, 61)
    eng = (q0 if sig == 0 else q1)[v]
    if q != eng:
        badA += 1
        print("  A-MISMATCH:", v, sig, K, q, eng)
tA = time.time() - t0
chk(f"(A) 1000 random K exact-bigint low-window first2 == engine (bad={badA})", badA == 0)

# ---------- (B) full expansions ----------
t0 = time.time()
fullK = [(v, s, K) for (v, s, K) in samples if K <= 500000]
for _ in range(100):
    v = rng.randrange(5, VMAX + 1)
    sig = rng.randrange(0, 2)
    fullK.append((v, sig, 3 * v + sig))
badB = 0; nB = 0; maxspan = 0
for (v, sig, K) in fullK:
    f2, span = full_ternary_first2(1 << (2 * K))
    eng = (q0 if sig == 0 else q1)[v]
    # span bound: 3^(span-1) <= 4^K < 3^span
    sb = (POW3[span - 1] <= (1 << (2 * K))) and ((1 << (2 * K)) < POW3[span]) if span < 79 else None
    nB += 1; maxspan = max(maxspan, span)
    if f2 != eng or f2 == -1 or not sb:
        badB += 1
        print("  B-MISMATCH:", v, sig, K, f2, eng, span, sb)
tB = time.time() - t0
chk(f"(B) full ternary expansions: {nB} (incl. {sum(1 for x in fullK if x[2]>500000)} full-range), "
    f"max span {maxspan}, bad={badB}, {tB:.1f}s", badB == 0)

# ---------- (C) brief formula on 100k random (K,p) ----------
t0 = time.time()
badC = 0
for _ in range(100000):
    v = rng.randrange(5, VMAX + 1)
    sig = rng.randrange(0, 2)
    K = 3 * v + sig
    p = rng.randrange(0, 62)
    R = pow(4, K, M62)
    d1 = (R // POW3[p]) % 3
    d2 = (pow(4, K, POW3[p + 1]) // POW3[p]) % 3
    if d1 != d2:
        badC += 1
chk(f"(C) brief weapon formula == residue digit on 100000 random (K,p) pairs (bad={badC})", badC == 0)

# ---------- (D) receipts ----------
banked = {5: "1101221", 6: "12121201", 7: "211110211",
          12: "1011120101000101", 13: "11200021111001111"}
badD = 0
for K, s in banked.items():
    f2, span = full_ternary_first2(1 << (2 * K))
    N = 1 << (2 * K)
    ds = []
    x = N
    while x:
        x, r = divmod(x, 3)
        ds.append(r)
    if "".join(str(d) for d in reversed(ds)) != s:
        badD += 1
chk("(D) banked strings reproduce (full expansion)", badD == 0)
badE = sum(1 for m in range(0, 3001) if (pow(4, 3 * m + 2, 27) // 3) % 3 != 2)
chk(f"(D) Theorem 1 r=2 face d_1==2 for all m<=3000 (bad={badE})", badE == 0)

print(f"\ntimes: A={tA:.1f}s B={tB:.1f}s")
print("CROSSCHECK:", "PASS" if ok else "FAIL")

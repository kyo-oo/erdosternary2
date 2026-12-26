#!/usr/bin/env python3
# KG-02 ATTACKS 3+4: zero-tail sparsity census + deepest-kill growth (MISMATCH-B follow-up).
# Model (pre-registered BEFORE the scan, from the exact class-level law P(survive level t)=(2/3)^t):
#   for M face samples, q_max satisfies  P(q >= j) = 1-(1-(2/3)^(j-2))^M,
#   E[q_max] ~ 2 + log_{3/2}(M/ln2) + gamma/ln(3/2),  sd ~ pi/(sqrt(6) ln(3/2)) ~ 3.15.
# Scan: all m in [0,150000) both faces (300,000 faces; extends KE-07's 100k wall by 50%),
# window [100000,150000) = 100,000 FRESH faces for the extrapolation test.
from math import log, exp, pi, sqrt
import time
LOG = open('/home/z/breach-reports/K-work/KG-02/kg02_t3_growth.log', 'w', buffering=1)
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n')

GAMMA = 0.5772156649015329
LN32 = log(1.5)

def predict(M):
    med = 2 + log(M/0.6931471805599453)/LN32
    mean = 2 + log(M)/LN32 + GAMMA/LN32
    return med, mean
def p_ge(M, j):
    p = (2.0/3.0)**(j-2)
    return 1 - (1-p)**M

t0 = time.time()
P("=== KG-02 ATTACK 4: deepest-kill growth (pre-registered predictions first) ===")
P("\n--- S0: PRE-REGISTERED model predictions (pure constants, printed before any scan) ---")
P("exact class-level input law: P(face class survives level t) = 2^t/3^t = (2/3)^t  "
  "=> P(first2 >= j) = (2/3)^(j-2), j >= 2 (digits 0,1 forced).")
for M, tag in [(10**5, "window [100k,150k), 1e5 faces"),
               (3*10**5, "cumulative [0,150k), 3e5 faces"),
               (6*10**5, "cumulative [0,300k), 6e5 faces")]:
    med, mean = predict(M)
    P(f"M={M:>8} ({tag}): median q_max ~ {med:.1f}, E[q_max] ~ {mean:.1f}, "
      f"P(q_max >= 40) = {p_ge(M,40)*100:.1f}%")
P(f"M needed for median q_max = 40: M = ln2/(2/3)^38 = {0.6931471805599453/((2/3)**38):,.0f} faces "
  f"(~ m to {0.6931471805599453/((2/3)**38)/2:,.0f}). "
  "=> charter's 'q=40 at M~300k' is a ~11% tail event there, NOT the central extrapolation.")
P(f"Gumbel sd in digit units: {pi/sqrt(6)/LN32:.2f}.")

# ---- S1: re-verify KE-07 MISMATCH-B records ------------------------------------------------
P("\n--- S1: re-verification of KE-07/KD-01 record points ---")
records = [(4243, 0, 27), (15541, 0, 27), (11316, 1, 23), (17590, 1, 23),
           (26523, 1, 28), (41661, 1, 36), (49962, 1, 29), (53539, 0, 32), (53977, 0, 31)]
def first2_K(K, cap=70):
    for p in range(0, cap+1):
        if pow(4, K, 3**(p+1)) // 3**p % 3 == 2: return p
    return None
for (m, sigma, q) in records:
    qv = first2_K(3*m+sigma)
    assert qv == q, (m, sigma, qv, q)
P(f"{len(records)}/record points re-verified exactly: "
  f"q(4243,s0)=27, q(15541,s0)=27, q(11316,s1)=23, q(17590,s1)=23, q(26523,s1)=28, "
  f"q(41661,s1)=36, q(49962,s1)=29, q(53539,s0)=32, q(53977,s0)=31. All match KE-07.")

# ---- S2: full scan m in [0,150000) both faces ------------------------------------------------
P("\n--- S2: full scan m in [0,150000), both faces (incremental 64x mod 3^71, early exit, cap 70) ---")
MOD = 3**71
CAP = 70
qs = {}          # (m, sigma) -> first2 or None (None = quiet, escalated big-int)
def scan_range(mlo, mhi, sigma, store):
    x = pow(4, 3*mlo + sigma, MOD)
    for m in range(mlo, mhi):
        y = x; p = 0
        while p <= CAP:
            y, d = divmod(y, 3)
            if d == 2: break
            p += 1
        if p > CAP:
            # escalate: exact big-int
            X = 4**(3*m+sigma)
            ok = True
            while X:
                if X % 3 == 2: ok = False; break
                X //= 3
            store[(m, sigma)] = None if ok else 'ERR'
        else:
            store[(m, sigma)] = p
        x = x*64 % MOD
scan_range(0, 150000, 0, qs)
scan_range(0, 150000, 1, qs)
P(f"scan done: {len(qs)} faces; escalations beyond cap 70: "
  f"{[k for k,v in qs.items() if v is None or v=='ERR']}")
quiet_pts = sorted(k for k, v in qs.items() if v is None)
P(f"quiet faces in [0,150000) both faces: {quiet_pts} (expect {(0,0),(0,1),(1,1)})")
assert quiet_pts == [(0,0),(0,1),(1,1)]
assert all(v != 'ERR' for v in qs.values())

# histogram
H = [0]*73          # H[j] = #{faces with first2 >= j}
vals = [v for v in qs.values() if v is not None]
for v in vals: H[v] += 1
for j in range(71, -1, -1): H[j] += H[j+1]
M_tot = 300000
P(f"\nH(j) = #faces(m<150k, both) with first2 >= j, vs model 3e5*(2/3)^(j-2):")
for j in range(2, 41, 2):
    model = M_tot*(2/3)**(j-2)
    P(f"  j={j:2d}: H = {H[j]:8d}   model = {model:10.1f}   ratio = {H[j]/model if model else float('inf'):.3f}")

# ---- S3: window [100k,150k) — the fresh-sample extrapolation test -----------------------------
P("\n--- S3: window [100000,150000): fresh 1e5 faces ---")
wv = [qs[(m,s)] for m in range(100000, 150000) for s in (0,1) if qs[(m,s)] is not None]
wmax = max(wv); warg = [(m,s) for m in range(100000,150000) for s in (0,1) if qs[(m,s)] == wmax]
w30 = [(m,s,qs[(m,s)]) for m in range(100000,150000) for s in (0,1)
       if qs[(m,s)] is not None and qs[(m,s)] >= 30]
med, mean = predict(10**5)
P(f"window faces with q >= 30: {w30}")
P(f"window max = {wmax} at {warg}; pre-registered: median ~ {med:.1f}, E ~ {mean:.1f}, "
  f"P(>= {wmax}) was {p_ge(10**5, wmax)*100:.1f}%")
P(f"P(window max >= 36) was {p_ge(10**5,36)*100:.1f}%; P(>= 40) was {p_ge(10**5,40)*100:.1f}%")

# ---- S4: cumulative curve + fit ----------------------------------------------------------------
P("\n--- S4: cumulative q_max(M) vs the log_{3/2} model ---")
P("  m_max  M_eff(faces)  q_max  model-median  model-mean  attainers (m,sigma,q)")
rows = []
for mmax in range(10000, 150001, 10000):
    sub = [(m,s,qs[(m,s)]) for m in range(0, mmax) for s in (0,1) if qs[(m,s)] is not None]
    qm = max(q for _,_,q in sub)
    att = [(m,s,q) for m,s,q in sub if q == qm and m > mmax-12000][:6]
    med, mean = predict(2*mmax)
    rows.append((mmax, 2*mmax, qm, med, mean))
    P(f"  {mmax:6d}  {2*mmax:12,d}  {qm:5d}  {med:12.1f}  {mean:9.1f}   {att}")
# slope fit q_max vs log_{3/2}(M_eff) (EVIDENCE, floats)
import statistics
xs = [log(r[1])/LN32 for r in rows]; ys = [r[2] for r in rows]
slopen = sum((x-statistics.mean(xs))*(y-statistics.mean(ys)) for x,y in zip(xs,ys))/sum((x-statistics.mean(xs))**2 for x in xs)
P(f"OLS slope of q_max on log_1.5(M_eff) = {slopen:.3f} (model: 1); intercept = "
  f"{statistics.mean(ys)-slopen*statistics.mean(xs):.2f} (model ~ 2 + 1.43 = 3.4 mean / 2 median).")
cum_max = max(r[2] for r in rows)
P(f"cumulative [0,150k): q_max = {cum_max}")
P(f"adjudication of 'q_max = 40 at M ~ 300k': at M_eff = 6e5 model gives E ~ {predict(6*10**5)[1]:.1f}, "
  f"P(>=40) = {p_ge(6*10**5,40)*100:.1f}%. Central prediction {predict(6*10**5)[1]:.0f}-"
  f"{predict(6*10**5)[1]+3:.0f}; 40 is NOT the central extrapolation (it is a ~1-in-9 event).")

# ---- S5: ATTACK 3 zero-tail census (integer sparsity / decorrelation) --------------------------
P("\n--- S5 (ATTACK 3): zero-tail census — do integer (eventually-zero-trit) classes survive")
P("    at the generic class rate 2/3 per level?  #{m < 3^s surviving level s+k} vs 2^s (2/3)^k")
Smax = 11
MODZ = 3**((Smax+6)+2)
def census(sigma):
    x = pow(4, sigma, MODZ)
    qd = []
    for m in range(3**Smax):
        y = x; p = 0
        while p < Smax+8:
            y, d = divmod(y, 3)
            if d == 2: break
            p += 1
        qd.append(p if p < Smax+8 else Smax+8)
        x = x*64 % MODZ
    return qd
for sigma in (0, 1):
    qd = census(sigma)
    P(f" sigma={sigma}:")
    for s in range(5, Smax+1):
        sub = qd[:3**s]
        row = []
        for k in range(0, 7):
            t = s + k
            c = sum(1 for v in sub if v >= t+2)
            row.append((c, 2**s*(2/3)**k))
        P(f"  s={s:2d}: counts vs model 2^s(2/3)^k, k=0..6: " +
           "  ".join(f"k={k}: {c} vs {m:.1f}" for k,(c,m) in enumerate(row)))
        assert row[0][0] == 2**s, "k=0 must be exactly N_s = 2^s"
P("  (k=0 exact by the tree law; k>=1 measures the ZERO-TAIL survival rate. Generic decorrelation")
P("   => ratio ~ 1 at every k; a systematic deviation would be the tree view's missing leverage.)")
P(f"\nALL ATTACK-3/4 RUNS DONE. total {time.time()-t0:.1f}s")

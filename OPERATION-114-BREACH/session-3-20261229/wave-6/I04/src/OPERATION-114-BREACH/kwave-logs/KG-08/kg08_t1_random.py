# KG-08 TASK 1: THE RANDOM WALL — 10^5 uniform samples m in [10^5, 10^6], first2(4^m);
# extreme-value model check; 4-sigma anomaly hunt (first2 >= 40).
import sys, time, json, pickle, math
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-08")
from kg08_lib import *

LO, HI = 10 ** 5, 10 ** 6
NS = 10 ** 5
rng = random.Random(114)  # seeded, reproducible
t0 = time.time()

samples = [rng.randrange(LO, HI) for _ in range(NS)]
F = {}
maxv, argm = 0, None
hist = {}
top = []
anomalies = []
for m in samples:
    f = first2_pow(m, cap=250)
    F[m] = f
    hist[f] = hist.get(f, 0) + 1
    if f > maxv:
        maxv, argm = f, m
    if f >= 40:
        anomalies.append((m, f))
top = sorted(((f, m) for m, f in F.items()), reverse=True)[:20]
print(f"[T1] {NS} samples in [{LO},{HI}), pow engine cap 250: {time.time()-t0:.1f}s")
print(f"[T1] sample MAX first2 = {maxv} at m = {argm}")
print(f"[T1] top-20 (first2, m): {top}")
print(f"[T1] ANOMALIES first2>=40: {anomalies} (none expected: model prob ~1.3%)")

# cross-check top records with engine C (mulmod sweep on a window) + bigint escalation for small
for f, m in top[:10]:
    fw = first2_sweep(m, m + 1, cap=60)[0]
    assert fw == f, ("top-record cross fail", m, f, fw)
print("[T1] top-10 records cross-checked vs mulmod engine: OK")
for f, m in top[:3]:
    if m <= 2000:
        assert first2_bigint(4 ** m) == f
print("[T1] bigint escalation where applicable: OK")

# ---------- exact model (iid geometric; P(first2 >= p) = (2/3)^(p-1)) ----------
# E[max] = sum_{p>=1} P(max >= p); P(max >= p) = 1 - (1-(2/3)^(p-1))^N  (exact integers via Fraction)
from fractions import Fraction
def pmax_ge(p, N):
    q = Fraction(2, 3) ** (p - 1)
    return 1 - (1 - q) ** N
Emax = 0.0
p = 1
while True:
    pv = float(pmax_ge(p, NS))
    if pv < 1e-17 and p > 40:
        break
    Emax += pv
    p += 1
print(f"[T1] model E[max] over {NS} iid draws = {Emax:.2f} (charter estimate ~28.6; 1+log_1.5(N) = {1+math.log(NS)/math.log(1.5):.2f})")
# P(max >= 40) exactly
p40 = float(1 - (1 - Fraction(2, 3) ** 39) ** NS)
print(f"[T1] model P(max >= 40) = {p40:.4f}  (the 4-sigma-style anomaly threshold)")
# Gumbel-ish sigma for the max (discrete geom): 1/ln(3/2) * pi/sqrt(6)
sig = math.pi / math.sqrt(6) / math.log(1.5)
print(f"[T1] Gumbel sigma = {sig:.2f}; observed {maxv} => z = {(maxv - Emax)/sig:+.2f}")

# ---------- census subrange [10^5, 10^6) from the full sweep (exhaustive comparison) ----------
with open("kg08_spine_F.pkl", "rb") as fh:
    Fall = pickle.load(fh)
sub = [(Fall[m], m) for m in range(LO, HI) if Fall[m] < 10 ** 9]
cmax, carg = max(sub)
cargall = [m for m in range(LO, HI) if Fall[m] == cmax]
print(f"[T1] CENSUS (exhaustive) over [{LO},{HI}): max first2 = {cmax} at {cargall[:5]}")
NE = HI - LO
EmaxC = 0.0
p = 1
while True:
    pv = float(pmax_ge(p, NE))
    if pv < 1e-17 and p > 45:
        break
    EmaxC += pv
    p += 1
print(f"[T1] model E[max] over {NE} values = {EmaxC:.2f}; observed {cmax} => z = {(cmax-EmaxC)/sig:+.2f}")
# quiet set in subrange
print("[T1] quiet 4^m in subrange:", [m for m in range(LO, HI) if Fall[m] >= 10 ** 9], "(expect none)")

# ---------- distribution receipt ----------
# empirical vs model threshold counts
print("[T1] threshold counts (sample vs model N*(2/3)^(p-1)):")
for p in (10, 15, 20, 25, 28, 30, 32):
    obs = sum(1 for f in F.values() if f >= p)
    mod = NS * (2 / 3) ** (p - 1)
    print(f"     first2>={p}: observed {obs}   model {mod:.2f}")
json.dump({"sample_max": maxv, "argmax": argm, "top20": top, "anomalies": anomalies,
           "E_max_model": Emax, "P_max_ge40": p40, "gumbel_sigma": sig,
           "census_sub_max": cmax, "census_sub_argmax": cargall[:5], "E_max_census_model": EmaxC,
           "hist": {str(k): v for k, v in sorted(hist.items())}},
          open("kg08_t1_random.json", "w"), indent=1)
print("TOTAL TIME", time.time() - t0)
print("TASK 1 COMPLETE")

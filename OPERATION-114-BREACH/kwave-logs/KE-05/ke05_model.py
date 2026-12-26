#!/usr/bin/env python3
"""KE-05 spacing-model update (KA-11 N_eps(d) refit with the extended census).
Model (KA-11 3.4, EVIDENCE/heuristic): new non-quiet primitives of class eps
arrive in band d = [3^d, 3^(d+1)) with intensity
    N_eps(d) = C_eps * (8/9)^d        (raw: C = 1/3 both classes).
Data after KE-05: F0 zero-region extended (3^26 -> 3^30), F1 zero-region
extended (3^27 -> 3^30).  Fits: raw, MLE, Bayesian (flat prior -> Gamma);
next-find predictions; the all-four-final posterior; wedge exposure note."""
import math, json, sys

L3 = math.log(3.0)
def log3(x):
    return math.log(x) / L3

CORES = {"F0": [562, 7489, 61933], "F1": [871070230939]}
DEPTH = {562: log3(562), 7489: log3(7489), 61933: log3(61933),
         871070230939: log3(871070230939)}
BAND = {c: int(math.floor(d)) for c, d in DEPTH.items()}
r89 = 8.0 / 9.0

def exposure(dmax):
    """sum_{d=0}^{dmax} (8/9)^d  (bands 0..dmax = naturals < 3^(dmax+1))."""
    return 9.0 * (1.0 - r89 ** (dmax + 1))

def tail(dmin):
    """sum_{d=dmin}^{infty} (8/9)^d."""
    return 9.0 * r89 ** dmin

def fit(k, dmax, label):
    """k observed primitives, census complete through band dmax."""
    E = exposure(dmax)
    Cmle = k / E
    T = tail(dmax + 1)
    # Bayesian: flat prior on C -> Gamma(k+1, rate E); P(0 future) = (E/(E+T))^(k+1)
    Pbay = (E / (E + T)) ** (k + 1)
    Pmle = math.exp(-Cmle * T)
    return {"label": label, "k": k, "E": E, "C_mle": Cmle, "T_future": T,
            "exp_future_mle": Cmle * T, "P_done_mle": Pmle, "P_done_bayes": Pbay}

print("=" * 72)
print("KA-11 N_eps(d) model refit — KE-05 extended census (all floats labeled EVIDENCE)")
print("=" * 72)
for c in (562, 7489, 61933, 871070230939):
    print(f"core {c}: log_3 = {DEPTH[c]:.4f} (band {BAND[c]}), "
          f"log_10 = {DEPTH[c]*math.log10(3):.4f}")
print("F0 log-gaps (log_3): %.3f, %.3f (shrinking); cross-class gap %.3f" % (
    DEPTH[7489]-DEPTH[562], DEPTH[61933]-DEPTH[7489], DEPTH[871070230939]-DEPTH[61933]))

print("\n--- reproduction of KA-11's window (validation) ---")
f0_old = fit(3, 25, "F0 old (zero to 3^26)")
f1_old = fit(1, 26, "F1 old (zero to 3^27)")
print(f"F0: E={f0_old['E']:.4f} raw-exp={f0_old['E']/3:.4f} obs=3 (raw overpredicts 1.94x)")
print(f"F1: E={f1_old['E']:.4f} raw-exp={f1_old['E']/3:.4f} obs=1 (raw overpredicts 2.56x)")
print(f"KA-11 raw future beyond 3^27/3^26: {tail(27)/3 + tail(26)/3:.4f} "
      f"(theirs 0.22); P(all final, raw point est) = "
      f"{math.exp(-(tail(27)+tail(26))/3):.4f} (theirs ~0.80)")

print("\n--- KE-05 refit: zero-regions extended to 3^30 (bands 0..29) ---")
f0 = fit(3, 29, "F0 (census to 3^30)")
f1 = fit(1, 29, "F1 (census to 3^30)")
for f in (f0, f1):
    print(f"{f['label']}: k={f['k']} E={f['E']:.4f} C_MLE={f['C_mle']:.5f} "
          f"(raw 1/3={1/3:.5f})")
print(f"expected NEW primitives in the newly-cleared zero regions, raw model:")
print(f"  F0 (3^26,3^30]: {(exposure(29)-exposure(25))/3:.5f} (observed 0, "
      f"P(0)={math.exp(-(exposure(29)-exposure(25))/3):.4f})")
print(f"  F1 (3^27,3^30]: {(exposure(29)-exposure(26))/3:.5f} (observed 0, "
      f"P(0)={math.exp(-(exposure(29)-exposure(26))/3):.4f})")

print("\n--- the all-four-cores-are-final posterior ---")
for name, pf in (("raw C=1/3 both", math.exp(-(1/3)*(f0['T_future']+f1['T_future']))),
                 ("MLE point", f0['P_done_mle']*f1['P_done_mle']),
                 ("Bayes flat prior", f0['P_done_bayes']*f1['P_done_bayes'])):
    print(f"  {name:18s}: P(no further primitive ever) = {pf:.4f}")
print(f"  KA-11 (pre-extension): 0.80-0.83  ->  KE-05: "
      f"{f0['P_done_bayes']*f1['P_done_bayes']:.4f} (Bayes) / "
      f"{f0['P_done_mle']*f1['P_done_mle']:.4f} (MLE)")

print("\n--- next-find predictions (conditional on one more existing) ---")
d0 = 30
med = d0 + math.log(2.0) / math.log(9.0 / 8.0)
print(f"  median extra depth ln2/ln(9/8) = {math.log(2)/math.log(9/8):.3f} bands")
print(f"  F1 median scale ~ 3^{med:.2f} = 10^{med*math.log10(3):.2f} "
      f"(KA-11: 3^33 from 3^27)")
for lo, hi in ((30, 31), (30, 33), (33, 36), (36, 41), (41, 45)):
    p = 1 - math.exp(-(tail(lo) - tail(hi + 1)))
    print(f"  P(next F1 find in (3^{lo}, 3^{hi}]) = {p:.4f} (raw 1/3: "
          f"{p/1:.4f})" if False else
          f"  P(next find in (3^{lo}, 3^{hi}]) = {1-math.exp(-2*(tail(lo)-tail(hi+1))/3):.4f} raw / "
          f"{1-math.exp(-(f0['C_mle']+f1['C_mle'])*(tail(lo)-tail(hi+1))):.4f} MLE")
print(f"  P(next F1 find beyond 3^44 ~ 10^21 | any) = "
      f"{r89**14:.3f} (KA-11: 13% conditional, 3% unconditional)")

print("\n--- ladder/power-4 guard receipts (model-independent, see census) ---")
w = 0
res = []
for w in range(0, 48):
    n = 2 ** w
    f0m = all((n ** 3 // 3 ** p) % 3 <= 1 for p in range(3 * w + 1))
    f1m = all((4 * n ** 3 // 3 ** p) % 3 <= 1 for p in range(3 * w + 3))
    if f0m or f1m:
        res.append((w, n, f0m, f1m))
print(f"  2^w (w<=47, i.e. < 3^30) that are members: {res}  "
      f"(expect F0:{{1}}, F1:{{1,4}}; NO non-quiet power of 2)")
print("\n--- wedge note (diagonal region beyond 3^30) ---")
try:
    mass = {}
    for fam in ("F0", "F1"):
        for line in open(f"/home/z/breach-reports/K-work/KA-12/sweep_{fam}.jsonl"):
            rec = json.loads(line)
            mass[(fam, rec["q"])] = rec["lev_q2"] * (0.5 ** rec["q"])
    for fam in ("F0", "F1"):
        tot = sum(mass[(fam, q)] for q in range(2, 25) if (fam, q) in mass)
        for d in (31, 34, 38, 41):
            cov = sum(mass[(fam, q)] for q in range(max(2, d - 12), 25)
                      if (fam, q) in mass)
            print(f"  {fam}: wedge fraction of band {d} mass (q>=d-12 proxy): "
                  f"{cov/tot:.4f}")
except FileNotFoundError:
    print("  (sweep files not found)")
print("DONE")

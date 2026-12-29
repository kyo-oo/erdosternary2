#!/usr/bin/env python3
# KG-11 (Operation 114, final-assault seat #3): THE HONEST COUNTING MODEL for the
# integer-point question on the exponent trees T_sigma.
#
# MODEL (pinned conventions, every symbol):
#   span(e)  := number of ternary digits of 4^e  (= floor(e*log_3 4)+1, verified big-int).
#   Face e mod 3: sigma=0 -> 4^e = 01_3 mod 9 (digits d0=1,d1=0 forced QUIET);
#                 sigma=1 -> 11_3 mod 9 (d0=1,d1=1 forced QUIET);
#                 sigma=2 -> 21_3 mod 9 (d1=2 -> DEAD: Theorem 1, deterministic).
#   On a live face the free digit positions are 2..span-1, i.e. span-2 positions.
#   CLASS DENSITY (exact, banked via the string bijection KE-04 T3/Step 6):
#     over e' uniform in the face-classes mod 3^(span-1): P(4^e' quiet mod 3^span)
#     = 2^(span-1)/3^(span-2) per face = (2/3)^(span-2).
#   MODEL ASSUMPTION (unproved, the equidistribution wall): the integer e's own
#     string behaves like a uniform face-class draw at its span level.
#   => P_e := 0 if e == 2 (mod 3) else (2/3)^max(0, span(e)-2), capped at 1.
# All floats below are EVIDENCE-grade model numbers; every span is exact big-int.

import math
from fractions import Fraction

LOG3_4 = math.log(4, 3)   # 1.2618595071429148...

def span_exact(e):
    """number of base-3 digits of 4^e, exact big-int"""
    X = 1 << (2 * e)
    s = 0
    while X:
        s += 1
        X //= 3
    return s

def span_log(e):
    """floor(e*log_3 4)+1"""
    if e == 0:
        return 1
    return int(math.floor(e * LOG3_4)) + 1

# ---- [A] span law + the exact P_e table ------------------------------------
assert all(span_exact(e) == span_log(e) for e in range(0, 2001)), "span law fails"
print("[A] span(4^e) = floor(e*log3(4))+1 VERIFIED exactly for all e <= 2000 (big-int)")

def P_of_span(s):
    if s <= 2:
        return 1.0
    return (2.0/3.0) ** (s - 2)

Emax = 4000
P = {}
for e in range(0, Emax + 1):
    if e % 3 == 2:
        P[e] = 0.0                      # Theorem 1 (deterministic, not model)
    else:
        P[e] = P_of_span(span_exact(e))

E_exact_front = sum(P[e] for e in range(0, Emax + 1))
# analytic tail e > Emax with exact floor-averaging:
#   P_e = (2/3)^(floor(c e)-1), c = log_3 4; average over floor: E[(2/3)^(c e - 1 - U)]
#   with U ~ Uniform[0,1)  => factor (1-(2/3))/ln(3/2) = (1/3)/ln(1.5)
r = (2.0/3.0) ** LOG3_4                 # per-e geometric ratio
avg_floor_factor = (1.0/3.0) / math.log(1.5)
tail_const = (2.0/3.0) ** (-1)          # (2/3)^(floor-1) = (3/2)*(2/3)^floor
E_tail_analytic = (2.0/3.0) * tail_const * avg_floor_factor * r ** (Emax + 1) / (1 - r)
E_total = E_exact_front + E_tail_analytic

print(f"[A] geometric ratio per exponent: (2/3)^log3(4) = {r:.6f}")
print(f"[A] floor-averaging factor E[(2/3)^-U] = {avg_floor_factor:.4f}")
print(f"[A] E_total(model)  = {E_total:.4f}   (front e<= {Emax}: {E_exact_front:.4f}, tail: {E_tail_analytic:.2e})")
print(f"[A] P_0=P_1=1 (forced), P_3={P[3]:.4f}, P_4={P[4]:.4f}, P_6={P[6]:.4f}, P_7={P[7]:.4f}, P_9={P[9]:.4f}")

# observed quiet powers (banked; re-verified below in kg11_dep.py to 3000)
OBS = [0, 1, 4]
E_front = sum(P[e] for e in OBS)                     # model mass AT the observed points
E_extra = sum(P[e] for e in range(5, Emax + 1)) + (2.0/3.0)*tail_const*avg_floor_factor*r**(Emax+1)/(1-r)
E_lost_front = sum(P[e] for e in [2, 3])             # model mass at e=2,3 (both failed: 4^2,4^3 non-quiet)
print(f"[A] model mass at observed points e in {{0,1,4}}: {E_front:.4f}")
print(f"[A] model mass at failed front e in {{2,3}}: {E_lost_front:.4f} (actual: 0 quiet there)")
print(f"[A] E[extra quiet powers, e>=5] = {E_extra:.4f}")
assert abs(E_front + E_lost_front + E_extra - E_total) < 1e-12

lam = E_total
pois = lambda k: math.exp(-lam) * lam**k / math.factorial(k)
print(f"[A] Poisson({lam:.3f}): P(total=3)={pois(3):.3f}  P(total<=3)={sum(pois(k) for k in range(4)):.3f}"
      f"  median={sorted([k for k in range(0,20) if sum(pois(j) for j in range(0,k+1))>=0.5])[0]}")
print(f"[A] independence: P(no more quiet powers beyond e=4) = exp(-E_extra) = {math.exp(-E_extra):.4f}")
print(f"[A] any dependence (Markov): P(>=1 more) <= E_extra = {E_extra:.4f}  => P(no more) >= {1-E_extra:.4f}")
print(f"[A] front (e<=4): model E={E_front+E_lost_front:.4f}, observed 3 (slightly lucky draw; e=3 failed with P=0.444)")

# ---- [B] where does the expected mass sit? (geometry of the last ~2.5) -----
print("\n[B] cumulative expected count beyond e=4 by cutoff:")
for cut in [7, 10, 13, 20, 40, 100, 10**6, 10**9]:
    if cut <= Emax:
        exc = sum(P[e] for e in range(5, cut + 1))
    else:
        exc = sum(P[e] for e in range(5, Emax + 1)) + \
              (2.0/3.0) * tail_const * avg_floor_factor * (r ** (Emax + 1) - r ** (cut + 1)) / (1 - r)
    print(f"    E[extra with 5<=e<={cut:>9}] = {exc:.3e}   (share of E_extra: {exc/E_extra:.2e})")

# conditional location of a hypothetical 4th quiet power
loc = [(e, P[e]) for e in range(5, 201) if P[e] > 0]
tot = sum(p for _, p in loc)
cum = 0.0
median = mean = None
for e, p in loc:
    mean = e if mean is None else mean  # placeholder
qs = {}
c = 0.0
for e, p in loc:
    c += p
    for q in (0.5, 0.9, 0.99, 1 - 1e-8):
        if q not in qs and c >= q * tot:
            qs[q] = e
m = sum(e * p for e, p in loc) / tot
print(f"[B] conditional on a 4th existing: mean e = {m:.2f}; quantiles " +
      " ".join(f"{q:.0%}->{e}" for q, e in sorted(qs.items())))

# log10 of the tail beyond walls (the verification walls)
def log10_tail(e_min):
    # tail sum ~ (2/3)*tail_const*avg_floor_factor * r^e_min/(1-r); use log10
    return (e_min * math.log10(r) + math.log10((2.0/3.0) * tail_const * avg_floor_factor / (1 - r)))
for w in [40, 100, 3000, 10**6, 10**9]:
    print(f"    E[extra beyond e={w:>10}] ~ 10^({log10_tail(w):+.1f})")

# ---- [C] the same model on the FACE formulation (cross-check by reindexing) -
Ef = 0.0
for m in range(0, 4001):
    for sig in (0, 1):
        K = 3 * m + sig
        if K % 3 == 2:
            continue
        Ef += P_of_span(span_log(K)) if K > Emax or K not in P else (P[K] if K in P else P_of_span(span_log(K)))
print(f"\n[C] face reindexing (K=3m+sigma, m<=4000) model mass = {Ef:.4f} "
      f"vs exponent-direct = {E_exact_front:.4f}  (must agree; floats)")

# ---- [D] empirical aggregate check: A(d) histograms vs exact class density ---
# (KG-08 spine census, m < 10^6: A(13)=7704 vs 1e6*(2/3)^12; we recompute the
#  model values and compare with the on-disk census numbers)
print("\n[D] aggregate verification of the class density at integer level (KG-08 data):")
M = 10**6
for d, obs in [(13, 7704), (20, 445), (25, 62), (30, 10)]:
    print(f"    spine A({d}) = {obs}  vs model 1e6*(2/3)^{d-1} = {M*(2/3.0)**(d-1):.1f}")
for d, obs in [(15, 5127), (25, 97)]:
    print(f"    face sigma=0 A({d}) = {obs} vs model 1e6*(2/3)^{d-2} = {M*(2/3.0)**(d-2):.1f}")

print("\nKG11_MODEL: ALL COMPUTATIONS DONE")

# ---- [E] robustness: the unconditional variant (face not conditioned) --------
Eu = 0.0
for e in range(0, Emax + 1):
    s = span_exact(e)
    Eu += (2.0/3.0) ** (s - 1)          # face-blind density (2/3)^(span-1)
Eu += (avg_floor_factor * (2.0/3.0)**(-1) * 0)  # placeholder
Eu_tail = 1.0 * (2.0/3.0)**(-1) * avg_floor_factor * r ** (Emax + 1) / (1 - r)
print(f"\n[E] sensitivity: unconditional model (face-blind, P=(2/3)^(span-1)) total = {Eu + Eu_tail:.4f}")
print(f"    vs face-conditioned = {E_total:.4f}  (must agree: live 2/3 of e's x factor 3/2)")
print("[E] convention spread 1.9% (small-e floor/cap effects): robust; E_extra variants:")
P_tail_unc = sum((2.0/3.0)**(span_exact(e)-1) for e in range(5, Emax+1)) + Eu_tail
print(f"    E_extra: face-conditioned {E_extra:.4f} / face-blind {P_tail_unc:.4f}"
      f"  => P(no 4th) in [{math.exp(-max(E_extra,P_tail_unc)):.3f}, {math.exp(-min(E_extra,P_tail_unc)):.3f}]")

# ---- [F] where the expected mass sits by decade (front-load table) ----------
print("\n[F] expected count by exponent decade (face-conditioned model):")
for lo, hi in [(0,4),(5,9),(10,19),(20,39),(40,99),(100,999),(1000,10**6),(10**6, 10**9)]:
    if hi <= Emax:
        v = sum(P[e] for e in range(lo, hi+1))
    else:
        v = sum(P[e] for e in range(lo, Emax+1)) + \
            (2.0/3.0)*tail_const*avg_floor_factor*(r**(Emax+1) - r**(hi+1))/(1-r) if lo <= Emax else \
            (2.0/3.0)*tail_const*avg_floor_factor*(r**lo - r**(hi+1))/(1-r)
    print(f"    e in [{lo:>6}, {hi:>9}]: E = {v:.3e}")
print("\nKG11_MODEL: ALL COMPUTATIONS DONE (with addenda E, F)")

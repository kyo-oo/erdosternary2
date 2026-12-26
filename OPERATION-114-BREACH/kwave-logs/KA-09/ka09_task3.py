# KA-09 TASK 3: statistical run-structure of 4^K (K <= 100) + descent-law
# restrictiveness quantification (exact DP counts). Stats are EVIDENCE (labels!).
import json
from fractions import Fraction
from ka09_lib import fib, quiet, one_runs, ternary_digits

rows = json.load(open("ka09_task1.json"))

# ---------- pooled run-length distribution ----------
hist = {}
tot = 0; tot_even = 0; tot_odd = 0
for r in rows:
    for (s, l) in r["runs"]:
        hist[l] = hist.get(l, 0) + 1
        tot += 1
        if l % 2 == 0: tot_even += 1
        else: tot_odd += 1
print("TASK 3a: pooled 1-run length distribution, 4^K, K = 0..100 (EVIDENCE)")
print(f"  total maximal 1-runs: {tot}; even-length: {tot_even}; odd-length: {tot_odd}")
print(f"  {'len':>4} {'count':>6} {'ratio c(l+1)/c(l)':>20}")
lens_sorted = sorted(hist)
prev = None
for l in lens_sorted:
    ratio = f"{hist[l]/prev:.3f}" if prev else "-"
    print(f"  {l:>4} {hist[l]:>6} {ratio:>20}")
    prev = hist[l]
print(f"  mean run length: {sum(l*hist[l] for l in hist)/tot:.3f} (iid-trit model: 1/(1-1/3) = 1.500)")

# digit frequency pooled
dcount = {0: 0, 1: 0, 2: 0}
for r in rows:
    for d in r["digits_le"]:
        dcount[d] += 1
totd = sum(dcount.values())
print(f"\nTASK 3b: pooled digit frequencies over all spans (EVIDENCE): "
      f"0: {dcount[0]} ({100*dcount[0]/totd:.1f}%), 1: {dcount[1]} ({100*dcount[1]/totd:.1f}%), "
      f"2: {dcount[2]} ({100*dcount[2]/totd:.1f}%)  [uniform trits would be 33.3% each]")
print("  (units digit d_0 = 1 for ALL K: 4 = 1 mod 3; d_1 in {0,1,2} per K mod 3)")

# per-K odd-run counts, longest runs
print("\nTASK 3c: per-K summary")
nodd_vals = [r["nodd"] for r in rows]
print(f"  #odd runs per K: min={min(nodd_vals)}, max={max(nodd_vals)}, "
      f"K with 0 odd runs (all-even): {[r['K'] for r in rows if r['nodd']==0]}")
mx = max(rows, key=lambda r: r["longest"])
print(f"  longest run overall: {mx['longest']} at K={mx['K']} (span {mx['span']})")
print(f"  all K with a run of length >= 5: {[(r['K'], r['longest']) for r in rows if r['longest'] >= 5]}")
print(f"  first-odd-run position == 0 for {[r['K'] for r in rows if r['first_odd']==0 and r['K']<=20]}... "
      f"(count: {sum(1 for r in rows if r['first_odd']==0)} of 101)")
print(f"  K with first_odd > 0: {[(r['K'], r['first_odd']) for r in rows if (r['first_odd'] or 0) > 0]}")

# geometric fit comment
print("\nTASK 3d: geometric fit (EVIDENCE): iid-trit model predicts c(l+1)/c(l) -> 1/3;")
import statistics
rs = []
for i in range(len(lens_sorted) - 1):
    if hist[lens_sorted[i + 1]] and hist[lens_sorted[i]]:
        rs.append(hist[lens_sorted[i+1]] / hist[lens_sorted[i]])
print(f"  observed tail ratios: {[f'{x:.2f}' for x in rs]}; model 0.33")

# ---------- restrictiveness of the all-even condition (exact counts) ----------
print("\nTASK 3e: EXACT restrictiveness of Bridge-B all-even condition among quiet X < 3^t with 4|X")
print("  (DP, exact integers; closed forms PROVED: N4 = 2^(t-2)+2^(floor(t/2)-1), NE = F_(t+1))")
print(f"  {'t':>3} {'N4(X>=1)':>10} {'NE all-even':>12} {'NE/N4':>22} {'(4/sqrt5)(phi/2)^t':>22}")
phi = (1 + 5 ** 0.5) / 2
for t in list(range(4, 27)) + [51, 64, 127, 128]:
    N4 = (2**(t-2) + 2**(t//2 - 1)) - 1   # X >= 1
    NE = fib(t + 1) - 1
    frac = Fraction(NE, N4)
    ref = (4 / 5 ** 0.5) * (phi / 2) ** t
    print(f"  {t:>3} {N:>10}" if False else f"  {t:>3} {N4:>10} {NE:>12} {str(frac.numerator)+'/'+str(frac.denominator):>22} {ref:>22.3e}")

# spans of powers
spans = {r["K"]: r["span"] for r in rows}
print(f"\n  span of 4^K in ternary: L(40) = {spans[40]}, L(100) = {spans[100]} "
      f"(~ K*log_3(4) = {100*1.26186:.1f})")
print(f"  at t = L(100) = {spans[100]}: NE/N4 = {Fraction(fib(spans[100]+1)-1, 2**(spans[100]-2)+2**(spans[100]//2-1)-1)}")
print(f"  decimal: {float(fib(spans[100]+1)-1)/float(2**(spans[100]-2)+2**(spans[100]//2-1)-1):.3e}")

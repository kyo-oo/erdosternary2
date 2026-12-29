# KA-09 TASK 1: even-run census of 4^K, K = 0..100.
# Full ternary expansion, all maximal 1-runs, classification, double-verified digits.
import json
import time
from ka09_lib import (ternary_digits, from_digits, quiet, first2,
                      one_runs, digit_pow4, all_even)

rows = []
t0 = time.time()
n_cross = 0
for K in range(0, 101):
    X = 4 ** K
    ds = ternary_digits(X)
    # SECOND METHOD: every digit re-derived by the brief's modular weapon
    for p in range(len(ds)):
        assert ds[p] == digit_pow4(K, p), ("digit mismatch", K, p)
        n_cross += 1
    assert digit_pow4(K, len(ds)) == 0, ("top+1 not zero", K)
    assert from_digits(ds) == X
    runs = one_runs_digits = one_runs(X)
    lens = [l for (_, l) in runs]
    odds = [(s, l) for (s, l) in runs if l % 2 == 1]
    rows.append({
        "K": K,
        "X": str(X),
        "span": len(ds),
        "ternary": "".join(str(d) for d in reversed(ds)),  # big-endian string
        "digits_le": ds,
        "quiet": quiet(X),
        "first2": first2(X),
        "nruns": len(runs),
        "runs": runs,                 # [[start, length], ...]
        "runlens": lens,
        "nodd": len(odds),
        "first_odd": (odds[0][0] if odds else None),
        "first_odd_len": (odds[0][1] if odds else None),
        "alleven": (len(odds) == 0),
        "longest": (max(lens) if lens else 0),
    })

elapsed = time.time() - t0

# structural receipts
quiet_ks = [r["K"] for r in rows if r["quiet"]]
alleven_ks = [r["K"] for r in rows if r["alleven"]]
# every K = 1 mod 3? no: claim = for K NOT congruent 1 mod 3 the FIRST run at
# position 0 has length 1 (odd) -> first_odd == 0
bad_first = [r["K"] for r in rows
             if (r["K"] % 3 != 1 % 3) and not (r["first_odd"] == 0 and r["first_odd_len"] == 1)]
# careful: K=0: 4^0 = 1 = "1": run (0,1) odd -> first_odd=0 len 1 -> fits pattern
units_all_one = all(r["digits_le"][0] == 1 for r in rows if r["K"] >= 0)

with open("ka09_task1.json", "w") as f:
    json.dump(rows, f)

with open("ka09_task1_table.txt", "w") as f:
    f.write("KA-09 TASK 1: maximal 1-runs of 4^K in ternary, K = 0..100\n")
    f.write("columns: K | span | #runs | run lengths (little-endian starts in parens) | #odd | first-odd-pos | all-even? | quiet? | first2\n")
    f.write("=" * 130 + "\n")
    for r in rows:
        runs_str = ",".join(f"{l}@{s}" for (s, l) in r["runs"]) if r["runs"] else "-"
        f.write(f"K={r['K']:3d} | span={r['span']:3d} | #runs={r['nruns']:2d} | "
                f"runs=[{runs_str}] | #odd={r['nodd']:2d} | "
                f"first-odd={'@'+str(r['first_odd']) if r['first_odd'] is not None else 'NONE'} | "
                f"all-even={'YES' if r['alleven'] else 'no'} | "
                f"quiet={'YES' if r['quiet'] else 'no'} | "
                f"first2={r['first2'] if r['first2'] is not None else 'quiet'}\n")

print(f"TASK1 done in {elapsed:.1f}s; digit cross-checks (2 methods): {n_cross} + 101 top checks")
print("quiet powers of 4 among K<=100:", quiet_ks)
print("K with ALL runs even:", alleven_ks)
print("units digit always 1:", units_all_one)
print("K not=1 mod 3 with first run not [1]@0:", bad_first)
tot_runs = sum(r["nruns"] for r in rows)
tot_odd = sum(r["nodd"] for r in rows)
print(f"total 1-runs over K=0..100: {tot_runs}; odd-length: {tot_odd}; even-length: {tot_runs - tot_odd}")
mx = max(rows, key=lambda r: r["longest"])
print("longest run:", mx["longest"], "at K =", mx["K"])
maxf2 = max((r["first2"] if r["first2"] is not None else -1, r["K"]) for r in rows)
print("max first2 position among K<=100:", maxf2)

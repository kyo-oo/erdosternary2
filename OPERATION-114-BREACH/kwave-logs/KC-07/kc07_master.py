# KC-07 Task 1+2+4: MASTER ENUMERATION
# products n = c * prod(3^{j_i}+1), c in 39-charter cores, shifts multisets of {1..5}, size<=3
# per product: F0 (n^3 quiet), F1 (4n^3 quiet), pow2, quiet(n), structural flags.
import json, sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-07")
from kc07_lib import *

t0 = time.time()
cores = core_list()
msets = multiset_list(3, 5)
assert len(cores) == 39 and len(msets) == 56, (len(cores), len(msets))
print(f"cores={len(cores)} multisets={len(msets)} products={len(cores)*len(msets)}", flush=True)

# sanity: all cores 3-free
assert all(c % 3 != 0 for _, c, _ in cores), "core divisible by 3!"

CEN_F1 = 3**27   # F1 census bound (brief: 1217 members to 3^27)
CEN_F0 = 3**26   # F0 census bound (non-quiet cores {562,7489,61933} at 3^26)

rows = []
for (lab, c, fam) in cores:
    d3 = digitsA(c**3); d4 = digitsA(4*c**3)
    M3, M4 = len(d3), len(d4)
    assert reconstruct(d3) == c**3 and reconstruct(d4) == 4*c**3
    T_F0, T_F1 = M3 + 1, M4 + 1          # clean threshold (THRESHOLD LAW, 3-free cores)
    core_F0, core_F1 = quietA_ds(d3), quietA_ds(d4)
    core_quiet = quietA(c)
    for ms in msets:
        n = c
        for j in ms:
            n *= shift_factor(j)
        dn = digitsA(n)
        assert reconstruct(dn) == n
        n3 = n**3
        d_n3, d_4n3 = digitsA(n3), digitsA(4*n3)
        assert reconstruct(d_n3) == n3 and reconstruct(d_4n3) == 4*n3
        F0, F1 = quietA_ds(d_n3), quietA_ds(d_4n3)
        qn = quietA_ds(dn)
        p2 = is_pow2_bitand(n)
        assert is_pow2_divide(n) == p2
        off3 = offset_multiset(ms); offN = offset_multiset_n(ms)
        sc_F0 = structurally_clean(off3, M3)   # copies of c^3 disjoint
        sc_F1 = structurally_clean(off3, M4)   # copies of 4c^3 disjoint
        sc_N  = structurally_clean(offN, span(c)) if core_quiet else False
        rows.append(dict(
            lab=lab, c=c, fam=fam, shifts=",".join(map(str, ms)), k=len(ms), n=n,
            v2=v2(n), pow2=p2, quiet_n=qn, first2_n=first2(n) if not qn else -1,
            span_n3=len(d_n3), span_4n3=len(d_4n3),
            F0=F0, F1=F1, T_F0=T_F0, T_F1=T_F1,
            cleanF0=(min(ms) >= T_F0) if ms else True,   # per-shift clean label
            cleanF1=(min(ms) >= T_F1) if ms else True,
            structF0=sc_F0, structF1=sc_F1, structN=sc_N,
            falsF0=(F0 and not qn), falsF1=(F1 and not qn),
            core_F0=core_F0, core_F1=core_F1, core_quiet=core_quiet,
            in_cen_F1=(n <= CEN_F1), in_cen_F0=(n <= CEN_F0),
        ))

print(f"rows computed: {len(rows)}  ({time.time()-t0:.1f}s)", flush=True)

# ---------------- aggregates ----------------
N = len(rows)
nF0 = sum(r["F0"] for r in rows); nF1 = sum(r["F1"] for r in rows)
nboth = sum(r["F0"] and r["F1"] for r in rows)
falsF0 = [r for r in rows if r["falsF0"]]
falsF1 = [r for r in rows if r["falsF1"]]
pow2rows = [r for r in rows if r["pow2"]]
pow2F = [r for r in pow2rows if r["F0"] or r["F1"]]
VERDICT = [r for r in pow2F if not r["quiet_n"]]

print("=" * 70)
print(f"MASTER ENUMERATION: {N} products (39 cores x 56 multisets of {{1..5}}^<=3)")
print(f"F0 members: {nF0}   F1 members: {nF1}   both: {nboth}")
print(f"F0 falsifiers (F0 & non-quiet n): {len(falsF0)}")
print(f"F1 falsifiers (F1 & non-quiet n): {len(falsF1)}")
for r in falsF0 + falsF1:
    print(f"  FALSIFIER lab={r['lab']} shifts=({r['shifts']}) n={r['n']} F0={r['F0']} F1={r['F1']} quiet_n={r['quiet_n']}")
print(f"pow2 rows: {len(pow2rows)}  distinct values: {sorted(set(r['n'] for r in pow2rows))}")
for r in pow2rows:
    print(f"  POW2 lab={r['lab']} shifts=({r['shifts']}) n={r['n']}=2^{r['v2']} F0={r['F0']} F1={r['F1']} quiet_n={r['quiet_n']}")
print(f"pow2 & F-member: {sorted(set(r['n'] for r in pow2F))}")
print(f"*** VERDICT: pow2 F-members that are NON-QUIET (collision pow2 falsifiers): {len(VERDICT)} ***")
for r in VERDICT:
    print("  !!!", r["lab"], r["shifts"], r["n"])

# non-quiet cores: any F-member product? (empty collision sets claim)
nq = [r for r in rows if r["fam"] == "NQ" and r["k"] >= 1]
nqF = [r for r in nq if r["F0"] or r["F1"]]
print(f"non-quiet-core products with >=1 shift: {len(nq)}; of these F-members: {len(nqF)}")
for r in nqF:
    print(f"  NQ-SURVIVOR lab={r['lab']} shifts=({r['shifts']}) n={r['n']} F0={r['F0']} F1={r['F1']}")

# quiet-core products that are F-members via collision (structurally not clean on that face)
qsurv = [r for r in rows if r["fam"] != "NQ" and r["k"] >= 1 and
         ((r["F0"] and not r["structF0"]) or (r["F1"] and not r["structF1"]))]
print(f"quiet-core collision-survivor products (F-member without structural cleanliness): {len(qsurv)}")
vals = sorted(set(r["n"] for r in qsurv))
print(f"  distinct values ({len(vals)}):")
for v in vals[:80]:
    owners = [f"{r['lab']}({r['shifts']})F0={r['F0']},F1={r['F1']}" for r in qsurv if r["n"] == v]
    print(f"   n={v}: {owners}")

# census cross-checks
bad1 = [r for r in rows if r["F1"] and r["in_cen_F1"] and not r["quiet_n"] and r["n"] != 871070230939]
bad0 = [r for r in rows if r["F0"] and r["in_cen_F0"] and not r["quiet_n"] and r["n"] not in (562, 7489, 61933)]
print(f"census cross-check violations (F1<=3^27 nonquiet!=871): {len(bad1)}; (F0<=3^26 nonquiet not in cores): {len(bad0)}")

# distinct F-member values, dedup
f0vals = sorted(set(r["n"] for r in rows if r["F0"]))
f1vals = sorted(set(r["n"] for r in rows if r["F1"]))
print(f"distinct F0-member values: {len(f0vals)}; distinct F1-member values: {len(f1vals)}")
print(f"F0 values: {f0vals}")
print(f"F1 values: {f1vals}")

# per-family two-shift table counts (Task 4 table)
two = [r for r in rows if r["k"] <= 2]
print(f"two-shift table rows: {len(two)} (expect 39*21=819)")
per_core = {}
for r in two:
    d = per_core.setdefault(r["lab"], dict(cF0=0, cF1=0, cfals=0, cpow2F=0, tot=0))
    d["tot"] += 1
    d["cF0"] += r["F0"]; d["cF1"] += r["F1"]
    d["cfals"] += (r["falsF0"] or r["falsF1"])
    d["cpow2F"] += (r["pow2"] and (r["F0"] or r["F1"]))
print("per-core (two-shift) [lab cF0 cF1 fals pow2F tot]:")
for (lab, c, fam) in cores:
    d = per_core[lab]
    print(f"  {lab:8s} c={c:<15d} F0={d['cF0']:2d} F1={d['cF1']:2d} fals={d['cfals']} pow2F={d['cpow2F']} tot={d['tot']}")

json.dump(rows, open("/home/z/breach-reports/K-work/KC-07/kc07_rows.json", "w"))
with open("/home/z/breach-reports/K-work/KC-07/kc07_master_table.csv", "w") as f:
    f.write("lab,core,fam,shifts,k,n,v2,pow2,quiet_n,first2_n,span_n3,span_4n3,F0,F1,T_F0,T_F1,structF0,structF1,structN,falsF0,falsF1,in_cen_F1,in_cen_F0\n")
    for r in rows:
        f.write(",".join(str(r[k]) for k in
            ("lab","c","fam","shifts","k","n","v2","pow2","quiet_n","first2_n","span_n3","span_4n3",
             "F0","F1","T_F0","T_F1","structF0","structF1","structN","falsF0","falsF1","in_cen_F1","in_cen_F0")) + "\n")
with open("/home/z/breach-reports/K-work/KC-07/kc07_collision_table_2shift.csv", "w") as f:
    f.write("lab,core,fam,j1,shifts,n,v2,pow2,quiet_n,F0,F1,nonquiet_F_member\n")
    for r in rows:
        if r["k"] <= 2:
            f.write(f"{r['lab']},{r['c']},{r['fam']},\"{r['shifts']}\",\"{r['shifts']}\",{r['n']},{r['v2']},{int(r['pow2'])},{int(r['quiet_n'])},{int(r['F0'])},{int(r['F1'])},{int(r['falsF0'] or r['falsF1'])}\n")
print(f"CSVs written. total {time.time()-t0:.1f}s")

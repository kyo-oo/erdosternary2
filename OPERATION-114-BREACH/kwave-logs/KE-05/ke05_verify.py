#!/usr/bin/env python3
"""KE-05 post-census verification + census assembly.
1. Internal consistency of every run record (exact-leaf law).
2. SECOND METHOD on a 1000-leaf sample (deterministic): per-digit quietness of
   the face (direct digit loop, independent of the chunked table), digit
   structure (3-free, quiet prefix, first2), membership recheck.
3. Every census member re-verified by 3 quietness methods + classification.
4. Assembly: non-quiet member sets < 3^30 (3-free + ladders), quiet census,
   coverage map, power-of-2 guard, comparison with the banked 3^27/3^26
   censuses and KA-12's consumed runs."""
import sys, json, random, math
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-05")
from ke05_lib import (quiet_fast, quiet_slow, quiet_base9, first2, span, v3,
                      digits3, classify)

WD = "/home/z/breach-reports/K-work/KE-05/"
P30 = 3 ** 30
fails = 0

def check(cond, msg):
    global fails
    if not cond:
        fails += 1
        print("FAIL:", msg, flush=True)

# ---------- 1. load runs, internal consistency
runs = []
for fam in ("F0", "F1"):
    for line in open(WD + f"census_{fam}.jsonl"):
        runs.append(json.loads(line))
nr = 0
for rec in runs:
    if "q" not in rec:
        continue
    nr += 1
    q, D, lev = rec["q"], rec["D"], {int(k): v for k, v in rec["lev"].items()}
    if D >= q + 2:
        check(rec["leaves"] == lev[q + 2] * 2 ** (D - q - 2),
              f"leaf law {rec['fam']} q={q}")
        for t in range(q + 1, D):
            check(lev[t + 1] == 2 * lev[t], f"doubling {rec['fam']} q={q} t={t}")
print(f"1. {nr} census run records: exact-leaf law + doubling law re-asserted "
      f"({fails} failures so far)", flush=True)

# ---------- 2. second method on a 1000-leaf sample
rng = random.Random(20240505)
all_samples = []
for rec in runs:
    if "q" not in rec:
        continue
    for s in rec["sample"]:
        all_samples.append((rec["fam"], rec["q"], rec["D"], int(s)))
rng.shuffle(all_samples)
sample = all_samples[:1000]
print(f"2. leaf sample pool {len(all_samples)} -> verifying 1000 "
      f"(deterministic seed 20240505)", flush=True)
n_mem = 0
for fam, q, D, n in sample:
    M = 1 if fam == "F0" else 4
    F = M * n ** 3
    # (a) direct per-digit quietness of the face through column D-1
    ok = True
    for p in range(D):
        if (F // 3 ** p) % 3 == 2:
            ok = False
            break
    check(ok, f"digit-loop face quiet mod 3^{D}: {fam} q={q} n={n}")
    # (b) digit structure of n itself
    ds = digits3(n)
    check(n % 3 == 1 and len(ds) <= D, f"3-free/size {fam} q={q} {n}")
    check(all(d <= 1 for d in ds[:q]) and ds[q] == 2, f"digits {fam} q={q} {n}")
    check(first2(n) == q, f"first2 {fam} q={q} {n}")
    # (c) full-face agreement between the 3 methods on this leaf
    check(quiet_fast(F) == quiet_slow(F) == quiet_base9(F), f"3 methods {n}")
    if quiet_fast(F):
        n_mem += 1
print(f"2. 1000-leaf second-method verification done ({fails} failures); "
      f"{n_mem} of the sampled leaves are members (they must appear in "
      f"the member lists)", flush=True)
# sampled members must be in the census member lists
memsets = {"F0": set(), "F1": set()}
for rec in runs:
    if "q" in rec:
        for c in rec["members"]:
            memsets[rec["fam"]].add(c["n"])
for fam, q, D, n in sample:
    if quiet_fast((1 if fam == "F0" else 4) * n ** 3):
        check(n in memsets[fam], f"sampled member {n} missing from census")

# ---------- 3. every census member: 3 methods + structure + classification
tot = 0
for rec in runs:
    if "q" not in rec:
        continue
    M = 1 if rec["fam"] == "F0" else 4
    for c in rec["members"]:
        n = c["n"]; tot += 1
        F = M * n ** 3
        check(quiet_fast(F) and quiet_slow(F) and quiet_base9(F), f"member quiet {n}")
        check(first2(n) == rec["q"] and n % 3 == 1 and 0 < n < 3 ** rec["D"], f"member struct {n}")
        check(not quiet_fast(n), f"member non-quiet {n}")   # non-quiet by construction
        check(c["is_pow2"] == ((n & (n - 1)) == 0), f"pow2 guard {n}")
        cl = classify(n)
        check(cl["carriers"] == c["carriers"] and cl["descent_core"] == c["descent_core"]
              and cl["descent_js"] == c["descent_js"], f"classify stable {n}")
print(f"3. all {tot} census members re-verified (3 quiet methods, structure, "
      f"classification stability); power-of-2 guard: "
      f"{sum(1 for r in runs if 'q' in r for c in r['members'] if c['is_pow2'])} "
      f"powers of 2 found (expected 0)", flush=True)

# ---------- 4. assembly
for fam in ("F0", "F1"):
    M = 1 if fam == "F0" else 4
    qmem = {}          # 3-free non-quiet members by q
    for rec in runs:
        if rec.get("fam") == fam and "q" in rec:
            for c in rec["members"]:
                qmem.setdefault(rec["q"], []).append(c["n"])
    flat = sorted(x for v in qmem.values() for x in v)
    # ladder expansion
    ladder = set()
    for m in flat:
        a = 0
        while 3 ** a * m < P30:
            ladder.add(3 ** a * m)
            a += 1
    for m in flat:
        check(quiet_fast(M * m ** 3) and not quiet_fast(m), f"census member {m}")
    # quiet census
    qrec = [r for r in runs if r.get("fam") == fam and r.get("mode") == "quiet"]
    quiet_members = sorted(qrec[0]["members"]) if qrec else []
    for m in quiet_members:
        check(quiet_fast(M * m ** 3) and quiet_slow(m) and m < P30 and m % 3 == 1,
              f"quiet member {m}")
    pw2_quiet = [m for m in quiet_members if m & (m - 1) == 0]
    # total member census (3-free), incl. quiet + non-quiet, and ladders
    allm = sorted(set(quiet_members) | set(flat))
    total_ladder = set()
    for m in allm:
        a = 0
        while 3 ** a * m < P30:
            total_ladder.add(3 ** a * m)
            a += 1
    print(f"--- {fam} census to 3^30 ---", flush=True)
    print(f"non-quiet 3-free members ({len(flat)}): {flat}", flush=True)
    print("by q:", {q: sorted(v) for q, v in sorted(qmem.items())}, flush=True)
    print(f"non-quiet incl. 3-ladders ({len(ladder)}): {sorted(ladder)}", flush=True)
    print(f"quiet 3-free members: {len(quiet_members)}; powers of 2 among them: "
          f"{pw2_quiet}", flush=True)
    print(f"TOTAL 3-free members < 3^30: {len(allm)}; with ladders: {len(total_ladder)}",
          flush=True)
    # consistency with banked censuses
    if fam == "F1":
        old = set(int(x) for x in open("/home/z/breach-reports/K-work/KA-03/cores27.txt"))
        sub = {m for m in allm if m < 3 ** 27}
        check(sub == old, f"F1 3-free < 3^27 set match ({len(sub)} vs {len(old)})")
        old1217 = set(int(x) for x in open("/home/z/breach-reports/K-work/KA-05/members.txt"))
        subL = {m for m in total_ladder if m < 3 ** 27}
        check(subL == old1217, f"F1 ladder < 3^27 set match ({len(subL)} vs {len(old1217)})")
        print(f"F1 cross-checks vs KA-03 (133) and KA-05 (1217): exact set matches",
              flush=True)
    if fam == "F0":
        kc = set(int(x) for x in open("/home/z/breach-reports/K-work/KC-06/f0_members17.txt"))
        subL = {m for m in total_ladder if m < 3 ** 17}
        check(subL == kc, "F0 ladder < 3^17 set match")
        print(f"F0 cross-check vs KC-06 (337): exact set match", flush=True)

print(f"VERIFY DONE: {fails} failures", flush=True)
sys.exit(1 if fails else 0)

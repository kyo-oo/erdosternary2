#!/usr/bin/env python3
"""KE-05 census runner.
Usage: ke05_census.py F0|F1 [job ...]
  job 'census'  -> (q, D=30) for q = 2..29  (the sound 3^30 non-quiet census)
  job 'quiet'   -> all-quiet tree to D=30   (quiet 3-free members < 3^30)
  job 'q,D'     -> single run (used for the diagonal extension D = q+13)
Appends JSONL records to census_<fam>.jsonl (one per run, with members,
classification, level widths, leaf sample, runtime)."""
import sys, time, json
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-05")
from ke05_lib import joint_tree, quiet_tree, classify

fam = sys.argv[1]
M = 1 if fam == "F0" else 4
jobs = sys.argv[2:] if len(sys.argv) > 2 else ["census"]
out = open(f"census_{fam}.jsonl", "a")

for job in jobs:
    if job == "census":
        pairs = [(q, 30) for q in range(2, 30)]
    elif job == "quiet":
        pairs = None
    else:
        pairs = [tuple(int(x) for x in job.split(","))]

    if pairs is None:
        t0 = time.time()
        res = quiet_tree(M, 30)
        rec = {"fam": fam, "mode": "quiet", "D": 30, "leaves": res["leaves"],
               "members": sorted(res["members"]),
               "lev": {str(k): v for k, v in res["lev"].items()},
               "time": round(time.time() - t0, 2)}
        out.write(json.dumps(rec) + "\n"); out.flush()
        print(f"{fam} quiet D=30: leaves={res['leaves']} quiet_members={len(rec['members'])} "
              f"[{rec['time']}s]", flush=True)
        continue

    for (q, D) in pairs:
        t0 = time.time()
        res = joint_tree(M, q, D)
        cls = [classify(m) for m in sorted(res["members"])]
        pow2 = [c for c in cls if c["is_pow2"]]
        rec = {"fam": fam, "q": q, "D": D, "leaves": res["leaves"],
               "lev": {str(k): v for k, v in res["lev"].items()},
               "members": cls,
               "sample": sorted(res["sample"]),
               "time": round(time.time() - t0, 2)}
        out.write(json.dumps(rec) + "\n"); out.flush()
        if pow2:
            print(f"!!! CRITICAL — POWER OF 2 FOUND IN {fam} q={q}: {pow2}", flush=True)
        print(f"{fam} q={q:2d} D={D}: leaves={res['leaves']} "
              f"members={[c['n'] for c in cls]} pow2={len(pow2)} [{rec['time']}s]", flush=True)

print("QUEUE DONE:", fam, jobs, flush=True)

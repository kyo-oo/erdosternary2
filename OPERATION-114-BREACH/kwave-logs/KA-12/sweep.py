#!/usr/bin/env python3
"""KA-12 main sweep runner. Usage: sweep.py F0|F1 q1,q2,... [D_override]"""
import sys, time, json
import ka12

fam = sys.argv[1]
qs = [int(x) for x in sys.argv[2].split(',')]
Dover = int(sys.argv[3]) if len(sys.argv) > 3 else None
M = 1 if fam == 'F0' else 4
out = open(f'sweep_{fam}.jsonl', 'a')
for q in qs:
    D = Dover if Dover else q + 13
    t0 = time.time()
    mem, lev, leaves = ka12.joint_tree(M, q, D)
    dt = time.time() - t0
    rec = {'fam': fam, 'q': q, 'D': D, 'leaves': leaves,
           'lev_q1': lev.get(q + 1), 'lev_q2': lev.get(q + 2), 'lev_D': lev[D],
           'members': [str(m) for m in mem], 'time': round(dt, 2)}
    out.write(json.dumps(rec) + '\n')
    out.flush()
    print(f"{fam} q={q:2d} D={D}: lev(q+1)={lev.get(q+1)} lev(q+2)={lev.get(q+2)} "
          f"leaves={leaves} members={mem} [{dt:.1f}s]", flush=True)
print("SWEEP CHUNK DONE:", fam, qs)

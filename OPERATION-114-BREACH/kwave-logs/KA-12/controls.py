#!/usr/bin/env python3
"""KA-12 controls: the joint tree MUST rediscover the known non-quiet cores."""
import time, json
import ka12

res = {}
# --- CONTROL 1: F1 q=5 depth 26 -> must contain 871070230939 (span 26, gap 21)
t0 = time.time()
mem, lev, leaves = ka12.joint_tree(4, 5, 26)
res['F1_q5_D26'] = {'members': mem, 'leaves': lev[26],
                    'levels': {k: lev[k] for k in sorted(lev)},
                    'time': time.time() - t0}
print(f"F1 q=5 D=26: leaves={lev[26]}, members={mem}, {time.time()-t0:.1f}s", flush=True)
assert 871070230939 in mem

# --- CONTROL 2/3: F0 known cores in-sweep (q=first2, D=q+13 exactly as main sweep)
for q, expect in ((2, [562, 61933]), (4, [7489])):
    t0 = time.time()
    mem, lev, leaves = ka12.joint_tree(1, q, q + 13)
    res[f'F0_q{q}_D{q+13}'] = {'members': mem, 'leaves': lev[q + 13],
                               'levels': {k: lev[k] for k in sorted(lev)},
                               'time': time.time() - t0}
    print(f"F0 q={q} D={q+13}: leaves={lev[q+13]}, members={mem}, {time.time()-t0:.1f}s", flush=True)
    assert sorted(mem) == sorted(expect), (q, mem, expect)

# --- CONTROL 4: q=1 must be empty for both families (proved: mod-27 exhaustion)
for M, fam in ((1, 'F0'), (4, 'F1')):
    mem, lev, leaves = ka12.joint_tree(M, 1, 14)
    assert mem == [] and leaves == 0, (fam, mem, leaves)
    print(f"{fam} q=1 D=14: leaves={leaves} members={mem} (empty, as proved)", flush=True)

# growth-rate readout (quiet levels: joint ratio per level)
for M, fam in ((1, 'F0'), (4, 'F1')):
    mem, lev, _ = ka12.joint_tree(M, 8, 9)   # only quiet levels, level 9
    r = [lev[t + 1] / lev[t] for t in range(1, 8)]
    print(f"{fam} joint per-level ratios (quiet levels): {[round(x,3) for x in r]}", flush=True)

json.dump(res, open('controls.json', 'w'), indent=1)
print("ALL CONTROLS PASSED")

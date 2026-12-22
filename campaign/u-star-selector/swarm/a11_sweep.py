#!/usr/bin/env python3
"""A11 TASK 1 — E ∩ Z sweeps: m = 1..10^7, window 40 (rows 0..39), BOTH signs.
Gate-partitioned (t = lowest nonzero ternary digit of m):
  NEGATIVE lane (x = w^m, w = 4^{-1}): t≡1 -> gate says rho_neg = v3(m)+1 (verified EXHAUSTIVELY);
       t≡2 -> fast clean-set path mod 3^13 then full scan.
  POSITIVE lane (x = 4^m): t≡2 -> gate rho_pos = v3(m)+1 (exhaustive); t≡1 -> fast+full.
Chain integrity: pow(w,m) spot checks + independent negExp-rep cross-checks.
Output: JSON with survivors, deep lists, maxima, gate failures."""
import sys, json, time
sys.path.insert(0, '/home/z/my-project/swarm')
from a11_lib import P, v3, lowest_nonzero_digit, digits3

N = 10**7
K = 40
M = P[40]
MODE = sys.argv[1] if len(sys.argv) > 1 else "neg"   # "neg" or "pos"

# fast clean residue set mod 3^13 (rows 0..12)
S13 = set()
_b = [0]
for i in range(13):
    _b = _b + [r + P[i] for r in _b]
S13 = set(_b)

t0 = time.time()
if MODE == "neg":
    w = pow(4, -1, M)
    assert (4 * w) % M == 1
    # independent Hensel check of w
    ww = 1
    for k in range(1, 40):
        ww += ((1 - 4 * ww) // P[k]) % 3 * P[k]
    assert ww == w, "hensel w mismatch"
    mult = w
else:
    mult = 4

x = 1
survivors = []        # (m, x) clean rows 0..39 (pos: includes paid 1, 4)
deep = []             # (rho, m) for rho >= 18
gate_fail = []
max_rho = -1; argmax = -1
S13pass = 0
hgeom = {}             # rho -> count for rho>=13 exact

for m in range(1, N + 1):
    x = x * mult % M
    # v3 and t parity
    mm = m; a = 0
    while mm % 3 == 0:
        mm //= 3; a += 1
    t = mm % 3
    if MODE == "neg":
        gated = (t == 1)      # gate: rho_neg = a+1
    else:
        gated = (t == 2)      # gate: rho_pos = a+1
    if gated:
        # exhaustive gate verification: rows 0..a clean (x ≡ 1 mod 3^(a+1)), row a+1 == 2
        if (x - 1) % P[a+1] != 0 or (x // P[a+1]) % 3 != 2:
            gate_fail.append(m)
        continue
    # fast path
    if x % 1594323 not in S13:
        continue
    S13pass += 1
    # full scan rows 13..39
    z = x // P[13]; r = 13; rho = -1
    while r < 40:
        if z % 3 == 2:
            rho = r; break
        z //= 3; r += 1
    if rho == -1:
        survivors.append((m, x))
        rho = 10**9
    else:
        hgeom[rho] = hgeom.get(rho, 0) + 1
        if rho >= 18:
            deep.append((rho, m))
        if rho > max_rho:
            max_rho = rho; argmax = m
    # chain integrity checkpoints
    if m % 500000 == 0:
        assert x == pow(mult, m, M), f"chain corrupt at {m}"
    if m % 1000000 == 0:
        if MODE == "neg":
            assert x == pow(4, (P[39] - m) % P[39], M), f"negExp cross-check fail at {m}"
        else:
            assert x == pow(4, m, M), f"pow cross-check fail at {m}"
        print(f"  [{MODE}] m={m/1e6:.0f}M  t={time.time()-t0:.0f}s  max_rho={max_rho}@{argmax}  deep>=18:{len(deep)}  surv:{len(survivors)}", flush=True)

out = {
    "mode": MODE, "N": N, "window": 40,
    "survivors": [(m, hex(xx)) for m, xx in survivors],
    "deep_ge18": sorted(deep, reverse=True),
    "max_rho": max_rho, "argmax_rho": argmax,
    "gate_failures": gate_fail[:20], "n_gate_fail": len(gate_fail),
    "S13_pass_count": S13pass,
    "hist_rho_ge13": {str(k): v for k, v in sorted(hgeom.items())},
    "seconds": round(time.time() - t0, 1),
}
with open(f"/home/z/my-project/swarm/a11work/sweep_{MODE}.json", "w") as f:
    json.dump(out, f, indent=1)
print(json.dumps({k: (v if k != "survivors" else v[:10]) for k, v in out.items()}, default=str)[:2000])

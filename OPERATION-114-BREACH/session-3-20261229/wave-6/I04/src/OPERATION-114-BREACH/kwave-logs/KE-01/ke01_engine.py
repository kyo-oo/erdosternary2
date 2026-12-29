#!/usr/bin/env python3
"""KE-01 THE ENGINE — ABSORB-TERMINATE verification wall at scale.

Sweep v = 5..VMAX, both faces eps in {0,1}, K = 3v+eps:
  first2(4^K) via ONE modular pow: R = pow(4, K, 3^62), digits p=0..60.
  Any K with no 2 at p<=60 (survivor) -> EXACT full-span big-int ternary
  expansion (quiet == counterexample alert).

Outputs: wall tables, histograms, anomaly list (first2 >= 20), parent first2
(first2(4^v)) for the delay census, r=2 Theorem-1 bulk receipt, pickle dump.
"""
import time, pickle, sys

P = "/home/z/breach-reports/K-work/KE-01/"
VMAX = 1_000_000

POW3 = [1] * 80
for j in range(1, 80):
    POW3[j] = POW3[j - 1] * 3
MOD62 = POW3[62]
CAP = 60  # scan p = 0..CAP ; survivor <=> first2 > CAP (or quiet)

def full_ternary_first2(N):
    """Exact first 2-position in full ternary expansion of N (N>=1).
    Returns (first2 or -1 if quiet, span). Chunked divmod by 3^4096.
    (Bug-fix receipt: first draft returned a TOP-chunk 2 instead of the
    earliest one; caught by multi-chunk cross-test vs naive, 0 mismatches
    after fix over 145 K incl. 66 multi-chunk.)"""
    CH_W = 4096
    CH = 3 ** CH_W
    first2 = -1
    span = 0
    # lowest chunk first
    n = N
    ci = 0
    while True:
        n, r = divmod(n, CH)
        ds = []
        while r:
            r, d = divmod(r, 3)
            ds.append(d)
        if n == 0:
            span = ci * CH_W + len(ds)
            top = -1
            for j, d in enumerate(ds):
                if d == 2:
                    top = ci * CH_W + j
                    break
            return (first2 if first2 != -1 else top, span)
        # interior chunk: full width
        if first2 == -1:
            for j, d in enumerate(ds):
                if d == 2:
                    first2 = ci * CH_W + j
                    break
        ci += 1

t_start = time.time()

q0 = [0] * (VMAX + 1)   # q0[v] = first2(4^{3v})     (-1 = survivor pending)
q1 = [0] * (VMAX + 1)   # q1[v] = first2(4^{3v+1})
pp = [0] * (VMAX + 1)   # pp[v] = first2(4^v) parent (v >= 5)
survivors = []          # (K, v, sig)

pow4 = pow
_p3 = POW3
_mod = MOD62

# r=2 Theorem-1 bulk receipt counters
r2_ok = 0

t_sweep = time.time()
for v in range(5, VMAX + 1):
    K = 3 * v
    # face 0
    R = pow4(4, K, _mod)
    q = -1
    for p in range(CAP + 1):
        if (R // _p3[p]) % 3 == 2:
            q = p
            break
    q0[v] = q
    if q == -1:
        survivors.append((K, v, 0))
    # face 1
    R = pow4(4, K + 1, _mod)
    q = -1
    for p in range(CAP + 1):
        if (R // _p3[p]) % 3 == 2:
            q = p
            break
    q1[v] = q
    if q == -1:
        survivors.append((K + 1, v, 1))
    # parent
    R = pow4(4, v, _mod)
    q = -1
    for p in range(CAP + 1):
        if (R // _p3[p]) % 3 == 2:
            q = p
            break
    pp[v] = q
t_sweep = time.time() - t_sweep

# Theorem 1 (r=2 face): 4^(3v+2) = 7 mod 9 -> d_1 = 2, for EVERY v in range
t_r2 = time.time()
for v in range(5, VMAX + 1):
    if pow4(4, 3 * v + 2, 9) != 7:
        print("THEOREM 1 VIOLATION at v =", v)
        sys.exit(2)
    r2_ok += 1
t_r2 = time.time() - t_r2

# --- survivor resolution: exact full-span check ---
t_surv = time.time()
surv_resolved = []
for (K, v, sig) in survivors:
    f2, span = full_ternary_first2(1 << (2 * K))
    status = "QUIET-COUNTEREXAMPLE" if f2 == -1 else "deep-2"
    surv_resolved.append((K, v, sig, f2, span, status))
    print(f"SURVIVOR K={K} v={v} sig={sig}: exact first2={f2} span={span} -> {status}", flush=True)
    if f2 == -1:
        print("!!! 4^K QUIET WITH K>=15 : THEOREM T REFUTED — RECHECK REQUIRED !!!", flush=True)
t_surv = time.time() - t_surv

# --- wall tables ---
def wall(V):
    n = 0; ge20 = 0; ge30 = 0; mx = -1; amx = None
    for v in range(5, V + 1):
        for sig, arr in ((0, q0), (1, q1)):
            q = arr[v]
            if q == -1:
                continue  # resolved separately (none expected)
            n += 1
            if q >= 20: ge20 += 1
            if q >= 30: ge30 += 1
            if q > mx:
                mx = q; amx = (v, sig)
    return V, n, ge20, ge30, mx, amx

print("\n=== WALL TABLE (both faces, v=5..bound) ===")
print("v-bound | #K checked | #first2>=20 | #>=30 | max first2 | deepest kill (v,sig) | cumulative runtime s")
tcum = time.time() - t_start
for V in (20000, 50000, 100000, 200000, 500000, 1000000):
    V, n, ge20, ge30, mx, amx = wall(V)
    print(f"{V:8d} | {n:10d} | {ge20:11d} | {ge30:5d} | {mx:10d} | {str(amx):21s} | {tcum:8.1f}")

# --- histograms ---
h0 = {}; h1 = {}
for v in range(5, VMAX + 1):
    h0[q0[v]] = h0.get(q0[v], 0) + 1
    h1[q1[v]] = h1.get(q1[v], 0) + 1
print("\n=== first2 histogram (q: #sigma0, #sigma1) ===")
for q in sorted(set(h0) | set(h1)):
    print(f"q={q:3d}: {h0.get(q,0):8d} {h1.get(q,0):8d}")
tot0 = sum(h0.values()); tot1 = sum(h1.values())
mean0 = sum(q * c for q, c in h0.items()) / tot0
mean1 = sum(q * c for q, c in h1.items()) / tot1
print(f"mean first2: sigma0={mean0:.4f} sigma1={mean1:.4f} (over {tot0}/{tot1} killed K)")

# --- anomalies: first2 >= 20 ---
t_ano = time.time()
ano = []
for v in range(5, VMAX + 1):
    if q0[v] >= 20: ano.append((v, 0, q0[v]))
    if q1[v] >= 20: ano.append((v, 1, q1[v]))
t_ano = time.time() - t_ano
with open(P + "anomalies.txt", "w") as f:
    f.write("# v sigma K first2(4^K)  (all K in sweep with first2 >= 20)\n")
    for (v, sig, q) in ano:
        f.write(f"{v} {sig} {3*v+sig} {q}\n")
print(f"\nanomalies (first2>=20): {len(ano)}  -> anomalies.txt")
print(f"anomalies >=30: {sum(1 for a in ano if a[2]>=30)}  >=25: {sum(1 for a in ano if a[2]>=25)}")
mxall = max(ano, key=lambda a: a[2]) if ano else None
print(f"deepest anomaly: {mxall}")

# parent anomalies (for census reference)
pano = [(v, pp[v]) for v in range(5, VMAX + 1) if pp[v] >= 20]
with open(P + "parent_anomalies.txt", "w") as f:
    f.write("# v first2(4^v)  (all v in 5..VMAX with first2(4^v) >= 20)\n")
    for (v, q) in pano:
        f.write(f"{v} {q}\n")
print(f"parent anomalies (first2(4^v)>=20): {len(pano)}")

# KD-01 parity receipt
mx0 = max(q0[v] for v in range(5, 20001)); mx1 = max(q1[v] for v in range(5, 20001))
f0 = [v for v in range(5, 20001) if q0[v] == mx0]; f1 = [v for v in range(5, 20001) if q1[v] == mx1]
print(f"KD-01 parity v<=20000: sigma0 max={mx0} at v in {f0}; sigma1 max={mx1} at v in {f1}")

with open(P + "results.pkl", "wb") as f:
    pickle.dump({"VMAX": VMAX, "q0": q0, "q1": q1, "pp": pp,
                "survivors": surv_resolved, "wall": None}, f)

print(f"\nruntimes: sweep={t_sweep:.1f}s r2receipt={t_r2:.1f}s survivor_resolution={t_surv:.1f}s anomalies={t_ano:.1f}s TOTAL={time.time()-t_start:.1f}s")
print("ENGINE COMPLETE — survivors:", len(surv_resolved), "(expected 0)")

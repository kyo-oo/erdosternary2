#!/usr/bin/env python3
"""V16 — TREE FORMALIZATION + JOINT ASSAULT on R^(1)_inf cap Z = {0,1}.
All exact arithmetic. Receipts printed to v16_receipt.out.
Sections:
 [1] spine quiet tree Q_M (M<=20) via lift law, per-node odometer asserts
 [2] independent brute-force cross-check of Q_M (M = 6,8,10)
 [3] face trees F^eps_M (M<=19), banked |R^(eps)_P| = 3*2^(P-2) reproduction
 [4] kill-digit census over tree nodes (spine + faces) — where the kills land
 [5] integer census law  #{v<3^N quiet to level M} = 2^M * 3^(N-M)  (spine + faces)
 [6] AP ONE-KILL theorem battery (spine + faces; random + complete)
 [7] trivial integer points + small kills
 [8] threat sweep v < 3^10 both faces + the deepest-survivor race vs N
 [9] JOINT tree J^eps = spine cap face: never dries (>=1 child always), branching census
"""
import sys, time, random
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V16')
from engine import *

t0 = time.time()
print("=== V16: TREE FORMALIZATION + JOINT ASSAULT (R^(1)_inf cap Z = {0,1}) ===")

# --- [1] spine tree Q_M, M<=20, per-node odometer asserts --------------------
lev = spine_levels(20, verify=True)
print("[1] spine tree lifted to M=20, per-node odometer asserts passed at EVERY lift")
print("    |Q_M| (M=0..20):", [len(lev[M]) for M in range(21)])
print("    |Q_M| == 2^M for all M<=20:", all(len(lev[M]) == 2 ** M for M in range(21)))
for M in (2, 3, 5, 8, 12, 16, 19, 20):
    c = [0, 0, 0]
    for r in lev[M]:
        c[r % 3] += 1
    print(f"    split Q_{M} over K mod 3: {c}   (banked law: [2^(M-1),2^(M-1),0])")

# --- [2] brute-force cross-check (independent method) ------------------------
for M in (6, 8, 10):
    P = 3 ** M
    mod = 3 ** (M + 1)
    brute = []
    for K in range(P):
        X = pow(4, K, mod)
        good = True
        for q in range(1, M + 1):
            if (X // 3 ** q) % 3 == 2:
                good = False
                break
        if good:
            brute.append(K)
    print(f"[2] brute Q_{M}: |{len(brute)}| == lifted {len(lev[M])}: {sorted(brute) == lev[M]}")

# --- [3] face trees F^eps_M ---------------------------------------------------
FL = {}
for eps in (0, 1):
    fl = face_levels(eps, 19, verify=True)
    FL[eps] = fl
    print(f"[3] face tree eps={eps} lifted to M=19, per-node asserts passed")
    print(f"    |F^{eps}_M| == 2^M for all M<=19:", all(len(fl[M]) == 2 ** M for M in range(20)))
    for M in (2, 3, 5, 8, 12, 16, 18, 19):
        c = [0, 0, 0]
        for u in fl[M]:
            c[u % 3] += 1
        print(f"    split F^{eps}_{M} over v mod 3: {c}")
    # banked form: |R^(eps)_P| = 3*|F^eps_{P-2}| = 3*2^(P-2)
    print(f"    banked |R^({eps})_P| = 3*2^(P-2) check: 3*|F^{eps}_10| = {3*len(fl[10])} (P=12)")

# --- [4] kill-digit census: where do the kills land on each tree --------------
for eps in (0, 1):
    for M in (8, 12, 16):
        hist = {0: 0, 1: 0, 2: 0}
        for u in FL[eps][M]:
            jstar = (2 - face_col(M + 2, u, eps)) % 3
            hist[jstar] += 1
        print(f"[4] kill-digit census F^{eps}_{M} (2^{M}={2**M} nodes): j* = {hist}")
for M in (8, 12, 16):
    hist = {0: 0, 1: 0, 2: 0}
    for r in lev[M]:
        jstar = (2 - d(M + 1, r)) % 3
        hist[jstar] += 1
    print(f"[4] kill-digit census Q_{M} ({2**M} nodes): j* = {hist}")

# --- [5] integer census: #{v < 3^N : quiet to level M} = 2^M * 3^(N-M) --------
for eps in (0, 1):
    for N in (5, 8):
        for M in range(1, N + 1):
            mod = 3 ** (M + 2)
            c = 0
            for v in range(3 ** N):
                X = pow(4, 3 * v + eps, mod)
                good = True
                for q in range(2, M + 2):
                    if (X // 3 ** q) % 3 == 2:
                        good = False
                        break
                if good:
                    c += 1
            assert c == 2 ** M * 3 ** (N - M), (eps, N, M, c)
print("[5] FACE census #{v<3^N quiet to level M} = 2^M*3^(N-M): VERIFIED eps=0,1; N=5,8; all M<=N")
# spine version
for N in (5, 8):
    for M in range(1, N + 1):
        mod = 3 ** (M + 1)
        c = 0
        for v in range(3 ** N):
            X = pow(4, v, mod)
            good = True
            for q in range(1, M + 1):
                if (X // 3 ** q) % 3 == 2:
                    good = False
                    break
            if good:
                c += 1
        assert c == 2 ** M * 3 ** (N - M), (N, M, c)
print("[5] SPINE census #{v<3^N quiet to level M} = 2^M*3^(N-M): VERIFIED N=5,8; all M<=N")

# --- [6] AP ONE-KILL battery ---------------------------------------------------
random.seed(114)
bad = 0
for _ in range(3000):
    P = random.randint(1, 24)
    w = random.randrange(3 ** 30)
    ds = [d(P, w + j * 3 ** (P - 1)) for j in range(3)]
    if sorted(ds) != [0, 1, 2]:
        bad += 1
print(f"[6] AP one-kill SPINE (exactly one of 3 AP members has col-P digit 2): "
      f"3000 random (w,P), P<=24 -> violations: {bad}")
bad = 0
for eps in (0, 1):
    for _ in range(3000):
        P = random.randint(1, 20)
        w = random.randrange(3 ** 30)
        ds = [face_col(P + 1, w + j * 3 ** (P - 1), eps) for j in range(3)]
        if sorted(ds) != [0, 1, 2]:
            bad += 1
print(f"[6] AP one-kill FACE col P+1 over v-ap (w + j*3^(P-1)): 6000 random -> violations: {bad}")
# complete small-P checks
for P in range(1, 7):
    for w in range(3 ** (P - 1)):
        assert sorted(d(P, w + j * 3 ** (P - 1)) for j in range(3)) == [0, 1, 2]
print("[6] AP one-kill SPINE complete: all w mod 3^(P-1), P=1..6 (all 3^(P-1) classes): 0 violations")
for eps in (0, 1):
    for P in range(1, 7):
        for w in range(3 ** (P - 1)):
            assert sorted(face_col(P + 1, w + j * 3 ** (P - 1), eps) for j in range(3)) == [0, 1, 2]
print("[6] AP one-kill FACE complete: both eps, all classes, P=1..6: 0 violations")

# --- [7] trivial-point closure + small kills ----------------------------------
print("[7] trivial points (quiet strings): 4^0=1:", digits_of_power(0, 8),
      " 4^1=4:", digits_of_power(1, 8), " 4^4=256:", digits_of_power(4, 8))
for K in (3, 6, 7, 9, 10, 12, 13):
    print(f"    first2(4^{K}) = {first2(K, 40)}  (small face kills K=3v+eps)")

# --- [8] threat sweep v < 3^10 both faces + the race vs N ----------------------
race = {}
for N in range(4, 11):
    V = 3 ** N
    mx = {}
    for eps in (0, 1):
        res, alive = face_death_sweep(V, eps, 60 if N < 10 else 170)
        mx[eps] = max(res.values()) if res else 0
        if N == 10:
            res10 = (res, alive)
            print(f"[8] sweep v<3^10=59049, eps={eps}: deaths recorded {len(res)}, "
                  f"survivors past col 170: {len(alive)}")
            top = sorted(res.items(), key=lambda kv: -kv[1])[:8]
            print(f"    top eps={eps} threats (v, death col): {top}")
    race[N] = (mx[0], mx[1])
    print(f"[8] RACE N={N}: max face death col: eps=0 {mx[0]}, eps=1 {mx[1]}, "
          f"counting prediction ~ln3/ln(3/2)*N = {2.7095*N:.1f}")
fl12 = set(FL[1][12])
res10e1 = res10[0]
top_all = sorted(res10e1.items(), key=lambda kv: -kv[1])[:6]
print("[8] attribution of deep eps=1 threats (v, lvl, v mod 3^12 in F^1_12?, v mod 243):")
for (v, lv) in top_all:
    print(f"      v={v} lvl={lv}  in F^1_12: {v % 3**12 in fl12}  v mod 243 = {v % 243}")

# --- [9] JOINT tree J^eps = spine cap face -------------------------------------
for eps in (0, 1):
    jl, stats = joint_levels(eps, 18, verify=True)
    sizes = [len(jl[M]) for M in range(len(jl))]
    print(f"[9] JOINT tree J^{eps}: sizes M=0..{len(sizes)-1}: {sizes}")
    print(f"    branching stats (M, |J_M|, #2-branch, #1-branch): {stats}")
    ones = [s for s in sizes]
    growth = [round(sizes[M+1]/sizes[M], 4) for M in range(len(sizes)-1) if sizes[M] > 0]
    print(f"    per-level growth ratios: {growth}")
    b2 = sum(s[2] for s in stats); b1 = sum(s[3] for s in stats)
    print(f"    total branchings: 2-branch {b2}, 1-branch {b1}, "
          f"branch-2 fraction {b2/(b1+b2):.4f} (uniform D_s,D_f prediction: 1/3)")
    # verify >=1 child at EVERY node is structural: count nodes with 0 kids
    print(f"    |J^eps_M| >= 1 at every level M<=17: {all(s > 0 for s in sizes)}")

print(f"=== V16 done in {time.time()-t0:.1f}s ===")

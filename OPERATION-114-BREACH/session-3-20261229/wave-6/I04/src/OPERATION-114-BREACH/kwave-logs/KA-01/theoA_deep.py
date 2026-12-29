#!/usr/bin/env python3
"""
KA-01 THEOREM A — deep verification: 10,000 RANDOM nodes of S1_t / S0_t at each level t = 17..24.
Random-node sampler: walk from the root r=1 (level 1); at each level pick uniformly among the
FERTILE children (fertility decided by DIRECT big-int digit computation d_{t+1}(f(child)), not by
any formula); final step picks ANY child (samples doomed nodes too). Then run the full battery
(a),(a'),(b),(b'),(c) at the sampled node. Seed fixed for reproducibility.
"""
import time, random

SEED = 1142025
T_LEVELS = list(range(17, 25))
N = 10000
POW3 = [3 ** k for k in range(28)]

def digit(X, p):
    return (X // POW3[p]) % 3

def quiet_mod(X, t):
    m = X % POW3[t]
    while m:
        if m % 3 == 2:
            return False
        m //= 3
    return True

def inv3(a):
    return 1 if a % 3 == 1 else 2

TREES = [("F1", lambda r: 4 * r * r * r, lambda r: 4 * r * r),
         ("F0", lambda r: r * r * r,     lambda r: r * r)]

random.seed(SEED)
t_start = time.time()
for name, f, coef in TREES:
    C = dict(nodes=0, child=0, a=0, a_surv=0, b=0, bp=0, c_one=0, c_mine=0,
             c_bank=0, c_bank0=0, walk=0, walk_onekill=0, mem=0)
    for T in T_LEVELS:
        t0 = time.time()
        for _ in range(N):
            r = 1
            for t in range(1, T - 1):
                fr, cr = f(r), coef(r)
                assert cr % 3 == 1
                digs = [digit(f(r + j * POW3[t]), t + 1) for j in range(3)]
                # walk invariant: exactly one killed child, digits form complete residue system
                assert sum(1 for d in digs if d == 2) == 1, ("walk kill", name, t, r, digs)
                assert sorted(digs) == [0, 1, 2], ("walk system", name, t, r, digs)
                C['walk'] += 1
                C['walk_onekill'] += 1
                fert = [j for j in range(3) if digs[j] != 2]
                r = r + random.choice(fert) * POW3[t]
            r = r + random.randrange(3) * POW3[T - 1]     # final child: fertile or doomed
            # sampled node r in S_T — battery
            assert 0 <= r < POW3[T] and r % 3 == 1
            assert quiet_mod(f(r), T), ("membership", name, T, r)
            C['mem'] += 1
            fr, cr = f(r), coef(r)
            assert cr % 3 == 1
            D, dt = digit(fr, T + 1), digit(fr, T)
            M1, M2 = POW3[T + 1], POW3[T + 2]
            digs, surv = [], []
            for j in range(3):
                c = r + j * POW3[T]
                fc = f(c)
                C['child'] += 1
                assert (fc - fr) % M1 == 0, ("a", name, T, r, j)          # (a) mod 3^{T+1}
                C['a'] += 1
                assert (fc - fr - cr * j * POW3[T + 1]) % M2 == 0, ("bp", name, T, r, j)  # (b')
                C['bp'] += 1
                dj = digit(fc, T + 1)
                assert dj == (D + cr * j) % 3, ("b", name, T, r, j)       # (b)
                C['b'] += 1
                digs.append(dj)
                surv.append(quiet_mod(fc, T + 1))
            pred = (dt != 2)
            assert all(surv) == pred and any(surv) == pred, ("a'", name, T, r)  # (a')
            C['a_surv'] += 1
            kills = [j for j in range(3) if digs[j] == 2]
            assert len(kills) == 1, ("c-one", name, T, r, digs)           # (c)
            C['c_one'] += 1
            assert kills[0] == (2 - D) * inv3(cr) % 3, ("c-mine", name, T, r)
            C['c_mine'] += 1
            if kills[0] == (-D) * inv3(cr) % 3:
                C['c_bank'] += 1
            if (-D) * inv3(cr) % 3 == [j for j in range(3) if digs[j] == 0][0]:
                C['c_bank0'] += 1
            C['nodes'] += 1
        print(f"[{name}] t={T}: {N} random nodes verified  [{time.time()-t0:.1f}s]", flush=True)
    print(f"[{name}] TOTALS: {C}", flush=True)
print(f"elapsed {time.time()-t_start:.1f}s")
print("DEEP VERIFICATION PASSED: (a)(a')(b)(b')(c) on 2x8x10000 random nodes, t=17..24, ZERO failures")

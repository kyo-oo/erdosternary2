#!/usr/bin/env python3
# KG-11 (Operation 114): THE DEPENDENT-STRING ANALYSIS.
# The quiet-events {4^e quiet} for different e are NOT independent; the exact
# dependence structure (period law + odometer + string bijection) is measured here.
# Everything big-int / modular exact; floats only in the labeled correlation fit.

import math

def digits3(X):
    d = []
    while X:
        d.append(X % 3)
        X //= 3
    return d

def quiet_bigint(e):
    return all(t <= 1 for t in digits3(1 << (2 * e)))

def quiet_mod(e, D):
    """4^e quiet mod 3^D (all digits 0..D-1 <= 1)"""
    M = 3 ** D
    x = pow(4, e, M)
    for p in range(D):
        if (x // 3 ** p) % 3 == 2:
            return False
    return True

# ---- [S1] re-verify the observed quiet set, two methods, e <= 3000 ----------
qs1 = [e for e in range(0, 3001) if quiet_bigint(e)]
qs2 = [e for e in range(0, 3001) if quiet_mod(e, 3 * (1 << (2 * e)).bit_length())]
assert qs1 == qs2 == [0, 1, 4], (qs1, qs2)
print(f"[S1] quiet(4^e) <=> e in {{0,1,4}} re-verified e<=3000, two methods (bigint digits; modular chain): PASS")

# ---- [S2] the exact class identity + face split + decomposition ------------
print("\n[S2] string-bijection class counts (direct modular sweeps):")
for D in range(2, 10):
    per = 3 ** (D - 1)
    cnt = sum(1 for e in range(per) if quiet_mod(e, D))
    f0 = sum(1 for e in range(per) if e % 3 == 0 and quiet_mod(e, D))
    f1 = sum(1 for e in range(per) if e % 3 == 1 and quiet_mod(e, D))
    f2 = sum(1 for e in range(per) if e % 3 == 2 and quiet_mod(e, D))
    # decomposition: fully quiet in range vs long quiet
    full = sum(1 for e in range(per) if quiet_mod(e, D) and (1 << (2 * e)) < 3 ** D)
    long = cnt - full
    ok = (cnt == 2 ** (D - 1)) and (f0 == f1 == 2 ** (D - 2)) and (f2 == 0) and (full + long == cnt)
    print(f"    D={D}: #quiet(classes mod 3^{D-1}) = {cnt} = 2^{D-1} | faces (0,1,2) = ({f0},{f1},{f2})"
          f" | fully-quiet-in-window {full} + long-quiet {long} = {cnt}  {'OK' if ok else 'FAIL'}")
    assert ok

# ---- [S3] zero-variance block counts ---------------------------------------
print("\n[S3] block exactness: any window of 3^T consecutive e has EXACTLY 2^T quiet-through-(T+1):")
for T in range(1, 7):
    W = 3 ** T
    for start in [0, 1, W // 2 + 1, W + 7, 2 * W + 123, 10 * W + 999]:
        c = sum(1 for e in range(start, start + W) if quiet_mod(e, T + 1))
        assert c == 2 ** T, (T, start, c)
    print(f"    T={T}: 6 windows of 3^{T} (random alignments): each EXACTLY 2^{T} = {2**T}  OK")

# ---- [S4] pair correlations: the (3/2)^v3(h) shared-prefix law -------------
print("\n[S4] pair correlation rho(h) = P(e,e+h both quiet)/P_ind at depth D (full-period counts):")
for D in (6, 7, 8):
    per = 3 ** (D - 1)
    p = 2 ** (D - 1) / per
    ind = p * p
    quiet = [quiet_mod(e, D) for e in range(per)]
    print(f"  D={D} (period {per}):")
    worst = []
    for h in range(1, per):
        nb = sum(1 for e in range(per) if quiet[e] and quiet[(e + h) % per])
        rho = (nb / per) / ind
        k = 0
        hh = h
        while hh % 3 == 0:
            k += 1
            hh //= 3
        pred = (1.5) ** k
        worst.append((abs(math.log(rho / pred)), h, k, rho, pred, nb))
        if h == 1 or h == 3 or h == 9 or h == 27 or h == 81:
            print(f"    h={h:>4} v3={k}: both-quiet={nb:>6}  rho={rho:.4f}  pred (3/2)^{k}={pred:.4f}  ratio={rho/pred:.4f}")
    worst.sort(reverse=True)
    mx = worst[0]
    # unit-lag correlation factor C(m) at m = D-1:
    nb1 = sum(1 for e in range(per) if quiet[e] and quiet[(e + 1) % per])
    C = (nb1 / per) / ind
    print(f"    unit-lag (h=1) factor C(m={D-1}) = {C:.4f}; max |log(rho/pred)| over all h: "
          f"{mx[0]:.4f} at h={mx[1]} (v3={mx[2]}, rho={mx[3]:.3f}, pred={mx[4]:.3f})")

# ---- [S5] the retreat-chain boost (dependence concentrated on chains) -----
print("\n[S5] retreat chains: e = 4 + k*3^t shares the quiet prefix of 4 (infinite path):")
print("     exact chain densities (quiet through D among e ≡ 4 mod 3^t) vs boost (3/2)^t:")
for t in (1, 2, 3, 4):
    for D in (t + 4, t + 6):
        per = 3 ** (D - 1)
        chain = [e for e in range(per) if e % (3 ** t) == 4 % (3 ** t)]
        nb = sum(1 for e in chain if quiet_mod(e, D))
        dens_chain = nb / len(chain)
        dens_back = 2 ** (D - 1) / per
        print(f"    t={t} D={D}: chain density {nb}/{len(chain)} = {dens_chain:.5f} "
              f"vs background {dens_back:.5f}; boost = {dens_chain/dens_back:.4f} (pred (3/2)^{t} = {(1.5)**t:.4f})")

print("\nKG11_DEP: ALL CHECKS DONE")

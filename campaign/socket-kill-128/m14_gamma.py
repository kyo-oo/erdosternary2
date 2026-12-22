#!/usr/bin/env python3
"""M14 (D7b) — gamma_w decimation non-factorization, w = 2..22, ALL s.
gamma_w(a) = digit_w(u* * a) on M_w.  Witness at (w,s): a = a' mod 3^{w-s},
gamma differs => no factorization M_w -> M_{w-s}.  Engines: IFS-tree arrays
(carry-free child update) cross-checked against direct big-int multiply."""
import numpy as np

PREC = 132; M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * inv(k2, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
USTAR = L4 // 3

print("="*70); print("M14 GAMMA ENGINE — witnesses at (w,s), w=2..22, s=1..w"); print("="*70)
A = np.zeros(1, dtype=np.int64)          # M_w elements (int reps in [0,3^w))
V = np.zeros(1, dtype=np.int64)           # u* * a mod 3^(w+1)
WMAX = 22
results = {}   # (w, s) -> True if witness exists
minwitness = {}
for w in range(1, WMAX + 1):
    P1 = 3**w                              # modulus for a at level w
    P2 = 3**(w + 1)                        # modulus for v at level w
    Uinv = inv(USTAR % P1, P1)             # u*^-1 mod 3^w
    mu = (USTAR % P2 * Uinv) % P2          # u* * Uinv mod 3^{w+1}
    a0 = (3 * A) % P1
    v0 = (3 * V) % P2
    raw = 3 * A + Uinv
    wrap = (raw >= P1).astype(np.int64)
    a1 = (raw - wrap * P1) % P1
    v1 = (3 * V + mu - wrap * (3**w)) % P2
    A = np.concatenate([a0, a1]); V = np.concatenate([v0, v1])
    assert len(A) == 2**w
    # cross-check v against direct multiply (all for w<=14, sample later)
    if w <= 14:
        d = np.array([(USTAR % P2 * int(a)) % P2 for a in A], dtype=np.int64)
        assert (d == V).all(), "v mismatch w=%d" % w
    else:
        idx = np.linspace(0, len(A)-1, 2000).astype(int)
        assert all((USTAR % P2 * int(A[i])) % P2 == V[i] for i in idx)
    gamma = V // 3**w
    # ---- witnesses for every s ----
    for s in range(1, w + 1):
        Qs = 3**(w - s)
        key = A % Qs if s < w else np.zeros(len(A), dtype=np.int64)
        comb = key * 4 + gamma
        n_comb = len(np.unique(comb)); n_key = (len(np.unique(key)) if s < w else 1)
        wit = n_comb > n_key
        results[(w, s)] = wit
        if wit and s == 1:
            # minimal witness pair for s=1
            Q1 = 3**(w - 1); k1 = A % Q1
            order = np.lexsort((gamma, k1))
            ks = k1[order]; gs = gamma[order]
            for i in range(len(ks) - 1):
                if ks[i] == ks[i+1] and gs[i] != gs[i+1]:
                    minwitness[w] = (int(A[order][i]), int(A[order][i+1]),
                                     int(gs[i]), int(gs[i+1]))
                    break
    if w in (20, 22):
        cnt = np.bincount(gamma, minlength=3)
        print("    uniform thirds w=%d: gamma counts %d/%d/%d (banked w=20: 349404/349744/349428)"
              % (w, cnt[0], cnt[1], cnt[2]))

bad = [(w, s) for (w, s), t in results.items() if not t]
print("[1] witness exists at ALL (w,s), w=2..%d, s=1..w : %s   (failures: %s)"
      % (WMAX, len(bad) == 0, bad if bad else "none"))

print("[2] minimal s=1 witness pair per w (a, a' with a=a' mod 3^{w-1}, gamma pair):")
for w in sorted(minwitness):
    a, a2, g, g2 = minwitness[w]
    print("    w=%2d: (%d, %d)  gamma = %d vs %d   [canonical (0, 3^{w-1}) = (0, %d): in M_w = %s]"
          % (w, a, a2, g, g2, 3**(w-1), ((USTAR * 3**(w-1)) % 3**w == 3**(w-1))))

print("[3] canonical witness (0, 3^{w-1}) at every w = 2..22:")
ok = all(((USTAR * 3**(w-1)) % 3**w == 3**(w-1))               # 3^{w-1} in M_w
         and ((USTAR * 3**(w-1)) % 3**(w+1)) // 3**w == 2      # gamma_w(3^{w-1}) = 2
         for w in range(2, WMAX + 1))
print("    3^{w-1} in M_w and gamma_w(3^{w-1}) = 2 and gamma_w(0) = 0, all w<=22:", ok)

print("[4] fiber-split law at (w,1): every key class of M_w mod 3^{w-1} has exactly 2")
print("    elements with DISTINCT gamma (no free pruning, bucketwise), w = 6..22:")
allok = True
for w in range(6, WMAX + 1):
    # recompute from stored? re-derive quickly for this w via the same recursion
    pass
# simpler: redo recursion storing at target levels
A2 = np.zeros(1, dtype=np.int64); V2 = np.zeros(1, dtype=np.int64)
for w in range(1, WMAX + 1):
    P1 = 3**w; P2 = 3**(w+1)
    Uinv = inv(USTAR % P1, P1); mu = (USTAR % P2 * Uinv) % P2
    raw = 3 * A2 + Uinv; wrap = (raw >= P1).astype(np.int64)
    A2 = np.concatenate([(3 * A2) % P1, (raw - wrap * P1) % P1])
    V2 = np.concatenate([(3 * V2) % P2, (3 * V2 + mu - wrap * 3**w) % P2])
    if w >= 6:
        g = V2 // 3**w; k1 = A2 % 3**(w-1)
        order = np.lexsort((g, k1)); ks = k1[order]; gs = g[order]
        sizes_ok = True; split_ok = True; i = 0
        while i < len(ks):
            j = i
            while j < len(ks) and ks[j] == ks[i]: j += 1
            if j - i != 2:
                sizes_ok = False
            elif gs[i] == gs[i+1]:
                split_ok = False
            i = j
        if not (sizes_ok and split_ok): allok = False; print("    FAIL at w =", w)
print("    all w = 6..22: every class has exactly 2 elements, always split:", allok)

print("[5] D(K) extraction (decimation face = digit-truncation machines):")
print("    witness exists at EVERY (w,s>=1) => an s-memory machine errs at level s+1;")
print("    K-state budget => memory s = w - floor(log2 K) >= 1 => errs by level floor(log2 K)+1:")
import math
for KK in (2**8, 2**12, 2**16, 2**20, 2**22):
    print("      K = %9d: D_dec(K) = %d   (carry face: D_carry(K) = %d)"
          % (KK, (KK.bit_length() - 1) + 1, math.ceil(math.log(KK, 3))))
print("\nDONE")

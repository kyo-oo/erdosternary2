#!/usr/bin/env python3
# KA-07 TASK 2: exact threshold T(X) = min{j>=1 : X*(3^j+1)^3 quiet} for synthetic
# quiet X of spans M = 5..40, several X per M, all classes:
#   (a) "core-like": b_0=b_1=1, b_{M-1}=1, middle random (mimics mod-9 cube structure)
#   (b) "sparse" adversarial: X = 1 + 3 + 3^(M-1)  (support {0,1,M-1})
#   (c) "b0only": b_0=1, b_1=0 random middle
#   (d) "b0zero": b_0=0 (e.g. X = 3 + 3^(M-1), support {1,M-1})
# Also: theorem receipts (Part ii: j=s -> exactly one 2 at col 3s; Part iii columns),
# the masking counterexample B=4 -> 256 = 100111_3 quiet at j=1, and T <= M+1 always.

import random

def tdigs(X):
    if X == 0:
        return [0]
    ds = []
    while X:
        ds.append(X % 3)
        X //= 3
    return ds

def quiet(X):
    return all(d <= 1 for d in tdigs(X))

def twos(X):
    return [p for p, d in enumerate(tdigs(X)) if d == 2]

def T_of(X, jmax):
    for j in range(1, jmax + 1):
        if quiet(X * (3**j + 1)**3):
            return j
    return None

def from_digits(digs):
    return sum(d * 3**p for p, d in enumerate(digs))

# ---------- masking counterexample ----------
B4 = 4
print("=== masking counterexample: B = 4 (= 4*1^3, F1 core c=1 block, s=2, b_0=b_1=1) ===")
print("digits(4) =", tdigs(4), "  4*(3+1)^3 = 256, ternary:", tdigs(256), " quiet:", quiet(256))
print("=> at j=1: copies 3,4 coincide at offset 3, copy 2 also covers col 3 (s=2):")
print("   tallies col3 = b_1 + b_0 + b_0 = 3 -> carry chains MASK the 2. T(4) =", T_of(4, 10))
print("   (law T = s+1 = 3 FAILS here: masking needs j < ceil((s+1)/2) = 2)")
print()

# ---------- main sweep ----------
corelike = {}   # M -> list of T
sparse = {}
b0only = {}
b0zero = {}
receipts_part2 = 0     # j=s: exactly one 2 at 3s
receipts_part3 = 0     # j in {s-3..s-1}: predicted forced columns present
M_list = list(range(5, 41))
for M in M_list:
    corelike[M] = []
    sparse[M] = []
    b0only[M] = []
    b0zero[M] = []
    for seed in range(5):
        rng = random.Random(1000 * M + seed)
        # (a) core-like
        digs = [1, 1] + [rng.randint(0, 1) for _ in range(M - 3)] + [1]
        X = from_digits(digs)
        s = len(tdigs(X))
        assert s == M and quiet(X) and digs[0] == 1 and digs[1] == 1 and digs[M-1] == 1
        # Part ii receipt: at j=s exactly one 2, at column 3s
        S = X * (3**s + 1)**3
        assert twos(S) == [3 * s], ("part2 fail", M, seed, twos(S))
        receipts_part2 += 1
        # Part iii receipts: j = s-3, s-2, s-1 forced columns (M>=8 for s-3>=5)
        if M >= 8:
            for j, forced in ((s-3, [s-1]), (s-2, [s-1, 2*s-2]), (s-1, [2*s-1, 3*s-2])):
                Sj = X * (3**j + 1)**3
                tj = twos(Sj)
                for c in forced:
                    assert c in tj, ("part3 fail", M, seed, j, c, tj)
                receipts_part3 += 1
        T = T_of(X, s + 1)
        assert T is not None, ("no clean j <= s+1?!", M, seed)   # theorem Part i
        corelike[M].append(T)
        # (c) b_0=1, b_1=0
        digs = [1, 0] + [rng.randint(0, 1) for _ in range(M - 3)] + [1]
        X = from_digits(digs)
        assert quiet(X) and len(tdigs(X)) == M
        b0only[M].append(T_of(X, M + 1))
        # (d) b_0=0 variants: support {1, M-1} and {0->no} random with b_0=0,b_1=1
        digs = [0, 1] + [rng.randint(0, 1) for _ in range(M - 3)] + [1]
        X = from_digits(digs)
        assert quiet(X) and len(tdigs(X)) == M
        b0zero[M].append(T_of(X, M + 1))
    # (b) sparse adversarial
    X = 1 + 3 + 3**(M - 1)
    assert quiet(X) and len(tdigs(X)) == M
    sparse[M].append(T_of(X, M + 1))

print("=== SWEEP M = 5..40 (36 span values), 5 X per class per M ===")
print("%4s | %-22s | %-22s | %-22s | %-22s" % ("M", "corelike T (5 Xs)", "sparse T", "b0only T (5 Xs)", "b0zero T (5 Xs)"))
n_corelike_ok = 0
for M in M_list:
    cl = corelike[M]
    ok = all(t == M + 1 for t in cl)
    n_corelike_ok += sum(1 for t in cl if t == M + 1)
    print("%4d | %-22s | %-22s | %-22s | %-22s   %s"
          % (M, cl, sparse[M], b0only[M], b0zero[M], "T=M+1 OK" if ok else "<-- core-like EXCEPTION"))
print()
tot_corelike = 5 * len(M_list)
print("core-like: %d/%d have T = M+1 exactly" % (n_corelike_ok, tot_corelike))
sp_exc = [(M, sparse[M][0]) for M in M_list if sparse[M][0] != M + 1]
print("sparse X=1+3+3^(M-1): T != M+1 for M in %s (count %d/36)" %
      ([m for m, t in sp_exc], len(sp_exc)))
b0o_exc = [(M, t) for M in M_list for t in b0only[M] if t != M + 1]
print("b0only (b_1=0): T != M+1 count %d/%d, examples %s" %
      (len(b0o_exc), tot_corelike, b0o_exc[:8]))
b0z_exc = [(M, t) for M in M_list for t in b0zero[M] if t != M + 1]
print("b0zero (b_0=0): T != M+1 count %d/%d, examples %s" %
      (len(b0z_exc), tot_corelike, b0z_exc[:8]))
print()
print("theorem receipts: Part ii (j=s -> exactly one 2 at col 3s): %d checks" % receipts_part2)
print("                   Part iii (forced columns at j=s-3,s-2,s-1): %d checks" % receipts_part3)

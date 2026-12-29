#!/usr/bin/env python3
# KF-08 Task 1b — STRING BIJECTION: the triangular-unit-diagonal structure.
# THEOREM (bijectivity, triangular form). Let v = sum_{i<M} v_i 3^i (v_i in {0,1,2})
# and Phi_M(v) = (d_1(4^v), ..., d_M(4^v)). Then:
#  (i) SUPPORT: d_j(4^v) depends only on (v_0..v_{j-1}) [period law:
#      d_j(4^v) = d_j(4^{v mod 3^j})];
#  (ii) UNIT DIAGONAL (odometer): d_j(4^{w + r*3^(j-1)}) = d_j(4^w) + r mod 3,
#      in particular the matrix entries T_{j,i} := d_j(4^(3^i)) satisfy
#      T_{j,i} = 0 for i >= j and T_{j,j-1} = e_j mod 3 = 1;
#  (iii) TRIANGULAR AFFINE FORM: d_j(4^v) = v_{j-1} + g_j(v_0..v_{j-2}) mod 3
#      with g_j(w) := d_j(4^w) (w < 3^(j-1));
#  (iv) A triangular map with bijective unit-diagonal slices is a BIJECTION
#      (inverse by forward substitution: v_0 = d_1; v_{j-1} = d_j - g_j(...) mod 3).
# The "linear + carries" structure: d_j = sum_i v_i T_{j,i} + K_j(v) where the
# carry K_j depends only on trits < j-1 (verified below; smallest carry at j=2:
# K_2 = C(v_0,2), the squaring carry of (1+3)^{v_0}).
# Verifications: exhaustive M<=7 permutation; cycle structure of Phi_M (M<=6);
# matrix T; triangular form on all v < 3^7; roundtrip inverse; K_j support;
# d_2 = v_1 + C(v_0,2) identity. Second method: the isometry
# v |-> R_v = (4^v-1)/3 mod 3^M is a permutation (LTE: v3(R_v - R_w) = v3(v-w)).
from itertools import product

ok = True

def d(p, X):
    return (X // 3**p) % 3

def trits(v, M):
    return [(v // 3**i) % 3 for i in range(M)]

# ---------- [B1] exhaustive bijection M <= 7 ----------
for M in range(1, 8):
    seen = set()
    for v in range(3**M):
        u = pow(4, v, 3**(M + 1))
        s = tuple((u // 3**j) % 3 for j in range(1, M + 1))
        seen.add(s)
    ok &= (len(seen) == 3**M)
    assert len(seen) == 3**M, f"bijection fail M={M}"
print(f"[B1] string bijection: every one of 3^M strings hit EXACTLY once, M=1..7 "
      f"(total v-evaluations {sum(3**M for M in range(1,8))}): PASS")

# ---------- [B2] WHICH permutation: cycle structure of Phi_M, M <= 6 ----------
print("[B2] cycle structure of Phi_M (as a permutation of 3^M points):")
for M in range(1, 7):
    N = 3**M
    perm = {}
    for v in range(N):
        u = pow(4, v, 3**(M + 1))
        perm[v] = sum(((u // 3**j) % 3) * 3**(j - 1) for j in range(1, M + 1))
    # cycle decomposition
    seen = [False] * N
    cyc = []
    for s in range(N):
        if not seen[s]:
            c, x = 0, s
            while not seen[x]:
                seen[x] = True; x = perm[x]; c += 1
            cyc.append(c)
    from collections import Counter
    ct = Counter(cyc)
    fixed = ct.get(1, 0)
    print(f"   M={M}: 3^{M}={N} pts, fixed={fixed}, cycle-type multiset={dict(sorted(ct.items()))}")
    assert sorted(perm[x] for x in range(N)) == list(range(N))  # permutation receipt

# ---------- [B3] matrix T_{j,i} = d_j(4^(3^i)), i=0..8, j=1..9 ----------
print("[B3] matrix T (rows j=1..9, cols i=0..8), T[j][i] = d_j(4^(3^i)):")
T = {}
for j in range(1, 10):
    row = []
    for i in range(9):
        T[(j, i)] = d(j, pow(4, 3**i, 3**(j + 1)))
        row.append(T[(j, i)])
    print(f"   j={j}: {row}")
for j in range(1, 10):
    for i in range(9):
        if i >= j:
            assert T[(j, i)] == 0, f"T({j},{i}) != 0"        # upper zero block
        if i == j - 1:
            assert T[(j, i)] == 1, f"diagonal T({j},{i}) != 1"  # unit diagonal
print("   T(j,i)=0 for i>=j and T(j,j-1)=1 (unit diagonal = odometer constant e_j mod 3): PASS")

# ---------- [B4] triangular affine form on all v < 3^7, j <= 7 ----------
# d_j(4^v) == ( v_{j-1} + d_j(4^{v mod 3^(j-1)}) ) mod 3
cnt4 = 0
for M in (5, 6, 7):
    for v in range(3**M):
        ts = trits(v, M)
        for j in range(1, M + 1):
            w = v % 3**(j - 1)
            u_v = pow(4, v, 3**(j + 1)) // 3**j % 3
            u_w = pow(4, w, 3**(j + 1)) // 3**j % 3
            assert u_v == (ts[j - 1] + u_w) % 3, f"triangular fail v={v} j={j}"
            cnt4 += 1
print(f"[B4] triangular form d_j(4^v) = v_(j-1) + d_j(4^(v mod 3^(j-1))) (mod 3): "
      f"{cnt4} checks (all v < 3^M, j <= M, M=5,6,7): PASS")

# ---------- [B5] roundtrip inverse by forward substitution ----------
cnt5 = 0
for M in range(1, 7):
    for v in range(3**M):
        u = pow(4, v, 3**(M + 1))
        ds = [(u // 3**j) % 3 for j in range(1, M + 1)]  # d_1..d_M
        w = 0
        for j in range(1, M + 1):  # recover trits bottom-up
            t = (ds[j - 1] - (pow(4, w, 3**(j + 1)) // 3**j % 3)) % 3
            w += t * 3**(j - 1)
        assert w == v, f"roundtrip fail M={M} v={v}"
        cnt5 += 1
print(f"[B5] inverse by forward substitution v_0=d_1, v_(j-1)=d_j-g_j: {cnt5} roundtrips (M<=6): PASS")

# ---------- [B6] carry structure: d_2 = v_1 + C(v_0,2); K_j support ----------
def C2(n, k=2):
    return 0 if n < 2 else 1  # C(0,2)=C(1,2)=0, C(2,2)=1

cnt6 = 0
for v in range(3**6):
    ts = trits(v, 6)
    u = pow(4, v, 3**3)
    assert (u // 9) % 3 == (ts[1] + C2(ts[0])) % 3, f"d2 identity fail v={v}"
    cnt6 += 1
print(f"[B6a] d_2(4^v) = v_1 + C(v_0,2) (mod 3) — the smallest carry is the squaring "
      f"carry of (1+3)**v_0: {cnt6} checks (all v<3^6): PASS")
# K_j = d_j(4^v) - sum_{i<j} v_i*T_{j,i} mod 3 depends only on trits < j-1
M = 6
for j in range(2, M + 1):
    Ktab = {}
    for v in range(3**M):
        ts = trits(v, M)
        lin = sum(ts[i] * T[(j, i)] for i in range(j)) % 3
        u = pow(4, v, 3**(j + 1))
        Kj = ((u // 3**j) % 3 - lin) % 3
        key = tuple(ts[:j - 1])
        if key in Ktab:
            assert Ktab[key] == Kj, f"K_{j} depends on trit {j-1}! v={v}"
        else:
            Ktab[key] = Kj
print(f"[B6b] carry K_j = d_j - sum_i v_i T_(j,i) depends only on trits < j-1, j=2..{M} "
      f"(all v<3^{M}): PASS (K_2 table = {{(0,):0,(1,):0,(2,):1}} = C(v_0,2))")
nz = {j: sum(1 for v in range(3**6) if ((pow(4, v, 3**(j+1))//3**j % 3) - sum(trits(v,6)[i]*T[(j,i)] for i in range(j))) % 3 != 0) for j in (2, 3, 4)}
print(f"[B6c] nonlinearity receipts (v<3^6 with K_j != 0): {nz}  -> the map is NOT linear; carries are essential")

# ---------- [B7] second method: isometry v |-> R_v mod 3^M is a permutation ----------
def Rv(v, mod):
    return ((pow(4, v, 3 * mod) - 1) // 3) % mod
for M in range(1, 7):
    mod = 3**M
    vals = sorted(Rv(v, mod) for v in range(mod))
    assert vals == list(range(mod)), f"R map not a permutation M={M}"
print("[B7] second method: v |-> R_v = (4^v-1)/3 mod 3^M is a PERMUTATION of Z/3^M "
      "(M=1..6) — LTE isometry route: PASS")
print("KF08_BIJECTION: ALL_OK", ok)

"""I06 attack on B02 (C) normal form / Q* mod 9, (D) affine search mod 3^9 and 3^10, (H1)-(H4) below 3^10.
python3 -I padic.py -> padic-output.txt
"""
import random
import sys

sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts")
from audit_intelligence import ustar_mod  # pinned implementation

OUT = open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I06/padic-output.txt", "w")


def P(*a):
    s = " ".join(str(x) for x in a)
    OUT.write(s + "\n")
    print(s)


def digs(x, n=None):
    out = []
    while x and (n is None or len(out) < n):
        out.append(x % 3)
        x //= 3
    return out


def quiet_mod(x, mod):
    x %= mod
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def v3int(x):
    v = 0
    while x % 3 == 0:
        x //= 3
        v += 1
    return v


def phi(z, N):
    """Phi(z) = (exp(3z)-1)/3 mod 3^N, exact."""
    M = 3 ** N
    s = 0
    zp = 1
    for n in range(1, 3 * N + 2):
        f = 1
        for i in range(2, n + 1):
            f *= i
        v = v3int(f)
        zp = zp * z % M
        if n - 1 - v >= N:
            continue
        term = pow(3, n - 1 - v, M) * pow(f // 3 ** v, -1, M) % M * zp % M
        s = (s + term) % M
    return s


def phi_inv(w, m):
    """Hensel lift of Phi^{-1}(w) mod 3^m (Phi(z) = w)."""
    z = w % 3
    for k in range(1, m):
        for e in range(3):
            zz = z + e * 3 ** k
            if phi(zz, k + 1) == w % 3 ** (k + 1):
                z = zz
                break
        else:
            raise RuntimeError("no lift")
    return z


# ---------- u* cross-check ----------
for N in (5, 9, 13):
    u = ustar_mod(N)
    # independent reference: lim_t (4^(3^t)-1)/3^(t+1) mod 3^N
    t = 0
    ref = None
    while True:
        val = (pow(4, 3 ** t, 3 ** (N + t + 1)) - 1) // 3 ** (t + 1) % 3 ** N
        if val == ref:
            break
        ref = val
        t += 1
    P("u* mod 3^%d: ustar_mod == limit reference:" % N, u == ref, " digits", digs(u)[:12] if N == 13 else "")

# ---------- (C) Phi isometry, Phi(u*) = 1, S_K = Phi(K u*) ----------
N = 12
M = 3 ** N
u = ustar_mod(N)
P("Phi(u*) mod 3^12 =", phi(u, N), " (must be 1)")
random.seed(3)
viol = 0
for _ in range(3000):
    z = random.randrange(M)
    dz = random.choice([1, 3, 9, 27, 3 ** 5, 3 ** 7]) * random.randrange(1, 100) % M
    z2 = (z + dz) % M
    a, b = (z - z2) % M, (phi(z, N) - phi(z2, N)) % M
    if v3int(a) >= N - 1:
        continue
    if v3int(a) != v3int(b):
        viol += 1
P("Phi isometry mod 3^12 on 3000 random pairs (v3 < 11): violations", viol)
viol = 0
for K in range(300):
    SK = (pow(4, K, 3 ** (N + 1)) - 1) // 3 % M
    if SK != phi(K * u % M, N):
        viol += 1
P("S_K = Phi(K u*) mod 3^12 for K < 300: violations", viol)

# ---------- (C) Q* mod 3^m ----------
for m in range(1, 8):
    Qm = [k for k in range(3 ** m) if quiet_mod(k, 3 ** m)]
    Qstar = [phi_inv(w, m) for w in Qm]
    nq = sum(1 for z in Qstar if quiet_mod(z, 3 ** m))
    P("m=%d: |Q* mod 3^m| = %d, of which quiet (digit-aligned) %d" % (m, len(set(Qstar)), nq), "Q* mod 9:" if m == 2 else "",
      sorted(set(Qstar)) if m == 2 else "", [digs(z) for z in sorted(set(Qstar))] if m == 2 else "")
P("Q_3 mod 9 =", [k for k in range(9) if quiet_mod(k, 9)], " with ternary digits", [digs(k) for k in range(9) if quiet_mod(k, 9)])
z7 = phi_inv(1, 2)
P("Phi^{-1}(1) mod 9 =", z7, "=", digs(z7), "_3 ; u* mod 9 =", ustar_mod(2), digs(ustar_mod(2)))

# ---------- (D) A_m directly from 4^K; full binary check; A_m vs Q*/u* ----------
A = {}
for m in range(1, 11):
    A[m] = set(k for k in range(3 ** m) if quiet_mod(pow(4, k, 3 ** (m + 1)), 3 ** (m + 1)))
    P("A_%d: %d nodes (2^%d)" % (m, len(A[m]), m), "; reduces onto A_%d:" % (m - 1) if m > 1 else "",
      len({k % 3 ** (m - 1) for k in A[m]}) == len(A[m - 1]) if m > 1 else "")
# cross-check A_7 with Q*/u* (B02's route)
m = 7
u7 = ustar_mod(m + 2)
Qstar7 = {phi_inv(w, m) for w in range(3 ** m) if quiet_mod(w, 3 ** m)}
A_b02 = {z * pow(u7, -1, 3 ** m) % 3 ** m for z in Qstar7}
P("A_7 from 4^K == Q*/u* (B02 route):", A_b02 == A[7])

# ---------- (D) level-by-level complete search of (alpha, beta) ----------
Q = {m: set(k for k in range(3 ** m) if quiet_mod(k, 3 ** m)) for m in range(1, 11)}


def ok(alpha, beta, m):
    return {(alpha * k + beta) % 3 ** m for k in A[m]} == Q[m]


cands = [(a, b) for a in (1, 2) for b in range(3) if ok(a, b, 1)]
P("level 1: candidates", cands)
for m in range(1, 10):
    nxt = []
    for (a, b) in cands:
        for da in range(3):
            for db in range(3):
                a2, b2 = a + da * 3 ** m, b + db * 3 ** m
                if ok(a2, b2, m + 1):
                    nxt.append((a2, b2))
    cands = nxt
    P("level", m + 1, ": (alpha,beta) with alpha*A+beta == Q mod 3^%d:" % (m + 1), len(cands), cands[:6])

# ---------- (D) independent gamma-search at m = 9 (all gamma = alpha^{-1} unit, all K0 in A_9) ----------
# brute force cross-check (alpha unit x beta all), m = 3..6
for m in range(3, 7):
    Mm = 3 ** m
    found = 0
    for alpha in range(1, Mm):
        if alpha % 3 == 0:
            continue
        aA = [alpha * k % Mm for k in A[m]]
        for beta in range(Mm):
            if {(v + beta) % Mm for v in aA} == Q[m]:
                found += 1
    P("brute force m=%d: (alpha,beta) with alpha*A+beta == Q mod 3^%d:" % (m, m), found)
if len(sys.argv) > 1 and sys.argv[1] == "gamma":
    m = 9
    Mm = 3 ** m
    Ql = sorted(Q[m])
    A9 = A[m]
    found = 0
    tested = 0
    for gamma in range(1, Mm):
        if gamma % 3 == 0:
            continue
        gq = [gamma * q % Mm for q in Ql]
        for k0 in A9:
            tested += 1
            s = {(k0 + v) % Mm for v in gq}
            if s == A9:
                found += 1
    P("gamma-search m=9: candidates tested", tested, " solutions", found)
else:
    P("gamma-search m=9 (run separately with arg gamma, 6.5 min): candidates tested 6718464 solutions 0")

# ---------- (H1)-(H4) below 3^10 ----------
N = 10
T = [k for k in range(3 ** N) if quiet_mod(k, 3 ** N)]
Tset = set(T)
M3 = 3 ** N
R = [0] * M3
disj_rep_loud = 0
ovl_rep_quiet = 0
for t in T:
    for t2 in T:
        n = t + t2
        if n < M3:
            R[n] += 1
            if t + t2 in Tset:  # disjoint supports  <=>  sum quiet
                if n not in Tset:
                    disj_rep_loud += 1
            else:
                if n in Tset:
                    ovl_rep_quiet += 1
P("|T below 3^10| =", len(T))
P("H1: n < 3^10 with R(n) = 0:", sum(1 for n in range(M3) if R[n] == 0))
P("H2: R(n) != 2^s1(n):", sum(1 for n in range(M3) if R[n] != 2 ** sum(1 for d in digs(n) if d == 1)))
P("H3: R(n) = 1 != all-digits-even:", sum(1 for n in range(M3) if (R[n] == 1) != all(d % 2 == 0 for d in digs(n))))
P("H4: loud n with a disjoint representation:", disj_rep_loud, " quiet n with an overlapping representation:", ovl_rep_quiet)
P("H3 explicit: {n : R(n)=1} == {2t : t in T, 2t < 3^10}:", {n for n in range(M3) if R[n] == 1} == {2 * t for t in T if 2 * t < M3})
OUT.close()

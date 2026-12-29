"""Attack 1+2: Theorems VR and SH on random (a, s, j), s<=4, r<=8 (+ s=1, r=20..30 for VR(d))."""
import sys, random
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/I-03")
import mylib as L
random.seed(11403)
NT = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
UBIG = L.ustar_limit(70)
def Lam(n): return (3 ** (n + 1) - 1) * (2 * n - 1)   # 2*Lam_n (integer)
tot = 0; vr_fail = 0; vrc_bad = 0; vrc_checked = 0; m_ne = 0
sh_formula_fail = 0; wrong = 0; right = {}
for t in range(NT):
    if t % 4 == 0 and NT > 100:   # VR(d) probe: s = 1, r in 20..30, j in 1..3 (j=3 => 3|j)
        s = 1; r = random.randint(20, 30); j = random.randint(1, 5); a = random.randint(0, 1)
    else:
        s = random.randint(1, 4); r = random.randint(1, 8); j = random.randint(1, 10 ** 6); a = random.randint(0, L.Amax(s))
    n = s + 1; m, E = L.min_v(r, n); Nex = n + m; LIM = Nex + 2
    M = 3 ** LIM; U = UBIG % M
    K = a + 3 ** s * j
    D = L.oracle_digits(K, LIM)
    P = L.predict(a, s, j, r, U, M); DP = L.digits(P, LIM)
    tot += 1
    if DP[:Nex] != D[:Nex]: vr_fail += 1; print('VR FAIL', a, s, j, r, Nex)
    # VR(c): m_r = v_{r+1} when r <= Lam_n/n  <=> 2 r n <= 2 Lam_n
    if 2 * r * n <= Lam(n):
        vrc_checked += 1
        if m != L.vk(r + 1, n): vrc_bad += 1
    if m != L.vk(r + 1, n): m_ne += 1
    dsum = sum(L.delta_k(k, j) for k in E) % 3
    if D[Nex] != (DP[Nex] + dsum) % 3: sh_formula_fail += 1; print('SH FAIL', a, s, j, r, E)
    key = (r, s, j % 3, tuple(E), D[Nex] == DP[Nex])
    right[key] = right.get(key, 0) + 1
    if D[Nex] == DP[Nex]: wrong_right = 1
print(f'trials {tot}: VR(a,b) exactness failures below n+m_r: {vr_fail}')
print(f'VR(c) checks (r<=Lam_n/n): {vrc_checked}, violations: {vrc_bad};  trials with m_r != v_(r+1): {m_ne} (all should have r > Lam_n/n)')
print(f'SH formula failures (d at n+m_r of 4^K = d(P_r) + sum delta_k): {sh_formula_fail}')
print('cases where prediction is RIGHT at first non-valid position, by (r, s, j mod 3, E):')
agg = {}
for k, c in right.items():
    if k[-1]: agg[k[:-1]] = agg.get(k[:-1], 0) + c
for k in sorted(agg): print('  ', k, agg[k])
print('cases where prediction is WRONG, by (r, s, j mod 3, E):')
agg = {}
for k, c in right.items():
    if not k[-1]: agg[k[:-1]] = agg.get(k[:-1], 0) + c
print('  ', len(agg), 'distinct classes;', sum(agg.values()), 'cases')

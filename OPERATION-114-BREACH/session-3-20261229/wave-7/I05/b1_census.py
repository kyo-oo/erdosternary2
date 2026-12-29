"""I05 part B1: census of admissible scales to K <= 10^6 and checks of AR(i)-(iv), D(c) on every pair.
Run: python3 -I b1_census.py [KMAX]   -> writes b1_census.out"""
import sys, time
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 6
T0 = time.time()
out = open(L.pad("b1_census.out"), "w")


def P(*a):
    s = " ".join(str(x) for x in a)
    out.write(s + "\n"); out.flush()
    print(s)


# sanity on u*
ok_u = sum(L.U(N) == L.ustar_ref(N) for N in (3, 5, 8, 13, 21, 34, 40))
P(f"u* pinned == reference for N in {{3,5,8,13,21,34,40}}: {ok_u}/7")

# ---- census by scale -------------------------------------------------------------------------
scales = {}          # K -> list of (s,a,j)
s = 1
p3 = 3
while p3 <= KMAX:
    A = L.A_of(s)
    for a in range(A + 1):
        jmax = (KMAX - a) // p3
        for j in range(1, jmax + 1):
            if j % 3:
                K = a + p3 * j
                e = scales.get(K)
                if e is None:
                    scales[K] = [(s, a, j)]
                else:
                    e.append((s, a, j))
    s += 1
    p3 *= 3
# cross-check the per-scale enumeration against the direct definition on a sample
bad = 0
for K in list(range(1, 5000)) + [KMAX - 1, KMAX // 2 + 1]:
    if L.admissible(K) != scales.get(K, []):
        bad += 1
P(f"census K <= {KMAX}: K with >=1 scale {len(scales)}; direct-definition cross-check mismatches: {bad}")

hist = {}
multi = {}
n_pairs = 0
for K, e in scales.items():
    multi[len(e)] = multi.get(len(e), 0) + 1
    for i in range(len(e)):
        for k in range(i + 1, len(e)):
            n_pairs += 1
            g = e[k][0] - e[i][0]
            hist[g] = hist.get(g, 0) + 1
P("scales per K:", dict(sorted(multi.items())), " pairs:", n_pairs)
P("gap histogram (s'-s -> pairs):", dict(sorted(hist.items())))

# ---- checks on every pair ---------------------------------------------------------------------
N = 40
M = 3 ** N
u = L.U(N)
cnt = dict(ar1=0, ar2a=0, ar2b=0, ar2c=0, ar2d=0, ar3=0, ar4=0, sep=0, tot=0)
sharp = {}          # (s, s') with s' = 2s+1 -> count
mingap = {}         # s -> min s'-s
kill_tot = kill_ok = 0
kill_pos_hist = {}
kill_none = 0
bad_list = []
for K, e in scales.items():
    if len(e) < 2:
        continue
    X14 = pow(4, K, 3 ** 16)          # 4^K mod 3^16 (positions <= 15; enough since 2s*+1 <= 25 -> recomputed below if needed)
    smax = e[-1][0]
    a_star = e[-1][1]
    A_star = pow(4, a_star, 3 ** 16)
    for i in range(len(e)):
        for k in range(i + 1, len(e)):
            s, a, j = e[i]
            s2, a2, j2 = e[k]
            g = s2 - s
            cnt["tot"] += 1
            if s2 == 2 * s + 1:
                sharp[(s, s2)] = sharp.get((s, s2), 0) + 1
            mingap[s] = min(mingap.get(s, g), g)
            if s2 >= 2 * s + 1 and 4 ** (3 ** s) < 3 ** (s2 + 1) and a2 >= 3 ** s:
                cnt["sep"] += 1
            r = j % 3 ** g
            # AR(i)
            cs = L.core(a, j, N)
            cs2 = L.core(a2, j2, N)
            if pow(3, g, M) * cs2 % M == (pow(4, a2 - a, M) * cs - pow(4, a2, M) * r % M * u) % M:
                cnt["ar1"] += 1
            # AR(ii) frozen low digits
            if cs % 3 ** g == pow(4, a, M) * r % M * u % 3 ** g:
                cnt["ar2a"] += 1
            mod2 = 3 ** (2 * s + 2)
            if pow(4, a2, mod2) == pow(4, a, mod2) * (1 + 3 ** (s + 1) * r % mod2 * L.U(2 * s + 2)) % mod2:
                cnt["ar2b"] += 1
            XK = pow(4, K, mod2)
            A2 = pow(4, a2, mod2)
            Cs = L.dl(cs, 2 * s + 2)
            okc = all(L.d(XK, s + 1 + q) == L.d(A2, s + 1 + q) for q in range(s + 1))
            okd = all(Cs[q] == L.d(A2, s + 1 + q) for q in range(s + 1))
            cnt["ar2c"] += okc
            cnt["ar2d"] += okd
            # AR(iii): pi_{a',s'}(c') = (pi_{a,s}(c) - B)/3^g
            Np = N + g
            Ps = L.pi(L.core(a, j, Np), a, s, Np)      # c_s needs N+g digits before the division by 3^g
            Ps2 = L.pi(cs2, a2, s2, N)
            B = (4 ** a2 - 4 ** a) // 3 ** (s + 1)
            Dv = (Ps - B) % 3 ** Np
            if Dv % 3 ** g == 0 and Dv // 3 ** g % M == Ps2:
                cnt["ar3"] += 1
            # AR(iv): c_{s'} = 4^(3^s r)(c_s - 4^a r u*)/3^g  mod 3^N  (also to 20 digits and to 1 digit)
            Nq = N + g
            Mq = 3 ** Nq
            uq = L.U(Nq)
            csq = pow(4, a, Mq) * (j % Mq) % Mq * uq % Mq
            rhs = pow(4, 3 ** s * r % Mq, Mq) * ((csq - pow(4, a, Mq) * r % Mq * uq) % Mq) % Mq
            if rhs % 3 ** g == 0 and rhs // 3 ** g % M == cs2:
                cnt["ar4"] += 1
            # D(c): socket kill at the smaller scale
            Dc = L.D_of(cs, N)
            if Dc is not None and Dc <= s:
                kill_tot += 1
                pos = s + 1 + Dc
                if pos <= s2 and pos <= smax and L.d(pow(4, K, 3 ** (pos + 1)), pos) == 2 and L.d(pow(4, a_star, 3 ** (pos + 1)), pos) == 2:
                    kill_ok += 1
                kill_pos_hist[(s, Dc)] = kill_pos_hist.get((s, Dc), 0) + 1
            elif Dc is None:
                kill_none += 1
            if not all(cnt[x] == cnt["tot"] for x in ("ar1", "ar2a", "ar2b", "ar2c", "ar2d", "ar3", "ar4")) and len(bad_list) < 5:
                bad_list.append((K, s, s2))
P("pairs:", cnt["tot"], "| AR(i):", cnt["ar1"], "| AR(ii) frozen c_s:", cnt["ar2a"], "| 4-power form:", cnt["ar2b"],
  "| digits of 4^K:", cnt["ar2c"], "| rows of c_s = digits of 4^a':", cnt["ar2d"])
P("AR(iii) with shift B:", cnt["ar3"], "| AR(iv):", cnt["ar4"], "| S(ii)(iii) sep law:", cnt["sep"])
P("sharp instances s' = 2s+1 (s,s')->count:", sharp, " (min gap per s:", dict(sorted(mingap.items())), ")")
P(f"D(c): socket kills at the smaller scale: {kill_tot}, all at position <= s* and inside the anchor 4^a*: {kill_ok}; "
  f"pairs with no digit 2 in 40 digits of c_s: {kill_none}; (s, D(c_s))->count: {dict(sorted(kill_pos_hist.items()))}")
P("bad pairs:", bad_list, f"| elapsed {time.time() - T0:.1f}s")
out.close()

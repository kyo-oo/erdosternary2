"""I05 part B2/B3: three-scale exponents (explicit construction + AR/D on every pair) and sharpness of s' >= 2s+1.
Run: python3 -I -u b2_three.py   -> b2_three.out"""
import sys, time, math
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L

out = open(L.pad("b2_three.out"), "w")


def P(*a):
    s = " ".join(str(x) for x in a)
    out.write(s + "\n"); out.flush()
    print(s, flush=True)


N = 40
M = 3 ** N
u = L.U(N)


def check_pairs(K, e, label):
    """AR(i)-(iv) and D(c) on every pair of admissible scales e of K. Returns dict of counters."""
    c = dict(tot=0, ar1=0, ar2a=0, ar2b=0, ar2c=0, ar2d=0, ar3=0, ar4=0, S=0, kill=0, kill_ok=0)
    smax, a_star = e[-1][0], e[-1][1]
    for i in range(len(e)):
        for k in range(i + 1, len(e)):
            s, a, j = e[i]; s2, a2, j2 = e[k]; g = s2 - s
            c["tot"] += 1
            if s2 >= 2 * s + 1 and 4 ** (3 ** s) < 3 ** (s2 + 1) and a2 >= 3 ** s:
                c["S"] += 1
            r = j % 3 ** g
            cs = L.core(a, j, N); cs2 = L.core(a2, j2, N)
            c["ar1"] += pow(3, g, M) * cs2 % M == (pow(4, a2 - a, M) * cs - pow(4, a2, M) * r % M * u) % M
            c["ar2a"] += cs % 3 ** g == pow(4, a, M) * r % M * u % 3 ** g
            mod2 = 3 ** (2 * s + 2)
            c["ar2b"] += pow(4, a2, mod2) == pow(4, a, mod2) * (1 + 3 ** (s + 1) * r % mod2 * L.U(2 * s + 2)) % mod2
            XK = pow(4, K, mod2); A2 = pow(4, a2, mod2); Cs = L.dl(cs, 2 * s + 2)
            c["ar2c"] += all(L.d(XK, s + 1 + q) == L.d(A2, s + 1 + q) for q in range(s + 1))
            c["ar2d"] += all(Cs[q] == L.d(A2, s + 1 + q) for q in range(s + 1))
            Np = N + g
            Ps = L.pi(L.core(a, j, Np), a, s, Np); Ps2 = L.pi(cs2, a2, s2, N)
            B = (4 ** a2 - 4 ** a) // 3 ** (s + 1)
            Dv = (Ps - B) % 3 ** Np
            c["ar3"] += Dv % 3 ** g == 0 and Dv // 3 ** g % M == Ps2
            Mq = 3 ** Np; uq = L.U(Np)
            csq = pow(4, a, Mq) * (j % Mq) % Mq * uq % Mq
            rhs = pow(4, 3 ** s * r % Mq, Mq) * ((csq - pow(4, a, Mq) * r % Mq * uq) % Mq) % Mq
            c["ar4"] += rhs % 3 ** g == 0 and rhs // 3 ** g % M == cs2
            Dc = L.D_of(cs, N)
            if Dc is not None and Dc <= s:
                c["kill"] += 1
                pos = s + 1 + Dc
                c["kill_ok"] += pos <= smax and L.d(pow(4, K, 3 ** (pos + 1)), pos) == 2 and L.d(pow(4, a_star, 3 ** (pos + 1)), pos) == 2
    P(f"{label}: pairs={c['tot']} AR(i)={c['ar1']} AR(ii){c['ar2a']}/{c['ar2b']}/{c['ar2c']}/{c['ar2d']} AR(iii)={c['ar3']} AR(iv)={c['ar4']} S-law={c['S']} kills={c['kill']} (ok {c['kill_ok']})")
    return c


# ------------------------------------------------------------------ B2a. the minimum three-scale exponent
P("== B2a. smallest three-scale exponent ==")
P("A(3) =", L.A_of(3), "| A(37) =", L.A_of(37), "| 4^30 < 3^38:", 4 ** 30 < 3 ** 38, "| 4^30 < 3^37:", 4 ** 30 < 3 ** 37)
K0 = 3 ** 37 + 30
P("K0 = 3^37 + 30 =", K0, " admissible scales (s,a,j):", L.admissible(K0))
P("   K0 mod 3 =", K0 % 3, " j1 = K0/3 =", K0 // 3, "| K0 mod 27 =", K0 % 27, " j2 =", (K0 - 3) // 27, "| K0 mod 3^37 =", K0 % 3 ** 37, " j37 =", (K0 - 30) // 3 ** 37)
tot = dict(tot=0, ar1=0, ar2a=0, ar2b=0, ar2c=0, ar2d=0, ar3=0, ar4=0, S=0, kill=0, kill_ok=0)
for key in tot:
    tot[key] += check_pairs(K0, L.admissible(K0), "K0")[key]

# ------------------------------------------------------------------ B2b. a family: K = a + 3^s3 * j, s3 in 37..48, a in A(s3), j not divisible by 3, j <= 24
P("== B2b. exhaustive search for three-scale exponents with largest scale s3 <= 48 and j3 <= 24 ==")
found = []
t0 = time.time()
for s3 in range(37, 49):
    A3 = L.A_of(s3)
    for a in range(A3 + 1):
        for j in range(1, 25):
            if j % 3 == 0:
                continue
            K = a + 3 ** s3 * j
            e = L.admissible(K)
            if len(e) >= 3:
                found.append((K, e))
P(f"three-scale exponents found: {len(found)}  (none with 4 scales: {all(len(e) == 3 for _, e in found)})  [{time.time() - t0:.0f}s]")
trip = {}
for K, e in found:
    trip.setdefault((e[0][0], e[1][0], e[2][0]), []).append((K, e))
for key in sorted(trip):
    P("   scale triple", key, ": count", len(trip[key]), " smallest K =", trip[key][0][0])
agg = dict(tot=0, ar1=0, ar2a=0, ar2b=0, ar2c=0, ar2d=0, ar3=0, ar4=0, S=0, kill=0, kill_ok=0)
for K, e in found:
    # inline (silent) aggregation
    smax, a_star = e[-1][0], e[-1][1]
    for i in range(len(e)):
        for k in range(i + 1, len(e)):
            s, a, j = e[i]; s2, a2, j2 = e[k]; g = s2 - s
            agg["tot"] += 1
            if s2 >= 2 * s + 1 and 4 ** (3 ** s) < 3 ** (s2 + 1) and a2 >= 3 ** s:
                agg["S"] += 1
            r = j % 3 ** g
            cs = L.core(a, j, N); cs2 = L.core(a2, j2, N)
            agg["ar1"] += pow(3, g, M) * cs2 % M == (pow(4, a2 - a, M) * cs - pow(4, a2, M) * r % M * u) % M
            agg["ar2a"] += cs % 3 ** g == pow(4, a, M) * r % M * u % 3 ** g
            mod2 = 3 ** (2 * s + 2)
            agg["ar2b"] += pow(4, a2, mod2) == pow(4, a, mod2) * (1 + 3 ** (s + 1) * r % mod2 * L.U(2 * s + 2)) % mod2
            XK = pow(4, K, mod2); A2 = pow(4, a2, mod2); Cs = L.dl(cs, 2 * s + 2)
            agg["ar2c"] += all(L.d(XK, s + 1 + q) == L.d(A2, s + 1 + q) for q in range(s + 1))
            agg["ar2d"] += all(Cs[q] == L.d(A2, s + 1 + q) for q in range(s + 1))
            Np = N + g
            Ps = L.pi(L.core(a, j, Np), a, s, Np); Ps2 = L.pi(cs2, a2, s2, N)
            B = (4 ** a2 - 4 ** a) // 3 ** (s + 1)
            Dv = (Ps - B) % 3 ** Np
            agg["ar3"] += Dv % 3 ** g == 0 and Dv // 3 ** g % M == Ps2
            Mq = 3 ** Np; uq = L.U(Np)
            csq = pow(4, a, Mq) * (j % Mq) % Mq * uq % Mq
            rhs = pow(4, 3 ** s * r % Mq, Mq) * ((csq - pow(4, a, Mq) * r % Mq * uq) % Mq) % Mq
            agg["ar4"] += rhs % 3 ** g == 0 and rhs // 3 ** g % M == cs2
            Dc = L.D_of(cs, N)
            if Dc is not None and Dc <= s:
                agg["kill"] += 1
                pos = s + 1 + Dc
                agg["kill_ok"] += pos <= smax and L.d(pow(4, K, 3 ** (pos + 1)), pos) == 2 and L.d(pow(4, a_star, 3 ** (pos + 1)), pos) == 2
P(f"all {len(found)} three-scale exponents, {agg['tot']} pairs: AR(i)={agg['ar1']} AR(ii)={agg['ar2a']}/{agg['ar2b']}/{agg['ar2c']}/{agg['ar2d']} AR(iii)={agg['ar3']} AR(iv)={agg['ar4']} S-law={agg['S']} kills={agg['kill']} (ok {agg['kill_ok']})")
P("   Theorem S(iv) chain s2 >= 2 s1 + 1 and s3 >= 2 s2 + 1 on all:", all(e[1][0] >= 2 * e[0][0] + 1 and e[2][0] >= 2 * e[1][0] + 1 for _, e in found))

# ------------------------------------------------------------------ B2c. four-scale bound
import mpmath as mp
mp.mp.dps = 40
alpha = mp.log(4) / mp.log(3)
s4 = mp.floor(alpha * mp.mpf(3 ** 37))
P("== B2c. four-scale exponents: a4 >= a3 + 3^s3 >= 3^37, so s4 >= floor(alpha*3^37) =", s4, "; K >= 3^s4 ~ 10^", int(mp.log10(mp.mpf(3) ** s4)))
P("   (unreachable: 3^s4 has ~", int(mp.log10(mp.mpf(3) ** s4) * mp.log(10) / mp.log(10)), "decimal digits of exponent-size; a modular exponentiation needs ~s4 squarings)")

# ------------------------------------------------------------------ B3. sharpness
P("== B3. sharp separation: s' >= floor(alpha 3^s) = (ternary digit count of 4^(3^s)) - 1, attained by K = 3^s + 3^s' ==")
for s in range(1, 13):
    x = 4 ** (3 ** s)
    sp = 0
    y = x
    while y >= 3:
        y //= 3; sp += 1          # sp = floor(log_3 x)
    Kmin = 3 ** s + 3 ** sp
    e = L.admissible(Kmin)
    P(f"s={s:2d}: s'_min={sp:4d}  (2s+1={2 * s + 1:3d}, gap {sp - s:4d})  K_min=3^{s}+3^{sp}={Kmin if Kmin < 10 ** 12 else '~3^' + str(sp)}  scales of K_min: {[(q[0]) for q in e]}  4^(3^s) < 3^(s'+1): {4 ** (3 ** s) < 3 ** (sp + 1)}, not < 3^s': {not (4 ** (3 ** s) < 3 ** sp)}")
P("   s' = 2s+1 exactly  <=>  (s,s') = (1,3)  <=>  K = 3 + 27 j', 3 !| j'  (K = 30, 57, 111, 138, 192, 219, ...)")
ks = [3 + 27 * j for j in range(1, 40) if j % 3][:8]
P("   smallest:", ks, " scales:", [tuple(q[0] for q in L.admissible(K)) for K in ks[:3]])
P("   K <= 10^6 with s' = 2s+1:", sum(1 for j in range(1, (10 ** 6 - 3) // 27 + 1) if j % 3))
out.close()

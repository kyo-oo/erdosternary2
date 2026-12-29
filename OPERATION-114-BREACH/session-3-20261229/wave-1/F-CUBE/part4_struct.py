"""Part 4: (a) carry mod-3 law, (b) infinite core families (repunits, ONE-PLUS), (c) tree sizes,
(d) even members of F_eps <= 3^16 and their odd parts, (e) obstruction check: shift semigroup."""
import sys, json
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE")
from engine import carry_recurrence, digits, quiet, first2
from sympy import symbols, expand

# (a) carry mod-3 law: z_n ≡ κ_n (mod 3) for 3∤n ; z_{3i} ≡ 4^eps*y_i + κ_{3i} (mod 3)
ok = tot = 0
for Y in list(range(1, 600)) + [4 ** m for m in range(1, 20)] + [562, 7489, 61933]:
    y = digits(Y)
    for eps in (0, 1):
        c, z, kap = carry_recurrence(Y, eps)
        for n in range(len(z)):
            tot += 1
            lhs = z[n] % 3
            yi = y[n // 3] if n % 3 == 0 and n // 3 < len(y) else 0
            rhs = kap[n] % 3 if n % 3 else (4 ** eps) * yi + kap[n]
            if lhs == rhs % 3:
                ok += 1
            else:
                print("FAIL mod3 law", Y, eps, n)
print(f"(a) carry mod-3 law: positions checked={tot} ok={ok}")

# (b) symbolic: ONE-PLUS(k) = 3^(2k-1)+3^k+1 ; 3n = u^2+3u+3 with u=3^k ; (3n)^3 expansion
u = symbols('u')
P = expand((u ** 2 + 3 * u + 3) ** 3)
print("(b) (u^2+3u+3)^3 =", P)
# n^3 = P/27 with u=3^k -> positions. Coefficients must be divisible by 27/3^pos.
coefs = P.as_poly(u).all_coeffs()[::-1]  # coeff of u^0..u^6
positions = []
for d_, cf in enumerate(coefs):
    # cf * u^d / 27 = cf * 3^(kd-3)
    e = None
    for p in range(0, 7):
        if cf % 3 ** (3 - (0)) == 0:
            pass
    # decompose cf*3^(k d - 3) into powers of 3 with coefficient in {0,1} for k>=3
    val = cf
    shift = 3 - 0  # we need cf / 27 * 3^{kd}
    # express cf/27 as sum of powers of 3 times possibly negative? do integer check for a sample k
    positions.append((d_, cf))
print("   coefficients by degree:", positions)
for k in range(3, 13):
    n = 3 ** (2 * k - 1) + 3 ** k + 1
    q0 = quiet(n ** 3); q1 = quiet(4 * n ** 3)
    print(f"   k={k}: ONE-PLUS in F_0={q0}, in F_1={q1}; n odd={n%2==1}")
for t in range(1, 13):
    r = (3 ** t - 1) // 2
    print(f"   repunit t={t}: F_0={quiet(r**3)} F_1={quiet(4*r**3)}")

# (c) tree sizes |S_{eps,t}| = #{n mod 3^t : 4^eps n^3 mod 3^t quiet}
print("(c) tree sizes |S_eps,t| vs 3*2^(t-2):")
for eps in (0, 1):
    row = []
    for t in range(1, 9):
        M = 3 ** t
        cnt = 0
        for n in range(M):
            if quiet((4 ** eps) * (n ** 3) % M):
                cnt += 1
        row.append((t, cnt))
    print(f"   eps={eps}:", row)

# (d) even members of F_eps <= 3^16
D = json.load(open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE/census16.json"))
for eps, key in ((0, "F0"), (1, "F1")):
    ev = []
    for n in D[key]:
        if n % 2 == 0:
            v2 = 0; m = n
            while m % 2 == 0:
                v2 += 1; m //= 2
            ev.append((n, v2, m))
    oddparts = sorted(set(m for _, _, m in ev))
    print(f"(d) eps={eps}: even members <=3^16: {len(ev)}; distinct odd parts: {len(oddparts)} -> {oddparts}")
    print(f"      odd parts that are themselves in F_eps: {[m for m in oddparts if m in set(D[key])]}")

# (e) shift semigroup contains all powers of 2: 3^0+1=2, 3^1+1=4; j>=2 has odd factor
print("(e) 3^j+1 for j in 0..12:", [(j, 3 ** j + 1, (3 ** j + 1) & -(3 ** j + 1) == 3 ** j + 1) for j in range(13)])

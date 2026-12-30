# Seat S7 exact-integer checks (python3 -I). Repository definitions copied verbatim:
#   digit3 R p := R / 3^p % 3 ; carry4 R p := (4 * (R % 3^p)) / 3^p
#   lteCoeff 0 = 1 ; lteCoeff (r+1) = c + 3^(r+1) c^2 + 3^(2r+1) c^3
#   omegaGeoSum a core = sum_{j<core} (4^(3^a))^j ; omegaCutWord a core = lteCoeff a * omegaGeoSum a core
#   residualGateRow s k j = s + k + 1 + j ; originTail n = n / 3
def lte(r):
    c = 1
    for _ in range(r):
        c = c + 3**(_+1)*c**2 + 3**(2*_+1)*c**3
    return c
def digit3(R, p): return (R // 3**p) % 3
def carry4(R, p): return (4 * (R % 3**p)) // 3**p
def cut(a, core): return lte(a) * sum((4**(3**a))**j for j in range(core))
# sanity: omega_cut_factor / omega_cut_digit / omega_cut_carry_zero / linear law / observer law
bad = 0; n = 0
for a in range(0, 5):
    for core in range(0, 25):
        P = 4**(3**a * core); n += 1
        if P != 1 + 3**(a+1) * cut(a, core): bad += 1
        if digit3(P, a+1) != core % 3: bad += 1
        if a >= 1 and carry4(P, a+1) != 0: bad += 1
        if (cut(a, core) - cut(a, 1)*core) % 3**(a+1) != 0: bad += 1
        for k in range(1, a+2):
            if digit3(P, a+k) != ((cut(a, 1)*core) % 3**k) // 3**(k-1): bad += 1
print("ingredients re-checked: cases", n, "failures", bad)
# (a) corrected window law: rows s+1..s+K
tot = 0; f = 0
for s in range(0, 7):
    for core in range(0, 41):
        P = 4**(3**s * core)
        for K in range(1, s+2):
            tot += 1
            if (P // 3**(s+1)) % 3**K != (cut(s, 1)*core) % 3**K: f += 1
print("(a) corrected  (P / 3^(s+1)) % 3^K = mean rotation % 3^K : cases", tot, "failures", f)
# (a) literal map text: rows s..s+K-1
tot = 0; f = 0; first = None
for s in range(0, 7):
    for core in range(0, 41):
        P = 4**(3**s * core)
        for K in range(1, s+2):
            tot += 1
            if (P // 3**s) % 3**K != (cut(s, 1)*core) % 3**K:
                f += 1
                if first is None: first = (s, core, K, (P // 3**s) % 3**K, (cut(s, 1)*core) % 3**K)
print("(a) literal    (P / 3^s)     % 3^K = mean rotation % 3^K : cases", tot, "failures", f, "first", first)
# (b) gate row j is the LTE cut row of the j-th tail energy 4^(3^(s+k+j) * (m / 3^j))
tot = 0; f = 0
for s in range(0, 5):
    for k in range(0, 5):
        for m in range(0, 61):
            for j in range(0, 4):
                E = 4**(3**(s+k+j) * (m // 3**j)); row = s + k + 1 + j; tot += 1
                if digit3(E, row) != (m // 3**j) % 3: f += 1
                if s + k + j >= 1 and carry4(E, row) != 0: f += 1
                if (m // 3**j) % 3 == 2 and s + k + j >= 1:
                    if not (digit3(E, row) == 2 and carry4(E, row) == 0): f += 1
                if row != (s + k + j) + 1: f += 1
print("(b) gate row LTE cut law : cases", tot, "failures", f)

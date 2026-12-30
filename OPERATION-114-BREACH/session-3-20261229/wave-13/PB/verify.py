# PB (Operation 114, wave 13): exact-integer verification of every claim formalised in
# PBDivisionBTransformationLaw.lean.  Run: python3 -I verify.py   (exact integers only)
def d(x, p): return (x // 3**p) % 3          # gstDigitS
def C(x, p): return (4 * (x % 3**p)) // 3**p  # gstCarryS
def Nav(s, b): return pow(4, 3**s * b) // 3**(s + 1)
def Past(t, T, j): return 3**(t + 1) * (T % 3**j)
def out(c, dd): return (c + 4 * dd) % 3      # gstOutputDigit
def ev(c, dd):
    e = out(c, dd)
    if dd == 2: return 'S' if e == 2 else 'D'
    return 'C' if e == 2 else 'N'
MIR = {'S': 'S', 'N': 'N', 'C': 'D', 'D': 'C'}
def mirror_cell(c, dd): return ((3 - c % 3) % 3, out(c, dd))
def mass(c, dd): return c + 4 * dd
fails = {}
def chk(name, ok):
    fails[name] = fails.get(name, 0) + (0 if ok else 1)
counts = {}

# ---- V1 output digit = digit of 4R at the same row (pb_output_eq_digit_four_mul)
n = 0
for K in range(1, 30):
    R = 4**K
    for p in range(1, 14):
        n += 1; chk('V1 output=digit(4R)', out(C(R, p), d(R, p)) == d(4 * R, p))
counts['V1'] = n

# ---- V2 signed mirror: event mirror law, return, involution, mass exchange (all 12 physical cells)
n = 0
for c in range(4):
    for dd in range(3):
        n += 1
        c1, d1 = mirror_cell(c, dd)
        chk('V2 event mirror', ev(c1, d1) == MIR[ev(c, dd)])
        c2, d2 = mirror_cell(c1, d1)
        chk('V2 return digit', d2 == dd % 3)
        chk('V2 return carry', c2 == c % 3)
        chk('V2 return event', ev(c2, d2) == ev(c, dd))
        chk('V2 involution (C<3)', (c2, d2) == (c, dd) if c < 3 else True)
        if mass(c, dd) in (2, 5): chk('V2 mass C->D', mass(c1, d1) in (9, 10))
        if mass(c, dd) in (9, 10): chk('V2 mass D->C', mass(c1, d1) in (2, 5))
        if mass(c, dd) in (8, 11): chk('V2 mass S->S', mass(c1, d1) in (8, 11))
counts['V2'] = n

# ---- V3 odometer lift: digit rotation, residue/carry/low-digit/Past conservation, Past power
S, A, K = range(0, 6), range(0, 40), range(0, 5)
n = 0
for s in S:
    for a in A:
        for k in K:
            p = s + k + 1
            R0 = pow(4, 3**s * a)
            for t in range(3):
                R = pow(4, 3**s * (a + 3**k * t)); n += 1
                chk('V3 digit rotation', d(R, p) == (d(R0, p) + t) % 3)
                chk('V3 carry conserved', C(R, p) == C(R0, p))
                chk('V3 residue conserved', R % 3**p == R0 % 3**p)
                chk('V3 low digits', all(d(R, i) == d(R0, i) for i in range(p)))
                chk('V3 cut digit = Nav digit', d(R, p) == d(Nav(s, a + 3**k * t), k))
                if s >= 1:
                    chk('V3 Past depth k conserved',
                        Past(s, Nav(s, a + 3**k * t), k) == Past(s, Nav(s, a), k))
                    chk('V3 Past = power residue - 1',
                        1 + Past(s, Nav(s, a + 3**k * t), k) == pow(4, 3**s * ((a + 3**k * t) % 3**k)) % 3**(s + 1 + k))
                if s >= 1 and a < 3**k:
                    E = 1 + Past(s, Nav(s, a + 3**k * t), k + 1)
                    chk('V3 Past(k+1) = R mod 3^(p+1)', E == R % 3**(p + 1))
                    chk('V3 Past sees the event', ev(C(E, p), d(E, p)) == ev(C(R, p), d(R, p)))
counts['V3'] = n

# ---- V4 orbit sheets and mirror realised
n = 0; nz = 0; nzero = 0
for s in S:
    for a in A:
        for k in K:
            p = s + k + 1; c = C(pow(4, 3**s * a), p); dd = d(Nav(s, a), k)
            evs = []
            for t in range(3):
                R = pow(4, 3**s * (a + 3**k * t)); n += 1
                evs.append(ev(C(R, p), d(R, p)))
                chk('V4 survive iff', (evs[-1] == 'S') == ((dd + t) % 3 == 2 and c % 3 == 0))
                chk('V4 create iff', (evs[-1] == 'C') == ((dd + t) % 3 != 2 and (c + dd + t) % 3 == 2))
                chk('V4 destroy iff', (evs[-1] == 'D') == ((dd + t) % 3 == 2 and (c + dd + t) % 3 != 2))
            if c % 3 == 0:
                nzero += 1; chk('V4 zero sheet', evs.count('S') == 1 and evs.count('C') == 0 and evs.count('D') == 0)
            else:
                nz += 1; chk('V4 signed sheet', evs.count('C') == 1 and evs.count('D') == 1 and evs.count('S') == 0)
                tc = evs.index('C'); td = evs.index('D')
                chk('V4 mirror = lift by carry', td == (tc + c) % 3 and tc == (td + 3 - c % 3) % 3)
counts['V4'] = (n, nzero, nz)

# ---- V5 dual rotation, inverse chart, forcing trit
n = 0
for s in S:
    for nn in range(0, 80):
        for k in K:
            n += 1
            chk('V5 dual rotation', d(Nav(s, nn), k) == (d(Nav(s, nn % 3**k), k) + nn // 3**k) % 3)
    for a in A:
        for k in K:
            for t in range(3):
                n += 1
                b = (a + 3**k * t) + 3**k * ((3 - t) % 3)
                chk('V5 inverse chart', d(Nav(s, b), k) == d(Nav(s, a), k))
            for v in range(3):
                n += 1
                b = a + 3**k * ((v + 3 - d(Nav(s, a), k)) % 3)
                chk('V5 forcing trit', d(Nav(s, b), k) == v and d(pow(4, 3**s * b), s + k + 1) == v)
counts['V5'] = n

# ---- V6 the signed carry is NOT the physical carry of the quadrupled energy (counterexample search)
tot = 0; bad = 0
for K_ in range(1, 60):
    R = 4**K_
    for p in range(1, 12):
        tot += 1
        if C(4 * R, p) != (3 - C(R, p) % 3) % 3: bad += 1
counts['V6 carry reflection'] = (tot, bad)
# and the mirror cell is not the physical cell of 4R (digit agrees by V1, carry differs as above)
tot = 0; bad = 0
for K_ in range(1, 60):
    R = 4**K_
    for p in range(1, 12):
        tot += 1
        if mirror_cell(C(R, p), d(R, p)) != (C(4 * R, p), d(4 * R, p)): bad += 1
counts['V6 mirror cell = cell of 4R'] = (tot, bad)

# ---- V7 honesty: the forced digit two belongs to a DIFFERENT power; how often does the original have it
tot = 0; orig2 = 0; forced2 = 0
for s in S:
    for a in A:
        for k in K:
            tot += 1
            orig2 += d(pow(4, 3**s * a), s + k + 1) == 2
            b = a + 3**k * ((2 + 3 - d(Nav(s, a), k)) % 3)
            forced2 += d(pow(4, 3**s * b), s + k + 1) == 2
counts['V7 forced two'] = (tot, orig2, forced2)

for k_, v in counts.items(): print(k_, v)
bad = {k: v for k, v in fails.items() if v}
print("FAILURES:", bad if bad else "none", "| checks:", len(fails))

#!/usr/bin/env python3
# Operation 114, seat S3: exact-integer check of every conjunct of the Residue Navigation Law
# (S3ResidueNavigationLaw.lean, theorem op114_s3_residue_navigation_law) and of the level
# ranges of the auxiliary lemmas.  Finite computation is evidence, not proof.
def Nav(s, b):
    return pow(4, 3**s * b) // 3**(s + 1)
def carry(R, p):
    return (4 * (R % 3**p)) // 3**p
def digit(R, p):
    return (R // 3**p) % 3
def space(R, p):
    c = carry(R, p)
    return 'N' if c == 0 else ('P' if c == 3 else 'A')
def witness(R, lo=0, hi=40):
    return [p for p in range(lo, hi) if digit(R, p) == 2 and space(R, p) in ('N', 'P')]

out = []
S = list(range(1, 7))          # levels 1..6
B = list(range(0, 300))        # origins 0..299
bad = []

# (A) origins 3 and 9, every level >= 1
for s in S:
    if Nav(s, 3) % 27 != 21: bad.append(('A21', s))
    if Nav(s, 9) % 81 != 63: bad.append(('A63', s))
    if Nav(s, 9) % 243 != 144: bad.append(('A144', s))
    if (digit(Nav(s, 9), 3), carry(Nav(s, 9), 3), space(Nav(s, 9), 3)) != (2, 1, 'A'): bad.append(('Acell', s))
    if digit(Nav(s, 9), 4) != 1: bad.append(('Adigit4', s))
out.append(f"(A) origins 3 and 9, s=1..6: {'OK' if not bad else bad}")

# (B) classes, s = 2..6, b < 300
spec = {  # class -> (residue mod 27, position-2 digit, position-2 carry, extra gate position or None)
    3: (21, 2, 1, None), 25: (22, 2, 1, None), 8: (20, 2, 0, 2), 13: (19, 2, 0, 2), 18: (18, 2, 0, 2),
    15: (24, 2, 2, 1), 20: (23, 2, 2, 0),
}
cnt = {k: 0 for k in spec}
for s in range(2, 7):
    for b in B:
        r = b % 27
        if r in spec:
            res, d2, c2, gate = spec[r]
            R = Nav(s, b)
            cnt[r] += 1
            if R % 27 != res: bad.append(('res', s, b))
            if digit(R, 2) != d2 or carry(R, 2) != c2: bad.append(('cell2', s, b))
            if gate is not None and not (digit(R, gate) == 2 and carry(R, gate) == 0): bad.append(('gate', s, b))
            if gate is None and (digit(R, 2) == 2 and space(R, 2) in ('N', 'P')): bad.append(('notgate', s, b))
out.append(f"(B) classes 3,8,13,15,18,20,25 (mod 27), s=2..6, b<300: counts {cnt}; {'OK' if not bad else bad}")

# levels where classes 3, 15, 18 already hold (claimed s >= 1) and where 8, 13, 20, 25 first hold (claimed s >= 2)
first = {}
for r in (3, 15, 18, 8, 13, 20, 25):
    res = spec[r][0]
    first[r] = next(s for s in range(1, 7) if all(Nav(s, b) % 27 == res for b in B if b % 27 == r))
out.append("first level at which the class residue holds (s=1..6): " + str(first))

# residue-63 bare constant: digits 0..7, cells
out.append("63 = " + ''.join(str(digit(63, p)) for p in reversed(range(7))) + "_3 ; cells p0..p6: "
           + str([(digit(63, p), carry(63, p), space(63, p)) for p in range(7)]))
out.append("witness positions of 63 below 10: " + str(witness(63, 0, 10)))

# the carry-1 creation branch of gst_duality (L3880) at p=3 of Nav(s,9): needs digit 4 = 2?
out.append("Nav(s,9) digit 3, digit 4 for s=1..6: " + str([(digit(Nav(s, 9), 3), digit(Nav(s, 9), 4)) for s in S]))

# witness positions of Nav(s,9) below 16 and of c(s+2) = Nav(s+2,1) below 14 (shift by 2)
for s in range(1, 5):
    out.append(f"s={s}: gates of Nav(s,9) below 16: {witness(Nav(s, 9), 0, 16)}; gates of Nav(s+2,1) below 14: {witness(Nav(s + 2, 1), 0, 14)}")

# V2S cell mass classification of (carry 1, digit 2): mass C + 4d
C, d = 1, 2
mass = C + 4 * d
out.append(f"V2S cell (C=1,d=2): mass {mass}, output {mass % 3} -> SURVIVE masses 8,11; CREATE masses 2,5; DESTROY masses 9,10")
print('\n'.join(out))

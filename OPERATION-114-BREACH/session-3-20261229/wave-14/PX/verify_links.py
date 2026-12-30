#!/usr/bin/env python3 -I
"""Seat PX: exact-integer verification of every proposed link of the master chain.
Repository mathematics only (definitions copied from the repository sources):
  digit3 R p = R / 3^p % 3 ; carry4 R p = (4 * (R % 3^p)) / 3^p         (SevenAxisBridge L22, L25)
  gstOutputDigit C d = (C + 4*d) % 3 ; event L8034 ; mirror L8066      (ErdosTernary2.lean)
  gstUJumpExact C d = 3*charge(step C d) - charge C - 24*d             (GSTGraphV2CoupledUFlux.lean L39, L133)
  worldtraceWitness u s = 2*u*(4^(3^s)-1) - (6*head u - 27)*3^s        (GSTWorldtraceMahlerRelativePrecision L35)
"""
import sys
from math import comb

def digit(x, p):
    return (x // 3**p) % 3

def carry(x, p):
    return (4 * (x % 3**p)) // 3**p

def output(c, d):
    return (c + 4 * d) % 3

def event(c, d):
    o = output(c, d)
    if d == 2:
        return 'S' if o == 2 else 'D'
    return 'C' if o == 2 else 'N'

MIRROR = {'C': 'D', 'D': 'C', 'S': 'S', 'N': 'N'}

def charge(c):
    return 5 if c == 0 else (21 if c == 3 else 15)

def jump(c, d):
    return 3 * charge((c + 4 * d) // 3) - charge(c) - 24 * d

def c_tower(n):
    return (4**(3**n) - 1) // 3**(n + 1)

def witness(u, s):
    head = (c_tower(1) * u) % 9
    return 2 * u * (4**(3**s) - 1) - (6 * head - 27) * 3**s

def first2(x, cap=40):
    p = 0
    while p < cap and digit(x, p) != 2:
        p += 1
    return p

def d_pow(K, p):          # fast oracle
    return pow(4, K, 3**(p + 1)) // 3**p % 3

def quiet_through(K, Q):
    return all(d_pow(K, p) != 2 for p in range(Q + 1))

def nav(s, b):
    return 4**(3**s * b) // 3**(s + 1)

log = []
def say(*a):
    line = ' '.join(str(t) for t in a)
    log.append(line)
    print(line)

# ---------------------------------------------------------------- link 0: the U-jump table
table = {(0,0):10,(0,1):16,(0,2):-8,(1,0):0,(1,1):6,(1,2):0,(2,0):0,(2,1):6,(2,2):0,(3,0):24,(3,1):0,(3,2):-6}
assert all(jump(c, d) == v for (c, d), v in table.items()), 'U-jump table mismatch'
band = sorted({jump(c, d) for c in (0, 1) for d in (0, 1)})
say('L0 U-jump table reproduced; values on the four-cell band (C<=1,d<=1):', band,
    'min =', min(band), '(all nonnegative)')

# ---------------------------------------------------------------- link 1: quiet band => event classes
# For every quiet power prefix: cell in band; event CREATE iff digits (p-1,p) = (1,1); else NEITHER.
cnt_cells = 0; cnt_create = 0; bad = 0
K_list = list(range(1, 400))
for K in K_list:
    Q = min(first2(4**K) - 1, 12)
    for p in range(1, Q + 1):
        x = 4**K
        c, d = carry(x, p), digit(x, p)
        cnt_cells += 1
        if not (c <= 1 and d <= 1 and c == digit(x, p - 1)):
            bad += 1
        e = event(c, d)
        if e == 'C':
            cnt_create += 1
        if (e == 'C') != (digit(x, p - 1) == 1 and d == 1):
            bad += 1
        if e not in ('C', 'N'):
            bad += 1
say('L1 quiet rows 1..Q, K in 1..%d: cells checked %d, CREATE %d, violations %d' % (len(K_list), cnt_cells, cnt_create, bad))

# ---------------------------------------------------------------- link 2: S3 residue classes excluded by quietness
S3 = {3: 21, 25: 22, 8: 20, 13: 19, 18: 18, 15: 24, 20: 23}
for s in (2, 3, 4, 5):
    viol = 0; poss = set()
    for b in range(0, 27):
        ok = quiet_through(3**s * b, s + 3)
        if ok:
            poss.add(b)
        if b in S3:
            r = nav(s, b) % 27
            if r != S3[b] or digit(nav(s, b), 2) != 2 or ok:
                viol += 1
    say('L2 s=%d: S3 class residues reproduced, violations %d; b mod 27 with power quiet through row s+3: %d classes %s'
        % (s, viol, len(poss), sorted(poss)))

# ---------------------------------------------------------------- link 3: U-jump sign under quietness  (EXPECTED: nonnegative)
neg = 0; nonneg = 0
for K in K_list:
    Q = min(first2(4**K) - 1, 6)
    for p in range(0, Q + 1):
        j = jump(carry(4**K, p), digit(4**K, p))
        if j < 0: neg += 1
        else: nonneg += 1
say('L3 U-jump on quiet cells: negative %d, nonnegative %d  -> "quiet forces a NEGATIVE jump" FAILS; quiet forces a NONNEGATIVE jump' % (neg, nonneg))

# S6 classes force digit 2 (so quietness excludes them) and negative jump
bad = 0
for K in range(0, 81):
    j2 = jump(carry(4**K, 2), digit(4**K, 2))
    j3 = jump(carry(4**K, 3), digit(4**K, 3))
    j4 = jump(carry(4**K, 4), digit(4**K, 4))
    if K % 9 in (5, 6) and not (j2 < 0 and digit(4**K, 2) == 2): bad += 1
    if K % 27 in (14, 18, 19, 25) and not (j3 < 0 and digit(4**K, 3) == 2): bad += 1
    row4 = K in (8, 20, 41, 42, 51, 52, 53, 54, 55, 56, 57, 58, 66, 76)
    if row4 and not (j4 < 0 and digit(4**K, 4) == 2): bad += 1
say('L3b S6 classes mod 9/27/81 (K in 0..80) force digit 2 + negative jump; violations', bad)

# ---------------------------------------------------------------- link 4: witness precision <-> CREATE run (k = 3)
bad = 0; n_pos = 0; n_neg = 0; n_dich = 0
for s in (3, 4, 5, 6):
    for b in range(1, 400):
        E = 3**s * b
        if not quiet_through(E, s + 4):
            continue
        x = 4**E
        create34 = digit(x, s + 3) == 1 and digit(x, s + 4) == 1
        ev = event(carry(x, s + 4), digit(x, s + 4))
        div5 = witness(b, s) % 3**(s + 5) == 0
        div4 = witness(b, s) % 3**(s + 4) == 0
        if (ev == 'C') != create34: bad += 1
        if div5 != create34: bad += 1
        if MIRROR[ev] != ('D' if create34 else 'N'): bad += 1
        if div4 != (digit(x, s + 3) == 1): bad += 1
        n_pos += div5; n_neg += (not div5)
say('L4 s in 3..6, b in 1..399, quiet through s+4: CREATE at row s+4 <=> 3^(s+5) | W_s(b) <=> mirror event DESTROY; violations', bad,
    '| precision present', n_pos, 'absent', n_neg)

# ---------------------------------------------------------------- link 5 (general run): 3^(s+3+n) | W <=> digits s+3..s+2+n all 1 <=> CREATE at rows s+4..s+2+n
bad = 0; checked = 0
for s in (3, 4, 5, 6):
    for b in range(1, 60):
        E = 3**s * b
        for n in range(2, s - 1):
            if not quiet_through(E, s + 2 + n):
                continue
            x = 4**E
            run = all(digit(x, s + 3 + i) == 1 for i in range(0, n))          # rows s+3 .. s+2+n
            creates = all(event(carry(x, s + 1 + i), digit(x, s + 1 + i)) == 'C' for i in range(3, n + 2))  # rows s+4 .. s+2+n
            divn = witness(b, s) % 3**(s + 3 + n) == 0
            checked += 1
            if not (run == creates == divn): bad += 1
say('L5 run form (s in 3..6): configurations', checked, 'violations', bad)

# ---------------------------------------------------------------- link 5' (lifted cut): the DESTROY event of the rotation read off the base state
bad = 0; checked = 0; ndest = 0; nneith = 0
for s in (3, 4, 5, 6):
    for a in range(0, 27):
        for t in range(0, 3):
            n = a + 27 * t
            E = 3**s * n
            if not quiet_through(E, s + 4):
                continue
            x = 4**E
            base = nav(s, a)
            lifted = nav(s, n)
            if digit(lifted, 3) != (digit(base, 3) + t) % 3: bad += 1
            if digit(lifted, 2) != digit(base, 2): bad += 1
            ev = event(carry(x, s + 4), digit(x, s + 4))
            pred = (digit(base, 2) == 1 and (digit(base, 3) + t) % 3 == 1)
            if (MIRROR[ev] == 'D') != pred: bad += 1
            if MIRROR[ev] not in ('D', 'N'): bad += 1
            ndest += (MIRROR[ev] == 'D'); nneith += (MIRROR[ev] == 'N')
            checked += 1
say("L5' lifted cut k=3 (s in 3..6, a<27, t<3): configurations", checked, 'violations', bad, '| rotation DESTROY', ndest, 'NEITHER', nneith)

# ---------------------------------------------------------------- link 6: quietness alone forces precision?  (EXPECTED FAIL)
fail = 0; tot = 0
for s in (2, 3):
    for b in range(1, 200):
        E = 3**s * b
        if quiet_through(E, s + 3):
            tot += 1
            if witness(b, s) % 3**(s + 4) != 0: fail += 1
say('L6 quiet through s+3 (s=2,3, b<200):', tot, 'cores;', fail, 'WITHOUT 3^(s+4) | W  -> "quiet forces new precision" FAILS')

# ---------------------------------------------------------------- link 7: S3 classes vs S6 classes on the exponent
s3b = set(S3)
for s in (2, 3):
    inter = {b for b in s3b if (3**s * b) % 27 in (14, 18, 19, 25)}
    say('L7 s=%d: S3 origin classes whose exponent falls in an S6 row-3 class: %s (S3 -> S6 is not a link)' % (s, sorted(inter)))

with open('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-14/PX/verify_links.log', 'w') as f:
    f.write('\n'.join(log) + '\n')

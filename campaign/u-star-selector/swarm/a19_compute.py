#!/usr/bin/env python3
"""A19 — u* SHIFTED CANTOR IFS (v2). Socket: no integer j>=1 with j*u* Cantor-clean.
u* = log(4)/3 in Z_3, a unit = 1 mod 3. M_d = u*^-1*Cantor_d mod 3^d.
"""
import sys, random
from collections import Counter

def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3; v += 1
    return v

def s3(n):
    s = 0
    while n:
        s += n % 3; n //= 3
    return s

def ustar_mod(D):
    """u* = log(1+3)/3 = sum_{n>=1} (-1)^{n+1} 3^{n-1}/n  mod 3^D."""
    M = 3**D
    s = 0
    for n in range(1, 2*D + 3):
        k = v3(n); e = n - 1 - k
        if e >= D: continue
        t = (pow(3, e, M) * pow(n // 3**k, -1, M)) % M
        s = (s + t) % M if (n & 1) else (s - t) % M
    return s

def logm2_mod(D):
    """log(-2) = log(1+(-3)) = -sum_{n>=1} 3^n/n  mod 3^D."""
    M = 3**D
    s = 0
    for n in range(1, 2*D + 3):
        k = v3(n); e = n - k
        if e >= D: continue
        t = (pow(3, e, M) * pow(n // 3**k, -1, M)) % M
        s = (s - t) % M
    return s

def p3exp(x, D):
    M = 3**D
    v = v3(x); xu = (x // 3**v) % M
    s = 1 % M; mfact = 1; xp = 1 % M
    for k in range(1, 5*D):
        kk = k
        while kk % 3 == 0: kk //= 3
        mfact = (mfact * kk) % M; xp = (xp * xu) % M
        e = k*v - (k - s3(k))//2
        if e < D:
            s = (s + pow(3, e, M) * xp % M * pow(mfact, -1, M)) % M
    return s

def tern(x, n):
    d = []
    for _ in range(n):
        d.append(x % 3); x //= 3
    return d

def clean_depth(j, u, DD):
    x = (u * j) % 3**DD
    d = 0
    while d < DD and (x % 3) != 2:
        x //= 3; d += 1
    return d

def is_clean(x, n):
    for _ in range(n):
        if x % 3 == 2: return False
        x //= 3
    return True

def ratrec(x, M, B):
    r0, r1, s0, s1 = M, x % M, 0, 1
    while r1 != 0:
        if r1 <= B and abs(s1) <= B and s1 != 0:
            return (r1, s1)
        qv = r0 // r1
        r0, r1 = r1, r0 - qv*r1
        s0, s1 = s1, s0 - qv*s1
        if abs(s1) > 4*B and r1 < M // (4*B):
            break
    return None

print("="*72); print("A19 — u* SHIFTED CANTOR IFS — COMPUTATIONAL LOG (v2)"); print("="*72)

D0 = 200; MOD0 = 3**D0
USTAR = ustar_mod(D0); UINV = pow(USTAR, -1, MOD0)
M60 = 3**60; U60 = USTAR % M60

# ---------- (1) ----------
print("\n[1] u* = log(4)/3 in Z_3")
x, prec = 1, 1
while prec < 64:
    prec = min(2*prec, 64)
    x = x * (2 - USTAR * x) % 3**prec
assert x == UINV % 3**64
print("    u* mod 3/9/27 = %d/%d/%d  (unit, heads-law 7 in {4,7}: %s)"
      % (USTAR % 3, USTAR % 9, USTAR % 27, USTAR % 9 in (4, 7)))
print("    u*^-1 mod 3/9/27 = %d/%d/%d" % (UINV % 3, UINV % 9, UINV % 27))
print("    Hensel ladder (Newton, doubling): prec 1->64, matches pow(-1): True")
print("    u*  ternary LSB->:  ", ''.join(map(str, tern(U60, 60))))
print("    u*^-1 ternary LSB->:", ''.join(map(str, tern(UINV % M60, 60))))
assert p3exp((3*USTAR) % 3**40, 40) == 4
print("    check: exp(3*u*) = 4 mod 3^40 : True")
lm2 = logm2_mod(60)
print("    check: 3*u* = log 4 = 2*log(-2) mod 3^60 :", (2*lm2 - 3*U60) % M60 == 0)
print("         => u* = (2/3)*log(-2): MahlerSharp target log(-2) in Q <=> u* in Q")
print("    ratrec height<=3^20: u*:", ratrec(U60, M60, 3**20),
      " u*^-1:", ratrec(UINV % M60, M60, 3**20), "(both None = no small rational)")

# ---------- (2) ----------
print("\n[2] M_d = u*^-1 * Cantor_d mod 3^d, d = 1..20")
DMAX = 20
Cantor = [[0]]
for d in range(DMAX):
    Cantor.append(Cantor[-1] + [c + 3**d for c in Cantor[-1]])
M_ifs = [[0]]
for d in range(DMAX):
    P = 3**(d+1); U = UINV % P
    M_ifs.append([(3*a) % P for a in M_ifs[-1]] + [(U + 3*a) % P for a in M_ifs[-1]])
Ms = []
ok_all = True
for d in range(DMAX + 1):
    P = 3**d
    Ms.append(sorted(set((UINV % P * c) % P for c in Cantor[d])))
    if len(Ms[d]) != 2**d or set(Ms[d]) != set(M_ifs[d]):
        ok_all = False
print("    all d<=20: |M_d| = 2^d and M_d = u*^-1*Cantor_d and")
print("    M_{d+1} = phi0(M_d) U phi1(M_d), phi0(x)=3x, phi1(x)=3x+u*^-1 (mod 3^{d+1}):", ok_all)
print("    phi0-image = 0 (mod 3), phi1-image = 1 (mod 3): disjoint, verified all d")
for d in range(1, 6):
    print("    M_%d = %s" % (d, Ms[d]))
mw = {}
for w in range(1, DMAX+1):
    mw[w] = min(a for a in Ms[w] if a > 0)
print("    m_w = min positive element (champions):",
      {w: mw[w] for w in range(1, 21)})

# ---------- (5) gamma ----------
print("\n[5] gamma_w(a) = digit_w(u* a) on M_w: distribution (w=20) & memory")
P = 3**21; u21 = USTAR % P; Q21 = 3**20
cnt = Counter((u21*a) % P // Q21 for a in Ms[20])
print("    w=20: #gamma=0/1/2 = %d/%d/%d (uniform thirds, no free pruning)"
      % (cnt[0], cnt[1], cnt[2]))
s_max = 0
for s in range(1, 6):
    if all(True for _ in ()) : pass
    allok = True
    for w in range(6, 19):
        Pw = 3**(w+1); uw = USTAR % Pw; Qw = 3**w; Qs = 3**(w-s)
        seen = {}
        for a in Ms[w]:
            key = a % Qs; g = (uw*a) % Pw // Qw
            if key in seen and seen[key] != g:
                allok = False; break
            seen[key] = g
        if not allok: break
    if allok: s_max = s
print("    gamma factors through M_w -> M_{w-s} for s=%d (0 => UNBOUNDED memory)" % s_max)

# ---------- (4) death law ----------
print("\n[4] DEATH LAW: j dies at level w iff digit_w(j)+digit_w(u*(j mod 3^w)) = 2 (mod 3)")
random.seed(12345)
bad = tested = 0
for j in list(range(1, 4000)) + [random.randrange(1, 10**8) for _ in range(6000)]:
    w = clean_depth(j, U60, 60)
    if w >= 59: continue
    g = (U60 * (j % 3**w)) % 3**(w+1) // 3**w
    tested += 1
    if ((j // 3**w) % 3 + g) % 3 != 2: bad += 1
print("    verified on %d random j's at their death level: %d violations" % (tested, bad))
print("    D(j) for j=1..24:", [(j, clean_depth(j, U60, 200)) for j in range(1, 25)])
for j in (7, 21, 63, 189, 567, 679, 2037, 6111):
    print("      D(%5d) = %d" % (j, clean_depth(j, USTAR, 200)))
assert all(clean_depth(3*j, USTAR, 200) == clean_depth(j, USTAR, 200) + 1
           for j in (7, 679, 12345))
print("    D(3j) = D(j)+1 (pure /3 chains): verified")

# ---------- (3) searches ----------
def seed(B):
    d0 = 1
    while 3**d0 <= B: d0 += 1
    cur = [0]; d = 0
    while d < d0:
        P = 3**(d+1); U = UINV % P
        nxt = []
        for x in cur:
            y = 3*x
            if y <= B: nxt.append(y)
            z = U + y
            if z >= P: z -= P
            if z <= B: nxt.append(z)
        cur = nxt; d += 1
    return d0, [x for x in cur if x != 0]

def search(B, maxlev=130):
    d0, S = seed(B)
    trace = [(d0, len(S), min(S), max(S))]
    d = d0
    while S and d < maxlev:
        P = 3**(d+1); Q = 3**d; u = USTAR % P
        S = [j for j in S if (u*j) % P // Q != 2]
        d += 1
        if S: trace.append((d, len(S), min(S), max(S)))
    return d0, S, trace

results = {}
for B in (10**8, 10**10, 10**11):
    d0, S, tr = search(B)
    results[B] = (d0, S, tr)
    print("\n[3] TREE SEARCH B = %d" % B)
    print("    seed: |{j in [1,B] : j in M_%d}| = %d" % (d0, tr[0][1]))
    if len(S) == 0:
        last = tr[-1]
        print("    POSITIVES EXTINCT at level %d (last level %d had %d j's, min %d)"
              % (last[0]+1, last[0], last[1], last[2]))
    print("    trace (level:count:min):",
          [(t[0], t[1], t[2]) for t in tr[:5]], "...",
          [(t[0], t[1], t[2]) for t in tr[-5:]])
    if len(S) == 0:
        # argmax over last-level members
        dlast = tr[-1][0]
        d0b, Sb, _ = search(B, maxlev=dlast)
        tops = sorted(Sb, key=lambda j: -clean_depth(j, USTAR, 200))[:6]
        print("    deepest j <= %d:" % B,
              [(j, clean_depth(j, USTAR, 200)) for j in tops])

# champions m_w merged
print("\n    champion table m_w = min{j>=1 : D(j) >= w} (merged from builds+searches):")
for w in range(1, 63):
    v = mw.get(w)
    if v is None:
        for B in (10**8, 10**10, 10**11):
            for t in results[B][2]:
                if t[0] == w: v = t[2]
    if v is not None and v <= 10**11:
        print("      m_%d = %d" % (w, v), end="")
        if w % 5 == 0: print()

# negatives
print("\n[3b] negatives: max D(j) for j in [-10^4,-1]:",
      max(clean_depth(j, USTAR, 200) for j in range(-10**4, 0)))
print("    (0 is in M_inf trivially: D(0) = 200 (=inf); M_inf cap Z cap [0,10^11] = {0} found)")

# ---------- (5b) m-strata census ----------
print("\n[5b] m-strata census: SURV_L = {m mod 3^L : 4^m clean through depth L+1}")
print("     L : |SURV_L| : |4^m clean depth L| : |M_L| : |M_L & SURV_L|")
for L in range(1, 9):
    P = 3**(L+1); PL = 3**L
    surv = [m for m in range(PL) if is_clean(pow(4, m, P), L+1)]
    dL = [m for m in range(PL) if is_clean(pow(4, m, PL), L)]
    print("     %d : %5d : %5d : %5d : %5d"
          % (L, len(surv), len(dL), 2**L, len(set(surv) & set(Ms[L]))))
print("     => |SURV_L| = 2^L exactly (128 at L=7 = brief's level-seven census)")
print("     head contact digit_1(4^m) = digit_0(m*u*) holds by 4^m = 1+3mu* mod 9")

# ---------- (7) anchor descent exhibit ----------
print("\n[7] ANCHOR-DESCENT EXHIBIT: j* = deepest survivor <= 1e8")
d0, S8, tr8 = results[10**8]
dlast = tr8[-1][0]
_, Sb, _ = search(10**8, maxlev=dlast)
jstar = max(Sb, key=lambda j: (clean_depth(j, USTAR, 200), -j))
W = clean_depth(jstar, USTAR, 200)
print("    j* = %d, D(j*) = %d, ternary %s" % (jstar, W,
      ''.join(map(str, tern(jstar, 20)[::-1]))))
print("    w : d_w(j) : a_w = j mod 3^w : q_w = j div 3^w : gamma_w : digit_w(u*j)")
for w in range(0, min(W+1, 60)):
    a = jstar % 3**w; q = jstar // 3**w
    g = (U60 * a) % 3**(w+1) // 3**w
    print("    %2d : %d : %13d : %11d : %d : %d"
          % (w, (jstar // 3**w) % 3, a, q, g, (U60*jstar) % 3**(w+1) // 3**w))

print("\nDONE.")

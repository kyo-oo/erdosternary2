# PG (Division G) exact-integer verification.  Run: python3 -I verify.py
# Repository names: Nav(s,b) = gstNavigationConstant s b = 4^(3^s*b) // 3^(s+1);
# c s = monolith `c` (recursive, c 0 = c 1 = 7); Past_t(T,K) = gstParadoxPast = 3^(t+1)*(T % 3^K);
# Fut_t(T,K) = gstParadoxFuture = 3^(t+1+K)*(T // 3^K); gstCarryS R p = (4*(R % 3^p)) // 3^p; gstDigitS R p = (R//3^p) % 3.
def Nav(s, b): return 4**(3**s*b) // 3**(s+1)
def c(j):
    v = 7
    for i in range(1, j): v = v + 3**(i+1)*v*v + 3**(2*i+1)*v**3
    return v
def Past(t, T, K): return 3**(t+1)*(T % 3**K)
def Fut(t, T, K): return 3**(t+1+K)*(T // 3**K)
def Energy(t, T, K): return 1 + Fut(t, T, K) + Past(t, T, K)
def carry(R, p): return (4*(R % 3**p)) // 3**p
def digit(R, p): return (R // 3**p) % 3
def event(R, p):
    d, e = digit(R, p), (carry(R, p) + 4*digit(R, p)) % 3
    return ('survive' if e == 2 else 'destroy') if d == 2 else ('create' if e == 2 else 'neither')
MIR = {'create':'destroy','destroy':'create','survive':'survive','neither':'neither'}
fails = {}
def chk(tag, ok):
    fails[tag] = fails.get(tag, 0) + (0 if ok else 1)
cnt = {}
def count(tag): cnt[tag] = cnt.get(tag, 0) + 1

# 1. recurrence at every cut s >= 0 with the TRUE unit constant Nav(s,1); and Nav(s,1) = c s for s >= 1
for s in range(0, 8):
    chk('unit=c', s == 0 or Nav(s, 1) == c(s))
    for m in range(0, 41):
        chk('rec', Nav(s, 1+3*m) == Nav(s, 1) + 3*4**(3**s)*Nav(s+1, m)); count('rec')
# 2. general recurrence at two independent cuts s < s+k
for s in range(1, 6):
    for k in range(1, 5):
        for m in range(0, 21):
            chk('genrec', Nav(s, 1+3**k*m) == c(s) + 3**k*4**(3**s)*Nav(s+k, m)); count('genrec')
# 3. Past transport, multiplicative form (all s >= 0, K >= 1)
for s in range(0, 6):
    for K in range(1, 7):
        for m in range(0, 26):
            M = 3**(s+1+K)
            chk('pastmul', 1 + Past(s, Nav(s, 1+3*m), K) == (4**(3**s)*(1 + Past(s+1, Nav(s+1, m), K-1))) % M); count('pastmul')
# 4. Past transport, additive form (s >= 1, K >= 1)
for s in range(1, 6):
    for K in range(1, 7):
        for m in range(0, 26):
            M = 3**(s+1+K)
            chk('pastadd', Past(s, Nav(s, 1+3*m), K) == (Past(s, c(s), K) + 4**(3**s)*Past(s+1, Nav(s+1, m), K-1)) % M); count('pastadd')
# 5. energy transport (any depths)
for s in range(1, 6):
    for m in range(0, 26):
        for K in range(0, 4):
            for K2 in range(0, 4):
                chk('energy', Energy(s, Nav(s, 1+3*m), K) == 4**(3**s)*Energy(s+1, Nav(s+1, m), K2)); count('energy')
# 6. two-cut Past transport (additive and multiplicative), s >= 1, 1 <= k <= K
for s in range(1, 5):
    for k in range(1, 5):
        for K in range(k, k+5):
            for m in range(0, 16):
                M = 3**(s+1+K)
                chk('twocutadd', Past(s, Nav(s, 1+3**k*m), K) == (Past(s, c(s), K) + 4**(3**s)*Past(s+k, Nav(s+k, m), K-k)) % M); count('twocutadd')
                chk('twocutmul', 1 + Past(s, Nav(s, 1+3**k*m), K) == (4**(3**s)*(1 + Past(s+k, Nav(s+k, m), K-k))) % M); count('twocutmul')
# 7. compatibility of one-step and two-step charts through the tripled state (mul3 law)
for s in range(1, 5):
    for M_ in range(0, 26):
        for K in range(2, 7):
            chk('mul3past', Past(s+1, Nav(s+1, 3*M_), K-1) == Past(s+2, Nav(s+2, M_), K-2)); count('mul3past')
            chk('compat', Past(s, Nav(s, 1+3*(3*M_)), K) == Past(s, Nav(s, 1+9*M_), K)); count('compat')
# 8. mirror: for an ACTIVE base event at the cut row, the cardinal mirror of the base event is the event of
#    the lifted world t' (t' = (t + C) % 3 for CREATE and SURVIVE, t' = (t + (3 - C % 3)) % 3 for DESTROY; C = conserved
#    carry < 4), and mirroring the lifted event returns the base event; lifting twice (by C, then by 3 - C) returns
#    the original world's event for CREATE/DESTROY.  NEITHER is reported separately.
for s in range(1, 6):
    for k in range(0, 5):
        for a in range(0, 21):
            for t in range(0, 3):
                base = 4**(3**s*(a + 3**k*t)); p = s+k+1
                C = carry(base, p)
                eb = event(base, p)
                tp = (t + C) % 3 if eb in ('create', 'survive') else (t + (3 - C % 3)) % 3
                lifted = 4**(3**s*(a + 3**k*tp))
                el = event(lifted, p)
                assert carry(lifted, p) == C
                count('ev_'+eb)
                if eb != 'neither':
                    chk('mirror_lift', el == MIR[eb]); count('mirror_active')
                    chk('mirror_return', MIR[el] == eb); count('mirror_return')
                    if eb == 'survive': chk('survive_fixed', tp == t and lifted == base)
                else:
                    if el != MIR[eb]: count('neither_not_realized')
                # wrong lifts: CREATE mirrored by (3 - C) does NOT give DESTROY unless C % 3 = 0
                if eb == 'create' and C % 3 != 0:
                    chk('create_wrong_lift', event(4**(3**s*(a + 3**k*((t + (3 - C % 3)) % 3))), p) != 'destroy')
                if eb in ('create', 'destroy'):
                    tpp = (tp + ((3 - C % 3) if el == 'destroy' else C)) % 3
                    chk('twice', tpp == t and event(4**(3**s*(a + 3**k*tpp)), p) == eb); count('twice')

# 9. exact Lean statements: energy / Future+Past transport (any depths), mul3 Past shift, simultaneous two-cut congruence
for s in range(1, 5):
    for k in range(1, 4):
        for m in range(0, 13):
            for K in range(0, 3):
                for K2 in range(0, 3):
                    n = Nav(s, 1+3**k*m); x = Nav(s+k, m)
                    chk('fp', Fut(s, n, K) + Past(s, n, K) == 4**(3**s)*(Fut(s+k, x, K2) + Past(s+k, x, K2)) + 3**(s+1)*c(s)); count('fp')
for s in range(1, 5):
    for m in range(0, 26):
        for K in range(1, 7):
            chk('mul3', Past(s, Nav(s, 3*m), K) == Past(s+1, Nav(s+1, m), K-1)); count('mul3')
for s in range(1, 5):
    for k in range(1, 4):
        for m in range(0, 16):
            for K in range(k, k+4):
                M = 3**(s+1+K); n = 1+3**k*m
                chk('sim2', 4**(3**s*n) % M == 4**(3**s) * (4**(3**(s+k)*m) % M) % M); count('sim2')
                chk('sim1', 4**(3**s*(n % 3**K)) % M == 1 + Past(s, Nav(s, n), K)); count('sim1')
                chk('sim3', 4**(3**(s+k)*(m % 3**(K-k))) % M == 1 + Past(s+k, Nav(s+k, m), K-k)); count('sim3')
                chk('sim4', 4**(3**s*(n % 3**K)) % M == 4**(3**s) * (4**(3**(s+k)*(m % 3**(K-k))) % M) % M); count('sim4')
# 10. cut word = Navigation constant (omegaCutWord a core = lteCoeff a * sum_{j<core} 4^(3^a*j))
def lteCoeff(r):
    v = 1
    for i in range(1, r+1): v = v + 3**i*v*v + 3**(2*i-1)*v**3
    return v
def cutword(a, core): return lteCoeff(a) * sum(4**(3**a*j) for j in range(core))
for a in range(0, 5):
    chk('ltecoeff=c', a == 0 or lteCoeff(a) == c(a))
    for core in range(0, 21):
        chk('cutword', cutword(a, core) == Nav(a, core)); count('cutword')
print('Nav(0,1)=', Nav(0,1), 'c 0 =', c(0), 'Nav(0,4)=', Nav(0,4), '1+12*Nav(1,1)=', 1+12*Nav(1,1))
print('counts', cnt)
print('fails', fails)
print('Nav(0,1) =', Nav(0,1), ' c0 =', c(0), ' c1 =', c(1), ' Nav(1,1) =', Nav(1,1))

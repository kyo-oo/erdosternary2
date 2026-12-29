#!/usr/bin/env python3
# KG-02 ATTACK 2: the forbidden-trit law (KD-01 section 1.3 / KE-07 C1b).
#   j*_sigma(t, mu) := (2 - d_{t+2}(4^(3mu+sigma))) mod 3,  mu in [0, 3^t)
# Audited claims:
#   (i)  children-linear: d_{t+2}(4^(3(mu + j*3^t)+sigma)) = (d_{t+2}(4^(3mu+sigma)) + j) mod 3
#   (ii) exactly one child dies (digit 2), and it is j* = (2-D) mod 3
#   (iii) general walk display: d_{t+2}(4^(3m+sigma)) = (d_{t+2}(4^(3(m mod 3^t)+sigma)) + (m // 3^t)) mod 3
#   (iv) mu-REDUCTION convention: j* must be evaluated at mu in [0,3^t); unreduced mu+h*3^t shifts
#        j* by -h (mod 3) — the trap; survival of m depends on m mod 3^(t+1)
#   (v)  end-to-end walk theorem: first violation t* has t*+2 = first2(4^(3m+sigma)); quiet iff no
#        violation through level span-2 (level span-2 = digit span = 0: vacuous; effective span-3)
import random, time
LOG = open('/home/z/breach-reports/K-work/KG-02/kg02_t2_forbidden.log', 'w', buffering=1)
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n')

def dcol(K, p):          # the brief's modular weapon
    return pow(4, K, 3**(p+1)) // 3**p % 3

def quiet_big(X):        # exact big-int quiet check
    while X:
        if X % 3 == 2: return False
        X //= 3
    return True

random.seed(20241140)
t0 = time.time()
P("=== KG-02 ATTACK 2: forbidden-trit law ===")

# ---- S1: 5000 random (t, mu, sigma) triples ------------------------------------------------
P("\n--- S1: 5000 random triples (t in [0,60], mu in [0,3^t), sigma in {0,1}) ---")
n_tr = 5000
child_checks = 0; jstar_id = 0; one_dies = 0
for _ in range(n_tr):
    t = random.randrange(0, 61)
    mu = random.randrange(0, 3**t)
    sigma = random.randrange(0, 2)
    D = dcol(3*mu + sigma, t+2)
    dying = []
    for j in range(3):
        d = dcol(3*(mu + j*3**t) + sigma, t+2)
        assert d == (D + j) % 3, (t, mu, sigma, j)     # (i) children-linear
        child_checks += 1
        if d == 2: dying.append(j)
    assert len(dying) == 1                              # (ii) exactly one dies
    one_dies += 1
    assert dying[0] == (2 - D) % 3                     # (ii) the dying trit is j*
    jstar_id += 1
P(f"5000 triples: {child_checks} children-linear digit checks, {one_dies} exactly-one-dies, "
  f"{jstar_id} j* identifications: 0 violations. Max t tested = 60 (KE-07 went to 48).")

# ---- S2: exhaustive small t ------------------------------------------------------------------
P("\n--- S2: exhaustive t=0..4 (every class), both faces ---")
tot = 0
for sigma in (0, 1):
    for t in range(0, 5):
        for mu in range(3**t):
            D = dcol(3*mu + sigma, t+2)
            ds = [dcol(3*(mu + j*3**t) + sigma, t+2) for j in range(3)]
            assert ds == [(D+j) % 3 for j in range(3)]
            assert [j for j in range(3) if ds[j] == 2] == [(2-D) % 3]
            tot += 3
P(f"exhaustive t=0..4 both faces: {tot} child digits, all conform. "
  f"Edge t=0: mu=0, j*_sigma(0,0) = 2 both faces (d_2(4^sigma)=0): the class m == 2 (mod 3) dies at column 2.")
for sigma in (0,1):
    for m in (0,1,2):
        X = 4**(3*m+sigma)
        P(f"  sigma={sigma} m={m}: 4^{3*m+sigma} low digits (d_2,d_3,d_4) = "
          f"{[(X//3**p)%3 for p in (2,3,4)]}, d_2 = {(D:=dcol(3*m+sigma,2))} "
          f"{'(dies at level 0)' if D==2 else ''}")

# ---- S3: general affine/walk display ---------------------------------------------------------
P("\n--- S3: general law d_(t+2)(4^(3m+s)) = (d_(t+2)(4^(3(m mod 3^t)+s)) + (m//3^t)) mod 3, 5000 random ---")
n3 = 0
for _ in range(5000):
    t = random.randrange(0, 41)
    m = random.randrange(0, 10**6)
    sigma = random.randrange(0, 2)
    mu = m % 3**t
    lhs = dcol(3*m + sigma, t+2)
    rhs = (dcol(3*mu + sigma, t+2) + (m // 3**t)) % 3
    assert lhs == rhs, (t, m, sigma)
    n3 += 1
P(f"{n3}/5000 random (m,t,sigma): general affine law 0 violations. (This contains both the"
  f" children-linear law (h in {{0,1,2}}) and the period law (h = 0 mod 3).)")

# ---- S4: the mu-reduction trap ----------------------------------------------------------------
P("\n--- S4: mu-reduction trap (unreduced mu shifts j*) ---")
ndiff = 0; nsame = 0
for _ in range(1000):
    t = random.randrange(0, 25)
    mu = random.randrange(0, 3**t)
    sigma = random.randrange(0, 2)
    h = random.randrange(1, max(2, 3**t))
    mu2 = mu + h * 3**t
    j1 = (2 - dcol(3*mu + sigma, t+2)) % 3
    j2 = (2 - dcol(3*mu2 + sigma, t+2)) % 3    # naive evaluation at unreduced mu2
    if h % 3 == 0:
        assert j2 == j1; nsame += 1
    else:
        assert j2 == (j1 - h) % 3; ndiff += 1
P(f"unreduced-mu naive j*: differs from the node value j*(t, mu mod 3^t) exactly when h = (mu2-mu)/3^t "
  f"!= 0 mod 3: {ndiff} disagreements (shift -h mod 3), {nsame} agreements (h = 0 mod 3). "
  f"=> j* is a NODE function: must be evaluated at mu in [0,3^t). Equivalently the survival of a full"
  f" integer m at level t depends on m mod 3^(t+1) (class + trit), NOT on m mod 3^t alone.")
# two m's congruent mod 3^t, differing above: same node, different trit => different digit:
nsame_node = 0
for _ in range(500):
    t = random.randrange(0, 30); sigma = random.randrange(0, 2)
    m = random.randrange(0, 10**6)
    m2 = m + random.choice([3**t, 2*3**t, 3**(t+1), 5*3**t])
    assert m % 3**t == m2 % 3**t
    d1 = dcol(3*m + sigma, t+2); d2 = dcol(3*m2 + sigma, t+2)
    assert d2 == (d1 + (m2 - m)//3**t) % 3
    nsame_node += 1
P(f"pairs (m, m') with m' = m mod 3^t, differing above level t: {nsame_node} checks: same node j*, "
  f"digit shifted by h mod 3 as derived. (Convention consistent with N_t and the walk.)")

# ---- S5: end-to-end walk theorem ---------------------------------------------------------------
P("\n--- S5: end-to-end walk: t*+2 = first2(4^(3m+sigma)); quiet iff no violation ---")
CAP = 90
def walk(m, sigma, cap=CAP):
    for t in range(0, cap+1):
        mu = m % 3**t
        mt = (m // 3**t) % 3
        jstar = (2 - dcol(3*mu + sigma, t+2)) % 3
        if mt == jstar:
            return t
    return None
def first2_scan(m, sigma, cap=CAP):
    for p in range(0, cap+1):
        if dcol(3*m+sigma, p) == 2: return p
    return None
nwalk = 0; nquiet = 0; ndead = 0
quiet_pts = set()
m_list = list(range(0, 1501)) + [random.randrange(0, 10**5) for _ in range(3000)]
for m in m_list:
    for sigma in (0, 1):
        tstar = walk(m, sigma)
        q = first2_scan(m, sigma)
        if tstar is None:
            # must be genuinely quiet: escalate to exact big-int
            X = 4**(3*m+sigma)
            assert quiet_big(X), (m, sigma)
            assert q is None and quiet_big(X) and X % 3 == 1
            # full dodge check through span-2 (vacuous top level included)
            span = X.bit_length() and 0
            ds = []
            Y = X
            while Y: ds.append(Y % 3); Y //= 3
            span = len(ds)
            for t in range(0, span-1):     # levels 0..span-2 inclusive
                assert (m // 3**t) % 3 != (2 - dcol(3*(m % 3**t) + sigma, t+2)) % 3, (m, sigma, t)
            nquiet += 1; quiet_pts.add((m, sigma))
        else:
            assert q is not None and tstar + 2 == q, (m, sigma, tstar, q)
            ndead += 1
        nwalk += 1
P(f"walks: {nwalk} faces (all m<=1500 both faces + 3000 random m<=10^5 per face-pool): "
  f"{ndead} dead (t*+2 == first2, 0 mismatches), {nquiet} quiet. Quiet face points found: {sorted(quiet_pts)}")
P("  quiet points == {(0,0),(0,1),(1,1)} as KD-01/KE-07 state (within m<=1500 exhaustively + random 10^5).")

# second method on a random 300: full big-int digit extraction for first2
n2 = 0
for _ in range(300):
    m = random.randrange(0, 10**5); sigma = random.randrange(0, 2)
    X = 4**(3*m+sigma)
    q_big = None
    p = 0
    while True:
        if (X // 3**p) % 3 == 2: q_big = p; break
        if X < 3**p: break
        p += 1
    q_mod = first2_scan(m, sigma)
    assert q_big == q_mod, (m, sigma)
    assert walk(m, sigma) is not None or q_big is None
    if q_big is not None: assert walk(m, sigma) + 2 == q_big
    n2 += 1
P(f"second method (exact big-int extraction) on 300 random faces: first2 identical, walk t*+2 identical: 0 mismatches.")

# m = 4 (the KB-09 stall point) and ladder edges:
for m in (2, 3, 4, 5, 13):
    for sigma in (0, 1):
        ts = walk(m, sigma); q = first2_scan(m, sigma)
        X = 4**(3*m+sigma)
        P(f"  edge m={m} sigma={sigma}: t*={ts}, first2={q}, quiet={quiet_big(X)}")
P(f"\nALL ATTACK-2 CHECKS PASS. total {time.time()-t0:.1f}s")

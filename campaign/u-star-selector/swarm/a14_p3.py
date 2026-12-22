# A14 part 3 — ADVERSARIAL audit of the affine birth-bank transport LED:112 on the ledger objects.
# Lean-exact reimplementation (GSTInfiniteCollision.lean + GSTInfiniteCoupledLedger.lean):
#   seededPast D X K = (D + 4*(X mod 3^K)) mod 3^K
#   parentPast A st K = seededPast st.parentSeed (parentWord A st) K,  parentWord = offset + A*childTail
#   childPast st K   = seededPast st.childCarry st.childTail K
#   LED:112: initial.parentPast A K + 3^K * (orbit K).childResidue = initial.childResidue + A * initial.childPast K
#   affine form (I13): childPast K = Ainv*(parentPast K - W0) mod 3^K,  W0 = initial.childResidue,
#   A = 4^(3^s) = 1 mod 3 invertible.
# Instantiations: (a) the canonical cut packet of R07 A.12 (seed 1, offset z_s, residue 1+4z_s,
# carry 0, tail T); (b) the pure descent zero-packet; (c) random valid coupled states.
import random

def seededPast(D, X, K):  return (D + 4 * (X % 3**K)) % 3**K
def affineCarry(D, X, k): return (D + 4 * (X % 3**k)) // 3**k
def cellMass(c, d):       return c + 4 * d
def cellOutput(c, d):     return cellMass(c, d) % 3
def cellNextCarry(c, d):  return cellMass(c, d) // 3
def parentWord(A, st):    return st[1] + A * st[4]

def coupledStep(A, st):
    ps, po, cr, cc, ct = st
    r = ct % 3
    e = (po + A * r) % 3
    u = cellOutput(cc, r)
    return (cellNextCarry(ps, e), (po + A * r) // 3, (cr + A * u) // 3,
            cellNextCarry(cc, r), ct // 3)

def orbitResidues(A, st, Kmax):
    W = [st[2]]
    cur = st
    for _ in range(Kmax):
        cur = coupledStep(A, cur)
        W.append(cur[2])
    return W

def led_check(A, st, Kmax, label):
    """returns list of K where LED:112 fails; also checks affine consequence"""
    W = orbitResidues(A, st, Kmax)
    W0 = st[2]
    pP = [seededPast(st[0], parentWord(A, st), K) for K in range(Kmax + 1)]
    cP = [seededPast(st[3], st[4], K) for K in range(Kmax + 1)]
    badled = [K for K in range(Kmax + 1)
              if pP[K] + 3**K * W[K] != W0 + A * cP[K]]
    badaff = []
    for K in range(1, Kmax + 1):
        M = 3**K
        Ainv = pow(A, -1, M)
        if cP[K] != (Ainv * (pP[K] - W0)) % M:
            badaff.append(K)
    ok = (not badled) and (not badaff)
    print(f"   {label}: LED:112 K=0..{Kmax}: "
          f"{'PASS' if not badled else 'FAIL at ' + str(badled[:5])}; "
          f"affine childPast=Ainv*(parentPast-W0) mod 3^K: "
          f"{'PASS' if not badaff else 'FAIL at ' + str(badaff[:5])}; W0={W0}, W(K) max = {max(W)}, A = {A}")
    # invariant + W(K) < A (the bank residue bound, coupled_high_residue_lt)
    inv = (st[0] + 4 * st[1] == st[2] + A * st[3]) and st[2] < A
    allres = all(w < A for w in W)
    print(f"      invariant (seed+4*offset = residue+A*carry, residue<A): {inv}; all W(K) < A: {allres}")
    return ok

print("[3a] CANONICAL CUT PACKET (R07 A.12): st = <parentSeed=1, parentOffset=z_s, "
      "childResidue=1+4*z_s, childCarry=0, childTail=T>,  A=4^(3^s),")
print("     T = canonicalTail (s+1) n = (4^(3^(s+1)*n)-1)/3^(s+2), z_s = (lteCoeff s - 1)/3,")
print("     plus the canonical decomposition 4^(3^s*(1+3n)) = (1+3^(s+1)) + 3^(s+2)*(z_s + A*T).")
allok = True
for (s, n) in [(1, 1), (1, 2), (1, 5), (2, 1), (2, 3), (3, 1), (3, 2), (4, 1)]:
    A = 4**(3**s)
    lte = (A - 1) // 3**(s + 1)                      # lteCoeff s
    z = (lte - 1) // 3                              # z_s
    T = (4**(3**(s + 1) * n) - 1) // 3**(s + 2)     # canonicalTail (s+1) n
    st = (1, z, 1 + 4 * z, 0, T)
    # canonical decomposition receipt
    dec = (4**(3**s * (1 + 3*n)) == (1 + 3**(s+1)) + 3**(s+2) * (z + A * T))
    # parentWord at the cut = X = z + A*T is the original suffix of 4^(3^s(1+3n)) above cut s+2
    X = z + A * T
    suffix = (4**(3**s * (1 + 3*n)) - (1 + 3**(s+1))) // 3**(s+2)
    print(f"   s={s} n={n}: decomposition {dec}, parentWord==original suffix {X == suffix}")
    allok &= dec and (X == suffix) and led_check(A, st, 40, f"canonical s={s} n={n}")

print("[3b] PURE DESCENT ZERO-PACKET: st = <0,0,0,0, 4^(m'-1)>, A = 4^(3^s), m = 3^s*u, u = 1+3n,")
print("     m' = 3^(s+1)*n  =>  parentWord = A*childTail = 4^(m-1); parentPast K = 4^m mod 3^K;")
print("     childPast K = 4^m' mod 3^K (the two birth banks are the sheet digit banks).")
for (s, n) in [(1, 1), (1, 4), (2, 1), (2, 5), (3, 3)]:
    A = 4**(3**s)
    u = 1 + 3 * n
    m = 3**s * u
    mp = 3**(s + 1) * n
    st = (0, 0, 0, 0, 4**(mp - 1))
    pw = parentWord(A, st)
    bank_p_ok = all(seededPast(0, pw, K) == pow(4, m, 3**K) for K in range(1, 41))
    bank_c_ok = all(seededPast(0, st[4], K) == pow(4, mp, 3**K) for K in range(1, 41))
    mult_ok = (A * 4**mp == 4**m)     # the descent scale identity itself
    print(f"   s={s} n={n} (m={m}, m'={mp}): A*4^m' = 4^m: {mult_ok}; parentPast K = 4^m mod 3^K: {bank_p_ok};"
          f" childPast K = 4^m' mod 3^K: {bank_c_ok}")
    allok &= mult_ok and bank_p_ok and bank_c_ok and led_check(A, st, 40, f"zero-packet s={s} n={n}")

print("[3c] RANDOM valid coupled states (A = 4^(3^s) and random A = 1 mod 3), 300 states x K<=25:")
random.seed(0xA14C)
bad = 0
for trial in range(300):
    if trial % 2:
        s = random.randint(1, 3); A = 4**(3**s)
    else:
        A = 3 * random.randint(1, 5000) + 1
    ct = random.randint(0, 3**26)
    cc = random.randint(0, 3)
    W0 = random.randint(0, A - 1)
    po = random.randint(0, 10**6)
    ps = W0 + A * cc - 4 * po                     # invariant by construction
    if ps < 0:
        continue
    st = (ps, po, W0, cc, ct)
    W = orbitResidues(A, st, 25)
    pP = [seededPast(ps, parentWord(A, st), K) for K in range(26)]
    cP = [seededPast(cc, ct, K) for K in range(26)]
    if any(pP[K] + 3**K * W[K] != W0 + A * cP[K] for K in range(26)):
        bad += 1
    for K in range(1, 26):
        if cP[K] != (pow(A, -1, 3**K) * (pP[K] - W0)) % 3**K:
            bad += 1000
    if not all(w < A for w in W):
        bad += 1000000
print(f"   random-state LED:112 + affine consequence + W(K)<A: bad = {bad} (0 = all pass)")
print(f"[3] LEDGER TRANSPORT VERDICT: {'ALL PASS' if (allok and bad == 0) else 'FAILURES PRESENT'}")

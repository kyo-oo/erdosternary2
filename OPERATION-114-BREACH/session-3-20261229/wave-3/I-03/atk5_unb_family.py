"""Attack 5b: UNB construction family. (i) FC count by brute force (P=10); (ii) random quiet paths for P=30,31,40:
K_0 = 3j from the path; check 4^K0 quiet below P+3 (oracle), s_max(K_0)=1, K_0 >= 3^(P/2+1), and r(K_0) >= P/2 by definition."""
import sys, random
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/I-03")
import mylib as L
random.seed(7)
# (i) FC brute force, P = 10: #{j mod 3^11, j = 1 mod 3 : 4^(3j) quiet below 13} should be 2^10
P = 10; M = 3 ** (P + 3); cnt = 0
for j in range(1, 3 ** (P + 1), 3):
    if 2 not in L.digits(pow(4, 3 * j, M), P + 3): cnt += 1
print(f'FC brute force P=10: count = {cnt}, 2^P = {2 ** P}, equal: {cnt == 2 ** P}')

def uk(k):
    u = 1
    for i in range(2, k + 1):
        while i % 3 == 0: i //= 3
        u *= i
    return u
def Hmod(c, M, nb):
    H = 0; ck = 1; k = 1
    while 2 * (k - 1) - L.v3fact(k) <= nb:
        ck = ck * c % M
        H = (H + pow(3, 2 * (k - 1) - L.v3fact(k), M) * ck % M * pow(uk(k), -1, M)) % M
        k += 1
    return H
def path(P, rng):
    nb = P + 4; U = L.ustar_limit(nb + 1); Uinv = pow(U, -1, 3 ** (nb + 1))
    c = 1; ntwo = []
    for i in range(1, P + 1):
        opts = [x for x in (0, 1, 2) if (Hmod(c + x * 3 ** i, 3 ** (i + 1), nb) // 3 ** i) % 3 != 2]
        ntwo.append(len(opts))
        c += rng.choice(opts) * 3 ** i
    j = c * Uinv % 3 ** (P + 1)
    return c, j, ntwo
for P in (30, 31, 40):
    NPATH = 60 if P < 40 else 12
    stat = dict(quiet=0, smax1=0, big=0, rbound=0, first2=[], rK=[])
    for t in range(NPATH):
        c, j, ntwo = path(P, random)
        assert j % 3 == 1 and all(x == 2 for x in ntwo)
        K0 = 3 * j; LIM = P + 40
        D = L.oracle_digits(K0, LIM)
        quiet = 2 not in D[:P + 3]
        f2 = D.index(2) if 2 in D else None
        dec = L.decomps(K0)
        r = None
        if f2 is not None:
            U = L.ustar_limit(f2 + 3)
            for rr in range(1, f2 + 2):
                m, E = L.min_v(rr, 2); Nex = 2 + m
                if Nex > f2: r = rr; break          # only decomposition is s=1 if dec == [(1,0,K0//3)]
                P_ = L.predict(0, 1, j, rr, U, 3 ** Nex)
                if 2 in L.digits(P_, Nex): r = rr; break
        stat['quiet'] += quiet; stat['smax1'] += (dec == [(1, 0, K0 // 3)]); stat['big'] += (K0 >= 3 ** (P / 2 + 1))
        if r is not None:
            stat['rK'].append(r); stat['rbound'] += (r >= P / 2)
        stat['first2'].append(f2)
    print(f'P={P}: {NPATH} random paths: 4^K0 quiet below P+3: {stat["quiet"]}; only decomposition s=1: {stat["smax1"]}; '
          f'K0 >= 3^(P/2+1): {stat["big"]};  r(K0) computed for {len(stat["rK"])}, all >= P/2: {stat["rbound"] == len(stat["rK"])}, '
          f'min r(K0) = {min(stat["rK"])}, min first2 = {min(x for x in stat["first2"] if x is not None)} (expected >= P+3)')

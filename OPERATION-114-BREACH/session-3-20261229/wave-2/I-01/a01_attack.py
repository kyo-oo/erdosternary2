"""I-01 attack on A01 Theorems 3, 6, 7, 8, 9 and Corollary (oracle-only where possible)."""
import random, itertools, sys, time
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-01")
from lib import *

N = 640
U = ustar_log(N)
random.seed(101)

def realise(a, s, Lm1, L):
    """j from c mod 3^(Lm1+1) given digit list L (len >= Lm1+1)."""
    m = P3[Lm1 + 1]
    c = sum(L[i] * P3[i] for i in range(Lm1 + 1)) % m
    return c * pow(pow(4, a, m) * U % m, -1, m) % m

def H_series_terms(a, s, j, N):
    """own series: returns list of T_k mod 3^N, k = 1,2,..."""
    n = s + 1
    M = P3[N]
    c = pow(4, a, M) * (j % M) % M * (U % M) % M
    out = []
    k = 1
    fe = 0; fu = 1
    while (k - 1) * n - (k - 1) // 2 < N:
        if k >= 2:
            ve = v3(k); fe += ve; fu = fu * (k // P3[ve]) % M
        val = (k - 1) * n - fe
        if val < N:
            unit = fu * pow(4, (k - 1) * a, M) % M
            out.append(P3[val] * pow(c, k, M) % M * pow(unit, -1, M) % M)
        else:
            out.append(0)
        k += 1
    return out

print("=== (A1) Theorem 3: digit at row i is affine in L_i with unit slope; rows < i unchanged; rows to 600 ===")
cases = [(0, 1), (1, 1), (0, 2), (2, 2), (0, 3), (3, 3), (1, 4), (4, 5), (5, 6), (0, 7), (7, 9), (12, 15)]
tot = ok = 0
oklow = 0
for (a, s) in cases:
    assert 4 ** a < P3[s + 1]
    n = s + 1
    for trial in range(40):
        i = random.randint(n, 600)
        pre = [random.randrange(3) for _ in range(i)]
        pre[0] = random.choice([1, 2])
        ds = []
        Hlow = []
        for Li in (0, 1, 2):
            L = pre + [Li]
            j = realise(a, s, i, L)
            K = a + P3[s] * j
            assert 3 ** 0 == 1 and j % 3 != 0
            ds.append(oracle_dig(K, n + i))
            Hlow.append(oracle_digs(K, n + i))     # all positions <= n+i-1 as well
        tot += 1
        ok += (sorted(ds) == [0, 1, 2])
        # positions below n+i identical for the three choices
        same = all(Hlow[t][:n + i] == Hlow[0][:n + i] for t in (1, 2))
        oklow += same
        if sorted(ds) != [0, 1, 2] or not same:
            print("  VIOLATION", a, s, i, ds, same)
print("affine (three distinct digits {0,1,2}) at random rows i<=600: %d/%d ; lower positions unchanged: %d/%d" % (ok, tot, oklow, tot))

print("=== (A1b) Theorem 3 digit formula with carry, rows n..120, oracle H; Q from own series; Q depends on c mod 3^(p+1) only ===")
def Q_series(a, n, c, prec):
    M = P3[prec + n]
    c = c % M
    Q = 0
    k = 2; fe = 0; fu = 1
    while (k - 2) * n - (k - 1) // 2 < prec + n:
        ve = v3(k); fe += ve; fu = fu * (k // P3[ve]) % M
        val = (k - 2) * n - fe
        if val < prec + n:
            unit = fu * pow(4, (k - 1) * a, M) % M
            Q = (Q + P3[val] * pow(c, k, M) % M * pow(unit, -1, M)) % M
        k += 1
    return Q

rows = okf = 0; hits = canc = mism = 0; okq = totq = 0
for s in range(1, 9):
    n = s + 1
    for a in range(0, amax(s) + 1):
        for _ in range(6):
            j = random.randrange(1, 3 ** 10)
            if j % 3 == 0: j += 1
            Nc = 122
            M = P3[Nc + n]
            c = pow(4, a, M) * j % M * (U % M) % M
            L = digs(c, Nc)
            H = H_oracle(a, s, j, Nc)
            Hd = digs(H, Nc)
            Q = ((H - c) % P3[Nc]) // P3[n]       # from the oracle, valid mod 3^(Nc-n)
            Qd = digs(Q, Nc)
            # series Q agrees with oracle Q
            Qs = Q_series(a, n, c, Nc - n + 1)
            okq += (Qs % P3[Nc - n] == Q % P3[Nc - n]); totq += 1
            # Q_p depends only on c mod 3^(p+1): recompute with c truncated
            p = random.randint(0, Nc - n - 1)
            Qt = Q_series(a, n, c % P3[p + 1], p + 1)
            okq += (Qt % P3[p + 1] == Q % P3[p + 1]); totq += 1
            g = 0
            for i in range(n, Nc):
                tot_ = L[i] + Qd[i - n] + g
                if Hd[i] != tot_ % 3:
                    okf += 0; mism += 1
                    if mism < 5: print("  FORMULA MISMATCH", s, a, j, i)
                rows += 1; okf += (Hd[i] == tot_ % 3)
                g = 1 if tot_ >= 3 else 0
                if L[i] == 2:
                    hits += 1
                    # criterion: cancelled iff Q_{i-n}+g_in != 0 ; recompute g_in is the g before update -> need stored
            # criterion separately
            g = 0
            for i in range(n, Nc):
                if L[i] == 2:
                    crit = (Qd[i - n] + g) % 3 != 0
                    canc += (Hd[i] != 2)
                    if crit != (Hd[i] != 2):
                        mism += 1
                g = 1 if (L[i] + Qd[i - n] + g) >= 3 else 0
print("digit formula rows checked: %d, matches: %d, mismatches(formula+crit): %d" % (rows, okf, mism))
print("hits L_i=2 at rows i>=n: %d, cancelled: %d" % (hits, canc))
print("Q: series == oracle, and truncation-invariance: %d/%d" % (okq, totq))

print("=== (A2) Theorem 6: term k changes digit at its entry row v_k, by delta_k = j^k u_k^-1 mod 3 ===")
totk = okk = 0; eqrows = 0
for n in range(2, 9):
    s = n - 1
    for a in range(0, amax(s) + 1):
        for j in (1, 2, 5, 14, 40):
            T = H_series_terms(a, s, j, 150)
            acc = 0; prev = None
            vk_list = []
            for idx, t in enumerate(T):
                k = idx + 1
                new = (acc + t) % P3[150]
                if k >= 2:
                    # first row where new differs from acc
                    fa = digs(acc, 150); fb = digs(new, 150)
                    first = next((i for i in range(150) if fa[i] != fb[i]), None)
                    fe = 0; f = 1
                    for m in range(2, k + 1): f *= m
                    fe = v3(f); fu = f // P3[fe]
                    vk = (k - 1) * n - fe
                    dk = pow(j, k, 3) * pow(fu % 3, -1, 3) % 3
                    if vk < 150:
                        totk += 1
                        good = (first == vk) and ((fb[vk] - fa[vk]) % 3 == dk) and dk != 0
                        okk += good
                        if not good: print("  ENTRY-ROW VIOLATION n=%d a=%d j=%d k=%d first=%s vk=%d" % (n, a, j, k, first, vk))
                        if k >= 3 and vk == vk_list[-1]:
                            eqrows += 1
                    vk_list.append(vk)
                acc = new
print("entry-row checks (k>=2, v_k<150): %d, ok: %d ; cases with v_k = v_(k-1) included: %d" % (totk, okk, eqrows))

print("=== (A3) Theorem 8: construction c = 2^(a+1) mod 3^(n-1), L_i = 2 on [n, 2n-2], oracle ===")
okc = totc = 0
for s in range(1, 41):
    n = s + 1
    for a in range(0, amax(s) + 1):
        low = digs(pow(2, a + 1, P3[n - 1]), n - 1) if n - 1 > 0 else []
        L = low + [0] + [2] * s
        j = realise(a, s, 2 * n - 2, L)
        K = a + P3[s] * j
        D = oracle_digs(K, n + 2 * n - 1)
        M = P3[2 * n]
        c = pow(4, a, M) * j % M * (U % M) % M
        Lc = digs(c, 2 * n - 1)
        good = (Lc[n:2 * n - 1] == [2] * s) and all(D[n + i] != 2 for i in range(n, 2 * n - 1))
        okc += good; totc += 1
        if not good: print("  FAIL s=%d a=%d" % (s, a))
print("full two-term-zone constructions (s=1..40, all admissible a), oracle: %d / %d" % (okc, totc))

print("=== (A3b) Theorem 8 criterion, exhaustive over ALL digit vectors (n=2,3,4; a=0) ===")
import math
for (a, s) in ((0, 1), (1, 1), (0, 2), (0, 3)):
    n = s + 1
    qinv = pow(2 * pow(4, a, P3[n + 1]), -1, P3[n + 1])
    bad = 0; runs = 0; maxrun = 0
    for vec in itertools.product((0, 1, 2), repeat=2 * n - 1):
        if vec[0] == 0: continue
        c = sum(vec[i] * P3[i] for i in range(2 * n - 1))
        j = realise(a, s, 2 * n - 2, list(vec))
        K = a + P3[s] * j
        D = oracle_digs(K, n + 2 * n - 1)
        q = c * c % P3[n + 1] * qinv % P3[n + 1]
        qd = digs(q, n + 1)
        # cancelled hits in zone
        canc = [i for i in range(n, 2 * n - 1) if vec[i] == 2 and D[n + i] != 2]
        # verify per-row: hit cancelled iff (q_{i-n}+gamma_i)%3 != 0, gamma from the addition c + 3^n q (q exact here)
        g = 0
        for i in range(n, 2 * n - 1):
            if vec[i] == 2:
                crit = (qd[i - n] + g) % 3 != 0
                if crit != (D[n + i] != 2): bad += 1
            g = 1 if (vec[i] + qd[i - n] + g) >= 3 else 0
        # maximal runs of consecutive cancelled hits: criterion of Theorem 8
        i = n
        while i < 2 * n - 1:
            if i in canc:
                r = 0
                while i + r in canc: r += 1
                runs += 1; maxrun = max(maxrun, r)
                i += r
            else:
                i += 1
    print("a=%d s=%d: all digit vectors: per-row criterion mismatches: %d ; maximal runs of cancelled hits: %d, longest %d (<= s=%d)" % (a, s, bad, runs, maxrun, s))

print("=== (A4) Theorem 9: greedy free choice to row 600, ORACLE ONLY; choices per row ===")
for (a, s) in ((0, 1), (1, 1), (0, 3), (1, 4), (4, 6), (0, 8), (12, 15)):
    n = s + 1
    L = [1] + [0] * (n - 1) + [2]
    nottwo = 0; hits = 0
    t0 = time.time()
    for i in range(n + 1, 601):
        ch = []
        for d in (0, 1, 2):
            Li = L + [0] * (i - len(L)) + [d]
            j = realise(a, s, i, Li)
            K = a + P3[s] * j
            if oracle_dig(K, n + i) <= 1:
                ch.append(d)
        if len(ch) != 2: nottwo += 1
        pick = 0 if 0 in ch else 1
        if (i % 7 == n % 7) and 2 in ch: pick = 2; hits += 1
        L = L + [0] * (i - len(L)) + [pick]
    j = realise(a, s, 600, L)
    K = a + P3[s] * j
    D = oracle_digs(K, n + 601)
    M = P3[601]
    c = pow(4, a, M) * j % M * (U % M) % M
    Lc = digs(c, 601)
    quiet = all(D[n + i] <= 1 for i in range(n, 601)) and all(D[p] <= 1 for p in range(n))
    print("a=%d s=%d: rows with #quiet choices != 2: %d ; 4^K quiet at positions 0..%d: %s ; c==L: %s ; #hits placed: %d (%.1fs)" % (a, s, nottwo, n + 600, quiet, Lc == L, hits, time.time() - t0))

print("=== (A4b) exhaustive suffix counts with ORACLE: #quiet suffixes (L_n..L_P) == 2^(P+1-n) ===")
for (a, s, P) in ((0, 1, 9), (1, 1, 9), (0, 3, 11), (0, 6, 14), (2, 2, 10)):
    n = s + 1
    low = [1] + [0] * (n - 1)
    cnt = 0
    for suf in itertools.product((0, 1, 2), repeat=P + 1 - n):
        L = low + list(suf)
        j = realise(a, s, P, L)
        H = digs(H_oracle(a, s, j, P + 2), P + 2)
        if all(H[i] <= 1 for i in range(n, P + 1)):
            cnt += 1
    print("a=%d s=%d P=%d: quiet suffixes %d, predicted %d -> %s" % (a, s, P, cnt, 2 ** (P + 1 - n), cnt == 2 ** (P + 1 - n)))

print("=== (A5) witnesses and the section-5 equivalence (K=4) ===")
for K in (120, 160617, 398808318):
    D = oracle_digs(K, 60)
    f2 = D.index(2) if 2 in D else None
    print("K=%d: first 2 in 4^K at position %s" % (K, f2))
# K = 4 : a=1, s=1, j=1 : c = 4 u*
c4 = 4 * U % P3[40]
Lc = digs(c4, 40)
D4 = oracle_digs(4, 42)
print("K=4: 4^4 digits:", D4[:8], " digits of c=4u* below n=2:", Lc[:2], "  all digits of 4^4 in {0,1}:", all(d <= 1 for d in D4))
print("  => c = 4 u* belongs to Q_{2,1} (quiet rows >= n) and 4^a = 4 is quiet, yet K = a + 3^s j = 4 < 5: the section-5 'formal' statement omits this exception")

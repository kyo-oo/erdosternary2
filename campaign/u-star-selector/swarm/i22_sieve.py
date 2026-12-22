#!/usr/bin/env python3
"""I22 — THE 2-ADIC SIEVE, EXECUTED (Operation 128, Wave I, Lane 4 v2).

A clean word w = sum eps_i 3^i, eps_i in {0,1}, top digit 1, has length L.
w = 4^m = 2^{2m} forces w = 0 mod 2^k for k = 1..2m  (2m bit-equations on
B(m) ~ 1.262m unknowns; margin 2m - B(m) >= 47m/64 - 1).

Stages:
  table : extinction curve N_ex(L,k) for L=6..40, k=1..2L (exact, MITM, uint64-safe)
  rest  : F2-rank law, degeneracy census (all clean w <= 3^30 at/beyond target),
          u* connection (u^{(2)}, lambda=log3/4, j-tests, moment engine), assembly.
Outputs: swarm/I22-data.json + stdout. Two-method verified (brute + MITM).
"""
import numpy as np, json, sys, math, time
from math import log2, floor

T0 = time.time()
def el(): return round(time.time() - T0, 1)
U = np.uint64
MASKS = [U((1 << k) - 1) for k in range(64)]

def low_sums(n):                      # uint64 subset sums of 3^0..3^{n-1}
    a = np.zeros(1, dtype=U); p = U(1)
    for _ in range(n):
        a = np.concatenate([a, a + p]); p = p * U(3)
    return a

def low_list(n):                      # python ints
    a = [0]; p = 1
    for _ in range(n):
        a = a + [x + p for x in a]; p *= 3
    return a

def count_pairs(A, FULL, k):
    """#(a,f): a in A, f in FULL, (a+f) % 2^k == 0.  A,FULL uint64, a+f < 2^64."""
    mask = MASKS[k]
    As = np.sort(A & mask)
    t = (U(1 << k) - (FULL & mask)) & mask
    lo = np.searchsorted(As, t, side='left')
    hi = np.searchsorted(As, t, side='right')
    return int((hi - lo).sum(dtype=np.int64))

def v2(x): return (x & -x).bit_length() - 1

def digits3(x, k):
    ds = []
    for _ in range(k):
        ds.append(x % 3); x //= 3
    return ds

def ter(x):                       # ternary string, MSB first
    if x == 0: return "0"
    ds = []
    while x: ds.append(x % 3); x //= 3
    return "".join(map(str, reversed(ds)))

def B(m):                         # number of ternary digits of 4^m
    w = 4 ** m; L = 1
    while w >= 3 ** L: L += 1
    return L

# ================================================================
def stage_table():
    Nall = {L: {} for L in range(0, 41)}
    for L in range(0, 41):
        L1 = L // 2; L2 = L - L1
        A = low_sums(L1); FULL = low_sums(L2) * U(3 ** L1)
        maxw = (3 ** L - 1) // 2
        for k in range(1, 2 * L + 1):
            if k > 63 or (1 << k) > maxw:
                Nall[L][k] = 1          # only the empty word is 0 mod 2^k
            else:
                Nall[L][k] = count_pairs(A, FULL, k)
        if 1 <= L <= 21:                # brute cross-check (method 2)
            V = low_sums(L)
            for k in range(1, min(2 * L, 22) + 1):
                if (1 << k) <= maxw:
                    c = int(np.count_nonzero((V & MASKS[k]) == 0))
                    assert c == Nall[L][k], (L, k, c, Nall[L][k])
        print(f"[table] L={L:2d}  t={el()}s", flush=True)
    nex = {L: {} for L in range(1, 41)}
    for L in range(1, 41):
        for k in range(1, 2 * L + 1):
            base = Nall[L - 1].get(k, 1)
            nex[L][k] = Nall[L][k] - base
    out = {'Nall': {L: {k: v for k, v in Nall[L].items()} for L in Nall},
           'nex': {L: {k: v for k, v in nex[L].items()} for L in nex}}
    json.dump(out, open('/home/z/my-project/swarm/I22-nex.json', 'w'))
    # summary
    print("\n=== EXTINCTION CURVE (N_ex(L,k): clean words length L, w=0 mod 2^k) ===")
    print("L : k*(L)  N_ex@L,L+1,L+2  tmax(L) margin  |  samples k=L..L+4")
    for L in range(6, 41):
        row = nex[L]
        kstar = max([k for k in row if row[k] > 0], default=0)
        maxw = (3 ** L - 1) // 2
        tmax = 0
        while 4 ** (tmax + 1) <= maxw: tmax += 1
        tmax *= 2
        samp = [row.get(L + d, 0) for d in range(5)]
        print(f"{L:2d} : {kstar:3d}   {samp}   {tmax:3d}  {tmax-kstar:3d}")
    print(f"\n[table done] {el()}s")

# ================================================================
def rank_f2(rows):
    piv = {}
    for r in rows:
        while r:
            p = (r & -r).bit_length() - 1
            if p in piv: r ^= piv[p]
            else: piv[p] = r; break
    return len(piv)

def witness_pass(L, k):
    """all clean words of length exactly L with w % 2^k == 0 (k <= ~60)."""
    L1 = L // 2; L2 = L - L1
    A = low_list(L1); p3 = 3 ** L1; mask = (1 << k) - 1
    d = {}
    for a in A: d.setdefault(a & mask, []).append(a)
    out = []
    for b in low_list(L2):
        if b < 3 ** (L2 - 1): continue          # top digit eps_{L-1} = 1
        t = (-(p3 * b)) & mask
        for a in d.get(t, ()): out.append(a + p3 * b)
    return out

def stage_rest():
    tab = json.load(open('/home/z/my-project/swarm/I22-nex.json'))
    nex = {int(L): {int(k): v for k, v in row.items()} for L, row in tab['nex'].items()}
    R = {}

    # ---------- (2) F2-rank of [bit_j(3^i)] L x k ----------
    rank = {}
    for L in range(1, 41):
        for k in range(1, 2 * L + 1):
            rows = [pow(3, i, 1 << k) for i in range(L)]
            rank[(L, k)] = rank_f2(rows)
    d = {k: k - rank[(k, k)] for k in range(1, 41)}       # deficiency, square case
    print("=== F2-RANK LAW  d(k) = k - rank(k,k): ===")
    print({k: d[k] for k in range(1, 41)})
    kind = {L: min(k for k in range(1, 2 * L + 1) if rank[(L, k)] == L) for L in range(6, 41)}
    print("k where rows become independent (rank=L):", kind)
    fit_ok = all(rank[(L, k)] == min(L, k - d[k])
                 for L in range(1, 41) for k in range(1, min(2 * L, 40) + 1)
                 if k > d[k])
    print("rank(L,k) == min(L, k - d(k)) for k<=40:", fit_ok)
    bad = [(L, k, rank[(L, k)], min(L, k - d[k]))
           for L in range(1, 41) for k in range(1, min(2 * L, 40) + 1)
           if k > d[k] and rank[(L, k)] != min(L, k - d[k])]
    print("first mismatches (L,k,rank,pred):", bad[:12], " total", len(bad))
    print("global defect: min over all (L,k) of min(L,k)-rank:",
          min(min(L, k) - rank[(L, k)] for L in range(1, 41) for k in range(1, 2 * L + 1)))
    print("max |kind(L)-L|:", max(kind[L] - L for L in kind))
    R['d_k'] = d; R['kind'] = kind

    # ---------- (3) DEGENERACY CENSUS ----------
    def tmaxf(L):
        maxw = (3 ** L - 1) // 2; m = 0
        while 4 ** (m + 1) <= maxw: m += 1
        return 2 * m
    census_target = {}
    print("\n=== CENSUS 1: clean words of length L, exactly 0 mod 2^tmax(L) ===")
    for L in range(2, 31):
        k = tmaxf(L)
        ws = witness_pass(L, k) if k >= 1 else None
        if k == 0:
            ws = [1]
        good = []
        for w in ws:
            if w % (1 << k) == 0 and 3 ** (L - 1) <= w <= (3 ** L - 1) // 2:
                good.append(w)
        census_target[L] = good
        if good:
            for w in good:
                print(f"  L={L:2d} tmax={k:2d}  w={w} = {ter(w)}_3  v2={v2(w)}  w/2^v2={w >> v2(w)}")
    print("target set:", sorted(set(w for g in census_target.values() for w in g)))

    print("\n=== CENSUS 2: all clean w < 3^40-ish with v2(w) >= len+1 (excess) ===")
    excess_words = []
    for L in range(2, 41):
        for w in witness_pass(L, L + 1):
            if v2(w) >= L + 1 and w <= (3 ** 40 - 1) // 2:
                excess_words.append((L, w))
    for L, w in sorted(excess_words):
        q = w >> v2(w)
        print(f"  L={L:2d} w={w:12d} = {ter(w)}_3  v2={v2(w)} exc={v2(w)-L}  odd-part q={q} = {ter(q)}_3")
    R['excess'] = [[L, w] for L, w in excess_words]
    R['target_census'] = {str(L): g for L, g in census_target.items()}

    # per-length record achievers
    print("\n=== k*(L) achievers (max 2-adic valuation per length) ===")
    rec = []
    qs = {}
    for L in range(6, 41):
        row = nex[L]
        kstar = max([k for k in row if row[k] > 0], default=0)
        ws = witness_pass(L, kstar) if kstar >= 1 else []
        ws = [w for w in ws if v2(w) == kstar]
        for w in ws[:4]:
            print(f"  L={L:2d} k*={kstar:2d} w={w} = {ter(w)}_3 q={w>>kstar}={ter(w>>kstar)}_3")
            qs.setdefault(w >> kstar, []).append((L, kstar))
        rec.append((L, kstar))
    R['kstar'] = rec
    print("achiever odd-parts q (union):", sorted(qs))
    # the q-family test: for each prime achiever q, ALL k<=60 with q*2^k clean:
    print("\n=== DUAL TREE: q * 2^k clean, per achiever q (k <= 62) ===")
    def clean_ok(x):
        while x:
            if x % 3 == 2: return False
            x //= 3
        return True
    for q in sorted(qs):
        if q % 3 == 0: continue
        ks = [k for k in range(0, 63) if clean_ok(q << k)]
        print(f"  q={q:6d} ({ter(q)}_3): clean k = {ks}")

    # ---------- (4) u* CONNECTION ----------
    print("\n=== u* CONNECTION ===")
    uL = [(4 ** (3 ** L) - 1) // 3 ** (L + 1) for L in range(0, 8)]
    # 2-adic behavior of the 3-adic kernel: u_{L+1} = u_L*((4^{2*3^L}+4^{3^L}+1)/3),
    # multiplier -> 1/3 in Z_2  =>  u_L = 7*3^{1-L} in Z_2 (NO nontrivial 2-adic shadow)
    inv3 = pow(3, -1, 1 << 64)
    nos = all(uL[L] % (1 << 64) == (7 * pow(inv3, L - 1, 1 << 64)) % (1 << 64)
              for L in range(1, 8))
    print("u_L == 7*3^(1-L) in Z_2 for L=1..7 (no 2-adic shadow of u*):", nos)
    u2 = uL[2] % (1 << 64)
    print(f"u_1={uL[1]} u_2={uL[2]} (ladder 7, 9709);  u_2 mod 2^18 = {u2 % (1<<18)}")
    # lambda = log(3)/4 in Z_2 (the exact 2-adic dual of u* = log(4)/3 in Z_3)
    t = 66
    lam64 = (((pow(9, 1 << t, 1 << (t + 3 + 64)) - 1) >> (t + 3))) % (1 << 64)
    lam2b = (((pow(9, 1 << (t + 1), 1 << (t + 4 + 64)) - 1) >> (t + 4))) % (1 << 64)
    assert lam64 == lam2b
    print(f"lambda = log(3)/4 mod 2^64 = {lam64}")
    R['lam'] = lam64
    # dlog: u2 in -<3>?
    def dlog3(y, K):                            # solve 3^a = -y mod 2^K, a < 2^(K-2)
        M = 1 << K
        n = 1 << (K // 2 + 1)
        baby = {}
        x = 1
        for j in range(n):
            baby.setdefault(x % M, j); x = x * 3 % M
        step = pow(pow(3, n, M), -1, M)
        z = (-y) % M; g = step
        for i in range(n + 1):
            if z in baby: return i * n + baby[z]
            z = z * g % M
        return None
    a1 = dlog3(uL[2] % (1 << 32), 32); a2 = dlog3(lam64, 32)
    print(f"dlog_3(-u_2) mod 2^32 = {a1};   dlog_3(-lambda) mod 2^32 = {a2}")
    R['dlog_u2'] = a1; R['dlog_lam'] = a2
    # j-tests on census words: q = w/2^v2 vs the 2-adic kernel lambda
    print("q-tests (q = w/2^v2):  j_lam := q*lambda^-1 mod 2^32 ; dlog3(q) ; dlog3(-q):")
    invlam = pow(lam64, -1, 1 << 32)
    def dlog3p(y, K):
        M = 1 << K; n = 1 << (K // 2 + 1); baby = {}; x = 1
        for j in range(n):
            baby.setdefault(x % M, j); x = x * 3 % M
        step = pow(pow(3, n, M), -1, M); z = y % M
        for i in range(n + 1):
            if z in baby: return i * n + baby[z]
            z = z * step % M
        return None
    for w in [1, 4, 12, 256] + [w for _, w in excess_words]:
        q = w >> v2(w)
        j2 = (q * invlam) % (1 << 32)
        print(f"  w={w:19d} v2={v2(w):2d} q={q:8d}  j_lam={j2:10d}  dlog3(q)={dlog3p(q,32)}  dlog3(-q)={dlog3p((-q)%(1<<32),32)}")
    # 3-adic truncations U_J of u* and their 2-adic valuations
    Lb = 19
    ustar = ((pow(4, 3 ** Lb, 3 ** (Lb + 1 + 24)) - 1) // 3 ** (Lb + 1)) % 3 ** 24
    assert ustar == (((pow(4, 3 ** 18, 3 ** (19 + 24)) - 1) // 3 ** 19) % 3 ** 24)
    ds = digits3(ustar, 24)
    print("u* digits (LSB first, 24):", ds)
    UJ, val = 0, []
    for J in range(1, 25):
        UJ += ds[J - 1] * 3 ** (J - 1)
        val.append((J, UJ, v2(UJ)))
    print("v2(U_J):", val)
    R['ustar_digits'] = ds; R['v2UJ'] = val

    # ---------- MOMENT ENGINE verification ----------
    print("\n=== MOMENT ENGINE: w = sum_n (log3)^n /n! * M_n(S) in Z_2 ===")
    import random
    random.seed(12345)
    ok = True
    for trial in range(200):
        S = sorted(random.sample(range(40), random.randint(1, 20)))
        w = sum(3 ** i for i in S)
        acc = 0
        for n in range(0, 40):
            Mn = sum(pow(i, n, 1 << 70) for i in S) % (1 << 70)
            f = 1
            for x in range(1, n + 1): f *= x
            fv = v2(f); odd = f >> fv
            term = ((pow(4 * lam64, n, 1 << 70) if n else 1) * Mn * pow(odd, -1, 1 << 70)) % (1 << 70)
            wt = 2 * n - fv
            if wt >= 64: break
            acc = (acc + (term << wt)) % (1 << 64)
        ok &= (acc == w % (1 << 64))
    print("moment identity (200 random S):", ok)
    R['moment_ok'] = ok

    # LO fit constant: max over (L,k), k>=L, N_ex>0, of log2(N_ex)+k-L; and per-k max
    print("\n=== LO TAIL FIT: E(k) = max_L [log2 N_ex(L,k) + k - L] (k >= L zone) ===")
    Ek = {}
    for L in range(6, 41):
        for k in range(L, 2 * L + 1):
            n = nex[L].get(k, 0)
            if n > 0:
                e = math.log2(n) + k - L
                Ek[k] = max(Ek.get(k, -9e9), e)
    print({k: round(v, 2) for k, v in sorted(Ek.items())})
    print("implied c in N_ex <= 2^(L-k) * k^c :",
          round(max((v) / math.log2(k) for k, v in Ek.items()), 3))
    print("max rank defect max(L,k)-rank over all L<=40,k<=2L:",
          max(min(L, k) - rank[(L, k)] for L in range(1, 41) for k in range(1, 2 * L + 1)))

    # ---------- ASSEMBLY + two-method agreement ----------
    print("\n=== ASSEMBLY: every m fails the 2-adic sieve at row <= 2m ===")
    rows = []
    for m in range(1, 32):
        L = B(m); ktarget = 2 * m
        row = nex[L]
        kstar = max([k for k in row if row[k] > 0], default=0)
        kill = kstar + 1
        ns = row.get(ktarget, 0)
        # 3-adic method: first digit-2 row of 4^m
        x = 4 ** m; dr = -1
        for p in range(200):
            if x % 3 == 2: dr = p; break
            x //= 3
        rows.append((m, L, ktarget, kill, ns, dr))
        print(f"  m={m:2d} B={L:2d} 2m={ktarget:2d} kill@{kill:2d} margin={ktarget-kill:3d} "
              f"N_ex(B,2m)={ns}  3-adic drop row={dr}")
    R['assembly'] = rows
    json.dump(R, open('/home/z/my-project/swarm/I22-rest.json', 'w'))
    print(f"\n[rest done] {el()}s")

if __name__ == '__main__':
    if sys.argv[1:] == ['table']: stage_table()
    elif sys.argv[1:] == ['rest']: stage_rest()
    else: print("usage: i22_sieve.py table|rest")

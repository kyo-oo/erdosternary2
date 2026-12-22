#!/usr/bin/env python3
"""S15 — Baire class of the socket S = {a in Z3 : M_a cap Z = empty}, M_a = a^-1 E,
plus the rational failure census (minimal witness j for p/q)."""
from math import gcd
import random

UNITS = [n for n in range(1, 51) if n % 3 != 0]   # 3-adic units 1..50

def clean_states(q):
    """C_q = states m in [1-q,1] whose walk m -> (m - ((m*q)%3)*q)//3 never emits digit 2."""
    out = []
    for m0 in range(1 - q, 2):
        m, seen, ok = m0, set(), True
        while m not in seen:
            seen.add(m)
            a = (m * q) % 3
            if a == 2:
                ok = False
                break
            m = (m - a * q) // 3
        if ok:
            out.append(m0)
    return out

def walk_clean(N, q):
    """Exact: is N/q in E (all 3-adic digits of N/q in {0,1})? Cycle detection = exact."""
    m, seen = N, set()
    while True:
        if m in seen:
            return True
        seen.add(m)
        a = (m * q) % 3
        if a == 2:
            return False
        m = (m - a * q) // 3

def min_cantor_multiple(p):
    """Minimal positive integer with base-3 digits in {0,1} divisible by p (residue DP)."""
    g = {}
    for d in range(1, 220):
        pw = 3 ** (d - 1)
        add = {}
        for r, v in list(g.items()) + [(0, 0)]:
            r2, v2 = (r + pw) % p, v + pw
            best = min(g.get(r2, 1 << 200), add.get(r2, 1 << 200))
            if v2 < best:
                add[r2] = v2
        g.update(add)
        if 0 in g:
            return g[0]
    return None

def gen_T(q, Ncap):
    """All N in [1,Ncap] with N/q in E, via the exact IFS  T = C_q u 3T u (q+3T),
    pruned to the box (-q/2, Ncap]."""
    T, seen, stack = set(), set(), list(clean_states(q))
    while stack:
        n = stack.pop()
        if n in seen:
            continue
        seen.add(n)
        if n >= 1:
            T.add(n)
        for c in (3 * n, 3 * n + q):
            if c > Ncap or 2 * c + q <= 0:   # c <= -q/2 => all descendants negative
                continue
            if c not in seen:
                stack.append(c)
    return sorted(T)

def provenance(N, q):
    """Walk N down to the region; sigma = terminal clean state. sigma=0 <=> j*alpha integer."""
    m, w = N, 0
    while not (1 - q <= m <= 1):
        a = (m * q) % 3
        m = (m - a * q) // 3
        w += 1
    return w, m

def main():
    print("=== C_q: negative clean states (non-integer clean rationals -P/(3^T-1) live here) ===")
    Cq = {q: clean_states(q) for q in UNITS}
    rich = sorted(q for q in UNITS if any(x < 0 for x in Cq[q]))
    print("q with C_q != {0,*}: ", rich)
    for q in rich:
        print(f"   C_{q} = {sorted(Cq[q])}")

    print("\n=== c_p : minimal positive Cantor multiple ===")
    cp = {}
    for p in UNITS:
        cp[p] = min_cantor_multiple(p)
        x, ok = cp[p], True
        while x:
            if x % 3 == 2: ok = False
            x //= 3
        assert ok and cp[p] % p == 0
    print("c_p =", cp)
    print("max c_p =", max(cp.values()), "at p =", max(cp, key=lambda z: cp[z]))

    pairs = [(p, q) for p in UNITS for q in UNITS if gcd(p, q) == 1]
    Ncap = max(q * cp[p] for p, q in pairs)
    print("\npairs:", len(pairs), " Ncap (= max q*c_p):", Ncap)

    print("\n=== census: minimal witness N in T_q divisible by p; j = N/p ===")
    res = {}
    for q in UNITS:
        Tq = gen_T(q, Ncap)
        ps = [p for p in UNITS if gcd(p, q) == 1]
        found = {}
        for N in Tq:
            for p in ps:
                if p not in found and N % p == 0:
                    found[p] = N
            if len(found) == len(ps):
                break
        for p in ps:
            assert p in found, (p, q)     # exhaustiveness: q*c_p in T_q always
            res[(p, q)] = found[p]

    js = {k: res[k] // k[0] for k in res}
    # provenance split: sigma=0 (witness j*alpha = integer Cantor) vs sigma<0 (rational Cantor pt)
    fam = {}
    for (p, q), N in res.items():
        w, sig = provenance(N, q)
        fam[(p, q)] = (sig == 0, w, sig)
    n_int = sum(1 for v in fam.values() if v[0])
    print(f"ALL {len(res)} unit pairs p/q (p,q<=50, coprime) FAIL S  (minimal witness exists)")
    print(f"witness family: integer-Cantor (sigma=0): {n_int} | non-integer rational Cantor point (sigma<0): {len(res)-n_int}")
    jmax = max(js, key=lambda k: js[k])
    print("max minimal j:", js[jmax], "at p/q =", jmax, " (witness N =", res[jmax], ")")
    jmin_pairs = [k for k in js if js[k] == 1]
    print("pairs with j=1 (alpha itself in E):", len(jmin_pairs), "e.g.", sorted(jmin_pairs)[:12])

    # verify: full minimality for small j, cleanliness for all
    bad = 0
    for (p, q), N in res.items():
        j = N // p
        assert N % p == 0 and walk_clean(N, q)
        if j <= 1500:
            for jj in range(1, j):
                if walk_clean(jj * p, q):
                    bad += 1
                    print("BUG: smaller witness", (p, q), jj)
                    break
    print("full minimality re-verified for all pairs with j<=1500; bugs:", bad)

    # spot examples
    print("\nexamples (p/q -> minimal j, j*p/q clean value):")
    for (p, q) in [(1,1),(2,1),(7,1),(13,1),(1,2),(5,2),(2,5),(1,8),(5,8),(7,13),(47,50),(49,50),(43,47),(1,4),(1,7),(1,10),(11,13),(1,11)]:
        N = res[(p, q)]
        print(f"   {p}/{q}: j = {N//p}   (j*alpha = {N}/{q})")

    # MC genericity sanity: random units are dirty on all small multiples
    random.seed(1)
    fails = 0
    for _ in range(400):
        digs = [random.randrange(3) for _ in range(80)]
        a = sum(d * 3**i for i, d in enumerate(digs))
        if digs[0] == 0: continue
        for j in range(1, 13):
            x, k, seen2 = j * a, 0, set()
            ok = True
            while k < 70:
                if x in seen2: break
                seen2.add(x)
                if (x % 3) == 2: ok = False; break
                x //= 3
                k += 1
            if ok: fails += 1
    print("\nMC sanity: random-unit multiple-clean failures among 400 samples, j<=12, 70 digits:", fails)

    # Pi02-hardness reduction sanity (INF side): sparse 2-slot encoding, small j
    H = [2**(2**(w+1)) for w in range(12)]
    A = [h for h in H]; B = [h + h//2 for h in H]
    alpha = 1
    for w in range(12):
        alpha += 2 * 3**A[w] + 3**B[w]
    M = 3**(B[-1] + 40)
    dirty_ok = True
    for j in range(1, 120):
        u = j
        while u % 3 == 0: u //= 3
        x = (u * alpha) % M
        found2 = False
        for pos in range(0, B[-1] + 20):
            if (x // 3**pos) % 3 == 2: found2 = True; break
        if not found2: dirty_ok = False; print("reduction sanity: j =", j, "not dirty in range")
    print("reduction sanity (INF beta): all j<120 have a 2-digit below pos", B[-1]+20, ":", dirty_ok)

    with open("/home/z/my-project/socketwar/S15-census.txt", "w") as f:
        f.write("# S15 rational failure census: p q j_min N=j*p sigma W  (units 1..50, coprime)\n")
        for (p, q) in sorted(res, key=lambda k: (js[k], k)):
            N = res[(p, q)]; si, w, sig = fam[(p, q)]
            f.write(f"{p:3d} {q:3d} {N//p:12d} {N:16d} sigma={sig:4d} W={w:3d} int={int(si)}\n")
    print("\ncensus table -> S15-census.txt")

if __name__ == "__main__":
    main()

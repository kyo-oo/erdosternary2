#!/usr/bin/env python3 -I
"""F02 Part 2: the orbit 4^K, K=5..60. Positions of 2 in 4^K, the first column of 4^{K+1}
that is a 2, the (carry, pair) pattern of 4^K that forces it, and the carry-determining
suffix length (reset analysis). Exact oracle: d_p(4^K) = pow(4,K,3**(p+1)) // 3**p % 3."""
import sys

def dig(K, p):
    return pow(4, K, 3**(p+1)) // 3**p % 3

def ndig(K):
    n = 1
    while pow(4, K, 3**n) != pow(4, K, 3**(n+1)):  # top digit nonzero: value changes when adding a column
        n += 1
    return n

def digit_list(K):
    n = 1
    x = 4**K
    ds = []
    while x:
        ds.append(x % 3); x //= 3
    return ds

def first_bad_next(ds):
    """run the one-step carry automaton on digits ds (LSB-first, 4^K) and return
    (p*, C_{p*}, d_{p*-1}, d_{p*}) at the first column where 4*(that number) gets digit 2,
    plus the carry-determining info: index of last reset q (s_q != 2) below p*."""
    C = 0
    resets = []  # columns q where s_q != 2 (carry determined there)
    allc = []
    for p in range(len(ds) + 2):
        d_p = ds[p] if p < len(ds) else 0
        d_prev = ds[p-1] if p >= 1 else 0
        s = d_p + d_prev
        T = C + s
        if T % 3 == 2:
            # carry-determining suffix: last q < p with s_q != 2
            q = resets[-1] if resets else None
            return p, C, d_prev, d_p, q
        allc.append(C)
        if s != 2:
            resets.append(p)
        C = T // 3
    return None

def main():
    out = []
    out.append("K | ndig | #2s | first2(4^K) | positions of 2 in 4^K | p*=first2(4^(K+1)) | (C_{p*}, d_{p*-1}, d_{p*}) of 4^K | last reset q (<p*) | suffix len p*-q")
    rows = []
    for K in range(5, 61):
        ds = digit_list(K)
        pos = [p for p, d in enumerate(ds) if d == 2]
        fb = first_bad_next(ds)
        p, C, a, b, q = fb
        rows.append((K, len(ds), len(pos), pos[0] if pos else None, pos, p, (C, a, b), q, (p - q) if q is not None else p))
        out.append(f"{K} | {len(ds)} | {len(pos)} | {pos[0] if pos else None} | {pos} | {p} | ({C},{a},{b}) | {q} | {(p-q) if q is not None else p}")
    # check: p* computed by the automaton equals first2(4^(K+1)) by the oracle
    bad = 0
    for r in rows:
        K = r[0]
        ds = digit_list(K+1)
        if r[5] != ds.index(2):
            bad += 1
    out.append(f"check automaton p* == oracle first2(4^(K+1)) for K=5..60: mismatches = {bad}")
    # distribution of forcing patterns and suffix lengths
    from collections import Counter
    out.append("forcing (C,a,b) pattern counts over K=5..60: " + str(Counter(r[6] for r in rows)))
    out.append("suffix length p*-q counts: " + str(sorted(Counter(r[8] for r in rows).items())))
    out.append("max suffix length: " + str(max(r[8] for r in rows)))
    # sanity: 4^K digit-2 positions by oracle for a few K
    for K in (5, 6, 20, 60):
        ds = digit_list(K)
        orc = [dig(K, p) for p in range(len(ds))]
        out.append(f"oracle check K={K}: oracle digits == direct: {orc == ds}; digits LSB-first: {''.join(map(str, ds))}")
    txt = "\n".join(out)
    print(txt)
    open(sys.argv[1], 'w').write(txt + "\n")

main()

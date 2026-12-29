#!/usr/bin/env python3
"""
KA-02 (K-WAVE / OPERATION 114) — GT-F0 COPY-THROUGH THEOREM.
Task 1: depth-1 sweep over the five non-quiet F0 cores + calibration bases:
        for every j in [1, span(c^3)+30] compute (c*(3^j+1))^3 fully and check
        quietness; find the EXACT stable threshold law.
Task 4: SECOND METHOD for 562 (and all bases): brute-force full expansion
        (n**3, ternary digit extraction) vs block-prediction (superposition of
        the four translated copies of supp(c^3) at offsets 0, j+1, 2j+1, 3j).
Exact integer arithmetic only. All receipts printed to stdout.
"""
import sys

def tern(X):
    d = []
    while X:
        d.append(X % 3); X //= 3
    return d

def quiet(X): return all(t <= 1 for t in tern(X))
def span(X): return len(tern(X))
def first2(X):
    for p, t in enumerate(tern(X)):
        if t == 2: return p
    return -1
def supp(X): return [i for i, t in enumerate(tern(X)) if t == 1]
def v3(X):
    k = 0
    while X % 3 == 0:
        X //= 3; k += 1
    return k
def SIG(j): return (0, j + 1, 2 * j + 1, 3 * j)

def superpose(P, shifts):
    """multiplicity map of exponents in sum_{s in shifts} sum_{i in P} 3^(s+i)"""
    m = {}
    for s in shifts:
        for i in P:
            m[s + i] = m.get(s + i, 0) + 1
    return m

CORES = [562, 7489, 61933, 1959572833924, 653190945016]
CALIB = [1, 3, 9, 1686]          # c=1: a_0=1 branch; 3,9,1686: a_0=0 branch (1686=3*562)

G = dict(pairs=0, ident=0, quiet_cnt=0, cf_quiet=0, coll_quiet=0,
         cf_notquiet=0, coll_notquiet=0, dv_match=0, span_ok=0)
PROVEN_FAILS = []
EVIDENCE_NOTES = []

def sweep(c, jmax, tag, detail=False):
    c3 = c ** 3
    d3 = tern(c3)
    assert all(t <= 1 for t in d3), "c^3 not quiet ?!"
    P = supp(c3)
    M = len(d3)
    a0 = d3[0]
    minP, maxP = min(P), max(P)
    D = maxP - minP
    # structural receipt: lowest 1-digit of c^3 sits at 3*v3(c)
    if minP != 3 * v3(c):
        PROVEN_FAILS.append(f"{tag}: minP={minP} != 3*v3(c)={3*v3(c)}")
    print()
    print("=" * 78)
    print(f"BASE {tag}: c = {c}")
    print(f"  c%3 = {c%3}  v3(c) = {v3(c)}  first2(c) = {first2(c)}  quiet(c) = {quiet(c)}"
          f"   [core must be NON-quiet, first2 >= 0]")
    print(f"  c^3 quiet: True   M = span(c^3) = {M}   |P| = {len(P)}   minP = {minP}  maxP = {maxP}"
          f"   D = maxP-minP = {D}   a_0 = {a0}")
    print(f"  PREDICTED exact stable threshold T = D+2 = {D+2}   (= M+1-3*v3(c) = {M+1-minP})")
    print(f"  brief's claimed clean threshold:  M+2 = {M+2}")
    print(f"  {'j':>4} {'brute quiet':>11} {'block collfree':>14} {'span(cube)':>10} {'3j+M':>6} {'dvmatch':>7}  2-positions")
    res = {}
    for j in range(1, jmax + 1):
        # identity receipt: (3^j+1)^3 = 3^{3j} + 3^{2j+1} + 3^{j+1} + 1
        assert (3 ** j + 1) ** 3 == 3 ** (3 * j) + 3 ** (2 * j + 1) + 3 ** (j + 1) + 1
        G['ident'] += 1
        n = c * (3 ** j + 1)
        cube = n ** 3                        # METHOD 1: brute full expansion
        dv = tern(cube)
        q = all(t <= 1 for t in dv)
        m = superpose(P, SIG(j))             # METHOD 2: block prediction
        cf = all(v == 1 for v in m.values())
        twos = [p for p, t in enumerate(dv) if t == 2]
        G['pairs'] += 1
        dvm = None
        if q:
            G['quiet_cnt'] += 1
            if cf: G['cf_quiet'] += 1
            else:
                G['coll_quiet'] += 1
                EVIDENCE_NOTES.append(f"{tag}: j={j} quiet DESPITE block collision (carry-resolved!)")
            E = sorted(m)
            pv = [0] * (E[-1] + 1)
            for e in E: pv[e] = 1
            dvm = (dv == pv)
            if dvm: G['dv_match'] += 1
            else: EVIDENCE_NOTES.append(f"{tag}: j={j} quiet but digit-vector != superposition")
            if len(dv) == 3 * j + M: G['span_ok'] += 1
            else: PROVEN_FAILS.append(f"{tag}: j={j} quiet but span {len(dv)} != 3j+M={3*j+M}")
        else:
            if cf:
                G['cf_notquiet'] += 1
                PROVEN_FAILS.append(f"{tag}: j={j} collision-free but NOT quiet (contradicts proof!)")
            else:
                G['coll_notquiet'] += 1
        res[j] = (q, cf, twos, len(dv))
        if detail or j <= 4 or j in (M - 1, M, M + 1, M + 2) or j == jmax:
            tw = str(twos[:8]) + ('...' if len(twos) > 8 else '')
            print(f"  {j:>4} {str(q):>11} {str(cf):>14} {len(dv):>10} {3*j+M:>6} {str(dvm):>7}  {tw}")
    T = None
    for t in range(1, jmax + 1):
        if all(res[x][0] for x in range(t, jmax + 1)):
            T = t; break
    qset = [j for j in range(1, jmax + 1) if res[j][0]]
    print(f"  OBSERVED stable threshold T = {T}   [predicted D+2 = {D+2}; M+1 = {M+1}; brief M+2 = {M+2}]")
    print(f"  quiet j's in [1,{jmax}]: {qset}")
    mism = [j for j in range(1, jmax + 1) if res[j][0] != res[j][1]]
    print(f"  quiet != collision-free at: {mism if mism else 'NOWHERE (biconditional holds on full sweep)'}")
    # ---- PROVEN-tier checks (crash on violation) ----
    if T != D + 2:
        PROVEN_FAILS.append(f"{tag}: observed T={T} != D+2={D+2}")
    if not all(res[j][0] for j in range(D + 2, jmax + 1)):
        PROVEN_FAILS.append(f"{tag}: some j >= D+2 not quiet (contradicts proof!)")
    if not all(res[j][0] for j in range(M + 1, jmax + 1)):
        PROVEN_FAILS.append(f"{tag}: some j >= M+1 not quiet (contradicts proof!)")
    j0 = D + 1
    if res[j0][0] or (3 * (D + 1) + minP not in res[j0][2]):
        PROVEN_FAILS.append(f"{tag}: j=D+1={j0} should have digit 2 at {3*(D+1)+minP}")
    else:
        print(f"  RECEIPT: j=D+1={j0} NOT quiet, digit 2 at position 3(D+1)+minP = "
              f"{3*(D+1)+minP} (present: {3*(D+1)+minP in res[j0][2]})")
    if a0 == 1 and D != M - 1:
        PROVEN_FAILS.append(f"{tag}: a_0=1 should force D=M-1")
    if a0 == 0 and not res[M][0]:
        PROVEN_FAILS.append(f"{tag}: a_0=0 base should be quiet at j=M={M}")
    return res

def main():
    print(__doc__)
    print("python:", sys.version.split()[0])
    print()
    # ---- receipts about the core list itself ----
    assert 562 * (3 ** 19 + 1) == 653190945016
    print("VERIFIED: 653190945016 == 562*(3^19+1)  ==> brief core #5 is a DEPTH-1 forest")
    print("          member of 562 at j = 19 = span(562^3)+1 = M+1 (refutes necessity of brief's M+2).")
    print(f"VERIFIED: all five cores < 3^26: {all(c < 3 ** 26 for c in CORES)}")
    print(f"VERIFIED: all five cores ≡ 1 (mod 3): {[c % 3 for c in CORES]}")
    for c in CORES:
        sweep(c, span(c ** 3) + 30, f"CORE-{CORES.index(c)+1}", detail=(c == 562))
    for c in CALIB:
        sweep(c, span(c ** 3) + 30, f"CALIB c={c}", detail=False)
    print()
    print("=" * 78)
    print("GRAND SUMMARY (Task 1 + Task 4) — exact counts:")
    for k, v in G.items(): print(f"  {k:16s} = {v}")
    print("  PROVEN_FAILS   :", PROVEN_FAILS if PROVEN_FAILS else "NONE")
    print("  EVIDENCE_NOTES :", EVIDENCE_NOTES if EVIDENCE_NOTES else "NONE")
    sys.exit(1 if PROVEN_FAILS else 0)

if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
KA-02 Task 2 (+3): DEPTH-2 / DEPTH-3 / DEPTH-4 forest verification for cores
562 and 7489, plus falsification shots.
Brief claims depth-2 verified to 174 trits; we extend: depth-3 at 1215 / 1663
cube-trits (405 / 555 number-trits), depth-4 at 4863 cube-trits, all >= 220.
Every verdict computed THREE ways: (1) brute n**3 + digit extraction,
(2) 4^d-block superposition of supp(c^3) at all sums of the per-factor offsets,
(3) iterated depth-1 law (span bookkeeping). Exact integer arithmetic.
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
def SIG(j): return (0, j + 1, 2 * j + 1, 3 * j)

def superpose(P, shifts):
    m = {}
    for s in shifts:
        for i in P:
            m[s + i] = m.get(s + i, 0) + 1
    return m

FAILS = []
TALLY = dict(runs=0, quiet_runs=0, bad_runs=0, dv_match=0, span_ok=0, agree3=0)

def info(c):
    c3 = c ** 3
    P = supp(c3)
    return dict(c=c, c3=c3, M=span(c3), P=P, minP=min(P), maxP=max(P), D=max(P) - min(P))

def chain(c, js):
    """n = c * prod(3^j+1); returns full analysis."""
    I = INFO[c]
    n = c
    for j in js: n *= 3 ** j + 1
    cube = n ** 3
    dv = tern(cube)
    q = all(t <= 1 for t in dv)
    shifts = [0]
    for j in js:
        shifts = [s + t for s in shifts for t in SIG(j)]   # 4^d shifts, with multiplicity
    m = superpose(I['P'], shifts)
    cf = all(v == 1 for v in m.values())
    return dict(n=n, cube=cube, dv=dv, q=q, cf=cf, span=len(dv),
                span_pred=I['M'] + 3 * sum(js), js=list(js),
                twos=[p for p, t in enumerate(dv) if t == 2])

def report(r, tag, expect):
    """expect in {'quiet','bad','record'}"""
    TALLY['runs'] += 1
    if r['q']: TALLY['quiet_runs'] += 1
    else: TALLY['bad_runs'] += 1
    line = (f"  {tag:34s} js={str(r['js']):18s} quiet={str(r['q']):5s} collfree={str(r['cf']):5s} "
            f"span(cube)={r['span']:5d} (pred {r['span_pred']}) span(n)={span(r['n']):5d} "
            f"first2(n)={first2(r['n']):4d} n%3={r['n'] % 3}")
    print(line)
    if r['q']:
        # digit-vector == superposition indicator (second method, hard check)
        shifts = [0]
        for j in r['js']: shifts = [s + t for s in shifts for t in SIG(j)]
        m = superpose(INFO_C[r['c_ref']]['P'], shifts)
        E = sorted(m)
        pv = [0] * (E[-1] + 1)
        for e in E: pv[e] = 1
        if r['dv'] == pv: TALLY['dv_match'] += 1
        else: FAILS.append(f"{tag}: quiet but dv != superposition")
        if r['span'] == r['span_pred']: TALLY['span_ok'] += 1
        else: FAILS.append(f"{tag}: span {r['span']} != predicted {r['span_pred']}")
        if r['n'] % 3 != 1: FAILS.append(f"{tag}: n%3 != 1")
        if first2(r['n']) < 0: FAILS.append(f"{tag}: product n is QUIET (not a falsifier!)")
    if expect == 'quiet' and not r['q']:
        FAILS.append(f"{tag}: expected quiet, got NOT quiet")
    if expect == 'bad' and r['q']:
        FAILS.append(f"{tag}: expected NOT quiet, got quiet")

def run(c, js, tag, expect='quiet'):
    r = chain(c, js)
    r['c_ref'] = c
    report(r, tag, expect)
    return r

def depth2_sweep(c):
    I = INFO[c]
    M = I['M']
    for j1 in (M + 1, M + 2):
        n1 = c * (3 ** j1 + 1)
        cube1 = n1 ** 3
        M1 = span(cube1)
        if M1 != 3 * j1 + M: FAILS.append(f"c={c} j1={j1}: M1={M1} != 3j1+M={3*j1+M}")
        P1 = supp(cube1)
        D1 = max(P1) - min(P1)
        if D1 != I['D'] + 3 * j1: FAILS.append(f"c={c} j1={j1}: D1={D1} != D+3j1={I['D']+3*j1}")
        if n1 % 3 != c % 3: FAILS.append(f"c={c} j1={j1}: mod-3 invariant broken")
        print()
        print(f"--- {c} DEPTH-2 SWEEP: j1 = {j1}  (M1 = 3*{j1}+{M} = {M1}, D1 = {D1}, "
              f"predicted exact 2nd threshold T2 = D1+2 = {D1+2}) ---")
        print(f"  {'j2':>5} {'quiet':>6} {'collfree16':>10} {'collfree4':>9} {'2-positions (head)'}")
        res = {}
        for j2 in range(M1 - 3, M1 + 6):
            n2 = n1 * (3 ** j2 + 1)
            cube2 = n2 ** 3
            dv = tern(cube2)
            q = all(t <= 1 for t in dv)
            m16 = superpose(I['P'], [s1 + s2 for s1 in SIG(j1) for s2 in SIG(j2)])
            cf16 = all(v == 1 for v in m16.values())
            m4 = superpose(P1, SIG(j2))
            cf4 = all(v == 1 for v in m4.values())
            if cf16 != cf4: FAILS.append(f"c={c} j1={j1} j2={j2}: 16-block vs 4-block disagree")
            else: TALLY['agree3'] += 1
            twos = [p for p, t in enumerate(dv) if t == 2]
            res[j2] = (q, cf16, twos)
            tw = str(twos[:6]) + ('...' if len(twos) > 6 else '')
            print(f"  {j2:>5} {str(q):>6} {str(cf16):>10} {str(cf4):>9}  {tw}")
        T2 = None
        for t in sorted(res):
            if all(res[x][0] for x in res if x >= t): T2 = t; break
        print(f"  OBSERVED T2 = {T2}   [predicted D1+2 = {D1+2} = M1+1 = {M1+1}; brief-clean M1+2 = {M1+2}]")
        if T2 != M1 + 1: FAILS.append(f"c={c} j1={j1}: T2={T2} != M1+1={M1+1}")
        if res[M1][0] or (3 * M1 not in res[M1][2]):
            FAILS.append(f"c={c} j1={j1}: j2=M1={M1} should fail with 2 at 3*M1={3*M1}")
        else:
            print(f"  RECEIPT: j2 = M1 = {M1} NOT quiet with digit 2 at 3*M1 = {3*M1} (exact margin).")
        if not res[M1 + 1][0] or not res[M1 + 2][0]:
            FAILS.append(f"c={c} j1={j1}: j2 = M1+1 or M1+2 should be quiet")
        # brief-literal reading: j2 >= span(product NUMBER)+2  (span of n1, not of its cube)
        j2lit = span(n1) + 2
        n2 = n1 * (3 ** j2lit + 1)
        q2 = quiet(n2 ** 3)
        print(f"  BRIEF-LITERAL TEST (span of the product NUMBER {span(n1)} + 2 = {j2lit}): "
              f"cube quiet = {q2}   [true threshold = {M1+1}; literal reading is {'WRONG' if not q2 else 'accidentally ok'}]")
        if not q2:
            print(f"    ==> span(number)+2 reading FALSIFIED; correct law: j2 >= span(n1^3)+1 = M1+1.")
    return

def main():
    print(__doc__)
    print("python:", sys.version.split()[0])
    global INFO, INFO_C
    INFO_C = {562: info(562), 7489: info(7489)}
    INFO = INFO_C
    for c in (562, 7489):
        I = INFO[c]
        print(f"\nCORE {c}: M = span(c^3) = {I['M']}, D = {I['D']}, |P| = {len(I['P'])}, a_0 = {I['minP'] == 0}")
    print("\n" + "=" * 78)
    print("SECTION A — DEPTH-2 THRESHOLD SWEEPS (j2 over [M1-3, M1+5] at j1 = M+1 and M+2)")
    for c in (562, 7489):
        depth2_sweep(c)
    print("\n" + "=" * 78)
    print("SECTION B — FALSIFICATION SHOTS at j1 = M+1 (small/near/equal second shifts)")
    I = INFO[562]; j1 = I['M'] + 1
    for j2 in (j1, j1 + 1, j1 + 2, j1 + 3):
        r = chain(562, [j1, j2]); r['c_ref'] = 562
        report(r, f"562 shot j2=j1+{j2-j1}", 'record')
    print("  [equal shifts: (j+1)+(2j+1) = (2j+1)+(j+1) double-counts one translate => collision]")
    print("\n" + "=" * 78)
    print("SECTION C — DEPTH-2 BIG RUNS (>= 174 trits under BOTH readings: cube-span and number-span)")
    run(562, [19, 160], "562 depth-2 big")
    run(7489, [26, 200], "7489 depth-2 big")
    print("\n" + "=" * 78)
    print("SECTION D — DEPTH-3 (EXTENSION past brief's 174: minimal-gap chains, >= 220 trits)")
    I = INFO[562]; j1 = I['M'] + 1
    M1 = 3 * j1 + I['M']; j2 = M1 + 1; M2 = 3 * j2 + M1; j3 = M2 + 1; M3 = 3 * j3 + M2
    print(f"562 chain: j1={j1}, M1={M1}, j2={j2}, M2={M2}, j3={j3}, M3={M3} (cube-span)")
    for jj in (M2 - 1, M2, M2 + 1, M2 + 2):
        r = chain(562, [j1, j2, jj]); r['c_ref'] = 562
        exp = 'bad' if jj == M2 else ('quiet' if jj == M2 + 1 else 'record')
        report(r, f"562 depth-3 j3={jj}", exp)
        if jj == M2:
            print(f"    RECEIPT: j3 = M2 = {M2}: digit 2 at 3*M2 = {3*M2}: {3*M2 in r['twos']}")
    run(562, [j1, j2, j3], "562 depth-3 minimal", 'quiet')
    I = INFO[7489]; j1 = I['M'] + 1
    M1 = 3 * j1 + I['M']; j2 = M1 + 1; M2 = 3 * j2 + M1; j3 = M2 + 1; M3 = 3 * j3 + M2
    print(f"7489 chain: j1={j1}, M1={M1}, j2={j2}, M2={M2}, j3={j3}, M3={M3} (cube-span)")
    for jj in (M2 - 1, M2, M2 + 1, M2 + 2):
        r = chain(7489, [j1, j2, jj]); r['c_ref'] = 7489
        exp = 'bad' if jj == M2 else ('quiet' if jj == M2 + 1 else 'record')
        report(r, f"7489 depth-3 j3={jj}", exp)
        if jj == M2:
            print(f"    RECEIPT: j3 = M2 = {M2}: digit 2 at 3*M2 = {3*M2}: {3*M2 in r['twos']}")
    run(7489, [j1, j2, j3], "7489 depth-3 minimal", 'quiet')
    # brief-clean chain (all gaps = span of cube + 2, per brief)
    run(562, [20, 80, 320], "562 brief-clean depth-3", 'quiet')
    print("\n" + "=" * 78)
    print("SECTION E — DEPTH-4 BONUS (562, minimal gaps)")
    I = INFO[562]
    M1 = 3 * 19 + I['M']; M2 = 3 * 76 + M1; M3 = 3 * 304 + M2
    r = chain(562, [19, 76, 304, M3]); r['c_ref'] = 562
    report(r, "562 depth-4 j4=M3 (expect bad)", 'bad')
    print(f"    RECEIPT: j4 = M3 = {M3}: digit 2 at 3*M3 = {3*M3}: {3*M3 in r['twos']}")
    run(562, [19, 76, 304, M3 + 1], "562 depth-4 minimal", 'quiet')
    print("\n" + "=" * 78)
    print("SECTION F — CROSS-CONSISTENCY (depth-2 from 562 == depth-1 from brief core #5)")
    na = 562 * (3 ** 19 + 1) * (3 ** 76 + 1)
    nb = 653190945016 * (3 ** 76 + 1)
    print(f"  562*(3^19+1)*(3^76+1) == 653190945016*(3^76+1): {na == nb};  cube quiet: {quiet(na**3)}")
    if na != nb or not quiet(na ** 3): FAILS.append("cross-consistency failed")
    print()
    print("=" * 78)
    print("DEPTH SUMMARY — exact counts:")
    for k, v in TALLY.items(): print(f"  {k:12s} = {v}")
    print("  FAILS:", FAILS if FAILS else "NONE")
    sys.exit(1 if FAILS else 0)

if __name__ == "__main__":
    main()

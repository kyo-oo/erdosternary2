#!/usr/bin/env python3
"""KG-05 Task 1 — THE CASCADE LAW: independent re-verification + full solution table.
Corrected form (KE-07 MISMATCH-A / KF-07): for X >= 4 quiet, 4|X, with an odd run:
  first2(X/4) = end of first odd maximal 1-run + 1, with d_end(X/4) = 1, d_{end+1}(X/4) = 2.
Also: biconditional half (Bridge B), silent-case tiling receipts, second-order ripple/
recovery laws, edge cases (X=4, 28, 112, 256, 352), deep random fires, slice counts
vs KA-09-F closed forms and vs KE-07's 3^18 counts (61,611 fires / 4,180 silent)."""
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-05")
from kg05_lib import (tri, tri9, from_tri, quiet, quiet9, first2, first2_from_digits,
                      runs1, isolated, gaps_of, casc_step, cascade_Y,
                      CASC_TABLE, CASC_STATES, ka09f_counts, fib)
from random import Random

def log(*a):
    print(*a, flush=True)

def check_cascade_on(X, xd=None, stats=None):
    """Full per-X check. Returns 'SILENT' or 'FIRE'. Raises on any law violation."""
    if xd is None:
        xd = tri(X)
    assert X % 4 == 0 and quiet(X)
    # machine vs big-int (two methods): machine digits of X/4
    res = cascade_Y(xd)
    assert res is not None, f"machine failed to absorb: X={X}"
    yd, n_tail = res
    Y = X // 4
    assert from_tri(yd) == Y, f"machine value mismatch X={X}"
    assert yd == tri(Y), f"machine digits vs divmod digits mismatch X={X}"
    runs = runs1(X)
    if all(L % 2 == 0 for (_, L) in runs):
        # SILENT: Bridge B forward: X/4 quiet; T-bijection: X/4 isolated, 1s at
        # domino left edges e, e+2, ..., e+2l-2 of each run [e, 2l].
        assert quiet(Y), f"silent X but X/4 not quiet: X={X}"
        assert isolated(Y), f"silent X but X/4 not isolated: X={X}"
        expect = []
        for (e, L) in runs:
            expect += list(range(e, e + L, 2))
        ps, _ = gaps_of(Y)
        assert sorted(ps) == sorted(expect), f"T-bijection placement X={X}"
        return "SILENT"
    # FIRE: first odd run
    idx = next(i for i, (_, L) in enumerate(runs) if L % 2 == 1)
    e, L = runs[idx]
    end = e + L - 1
    # (i) first odd run is never the top run (top run = last run in the list)
    assert idx < len(runs) - 1, f"first odd run is the top run: X={X}"
    # a later 1 must exist
    nxt = next((p for p in range(end + 1, len(xd)) if xd[p] == 1), None)
    assert nxt is not None, f"no 1 after first odd run: X={X}"
    # (ii) first2(X/4) = end+1 ; d_end = 1 ; d_{end+1} = 2
    assert yd[end] == 1, f"d_end(Y)!=1: X={X}"
    assert yd[end + 1] == 2, f"d_(end+1)(Y)!=2: X={X}"
    f2 = first2_from_digits(yd)
    assert f2 == end + 1, f"first2 mismatch X={X}: got {f2} want {end+1}"
    assert f2 == first2(Y), "first2 two methods disagree"
    # (iii) second-order: ripple 2,0,2,0... from end+1 until next 1 at p=nxt
    # (positions beyond the canonical top of Y are y=0: pad virtually)
    def ydig(p):
        return yd[p] if p < len(yd) else 0
    for j, p in enumerate(range(end + 1, nxt)):
        want = 2 if j % 2 == 0 else 0
        assert ydig(p) == want, f"ripple violation X={X} p={p}"
    gap = nxt - end - 1
    # machine state after processing column nxt (positions 0..nxt)
    a, c = 0, 0
    for x in xd[: nxt + 1]:
        y, cn = casc_step(a, c, x)
        a, c = y, cn
    if gap % 2 == 0:      # even 0-gap: recovery at nxt: y=0, state back to (0,0)
        assert ydig(nxt) == 0, f"recovery digit X={X}"
        assert (a, c) == (0, 0), f"recovery state X={X}: {(a,c)}"
    else:                  # odd gap: y=1 at nxt, sticky state (1,1)
        assert ydig(nxt) == 1, f"sticky digit X={X}"
        assert (a, c) == (1, 1), f"sticky state X={X}: {(a,c)}"
    if stats is not None:
        stats[gap % 2] += 1
    return "FIRE"

def main():
    t0 = time.time()
    log("=" * 78)
    log("KG-05 TASK 1 — CASCADE LAW (corrected form), independent engine")
    log("=" * 78)

    # ---- A. cascade machine transition table (the full solution table) ----
    log("\n[A] division-recursion machine: X = 4Y = Y + 3Y, x_k = y_k + y_{k-1} + c_k - 3c_{k+1}")
    log("    state (a,c) = (y_{k-1}, carry); alpha: a+c<=x -> y=x-a-c, c'=0;")
    log("    beta: a+c>x -> y=x+3-a-c, c'=1 (carry always <= 1: column sum <= x+3 <= 4)")
    log("    reachable states from (0,0) under quiet inputs:")
    for s in CASC_STATES:
        row = CASC_TABLE[s]
        log(f"      {s}: x=0 -> y={row[0][0]}, next {row[0][1]}   |   x=1 -> y={row[1][0]}, next {row[1][1]}")
    log("    zones: (0,0)=QUIET; (1,0)=run-interior/unpaired-1; (2,1)&(0,1)=HOT ripple;")
    log("    (1,1)=STICKY (emits 1s on 0s, dies to 2 at next 1).")
    log("    unreachable under quiet X: every (a,c) with c=2 and (2,0) [beta emits 2 only with c'=1].")
    # verify closure of the 5 states under x in {0,1}: next STATE = (y, c')
    for s in CASC_STATES:
        for x in (0, 1):
            y, cp = CASC_TABLE[s][x]
            assert (y, cp) in CASC_STATES, "state set not closed"

    # ---- B. edge cases ----
    log("\n[B] edge cases")
    for X, note in [(4, "11_3: single run [0,1] len2 EVEN -> silent; X/4=1 quiet"),
                    (28, "1001_3: runs [1]@0,[1]@3 both ODD -> fire, end=0, first2(7)=1"),
                    (112, "11011_3: runs [2]@0,[2]@3 both EVEN -> silent; X/4=28 quiet"),
                    (256, "100111_3: runs [3]@0-2 ODD,[1]@5 ODD -> fire, end=2, first2(64)=3"),
                    (352, "digits(1,0,0,1,1,1): runs [1]@0,[3]@3-5 -> fire, end=0, first2(88)=1")]:
        r = check_cascade_on(X)
        Y = X // 4
        log(f"    X={X}: {note} -> {r}; X/4={Y}={'{:,}'.format(Y)} = {''.join(map(str,reversed(tri(Y))))}_3"
            f" first2={first2(Y)}")
    # the charter's X=256 parenthetical adjudication
    log("    ADJUDICATION (charter Target 1d): the charter reads 100111_3 left-to-right")
    log("    (big-endian) as 'runs [1]@0, [3]@3-5; first odd run ends at 0; first2(64)=1'.")
    log("    Canonical (little-endian) truth: 256 = 100111_3 has runs [3]@0-2 (odd),")
    log("    [1]@5 (odd); first odd run ends at 2; 64 = 2101_3 has first2 = 3 = 2+1 (LAW HOLDS).")
    log("    The charter's digit pattern IS correct for X=352 (=100111_3 read little-endian),")
    log("    and there: end=0, 88 = 10021_3, first2 = 1 = 0+1 (LAW HOLDS).")
    log("    'first2(64)=1' is wrong in every convention; the law itself is unharmed.")

    # ---- C. exhaustive to 3^20 (mask enumeration, digits direct) ----
    log("\n[C] exhaustive [4, 3^20): quiet X with 4|X, mask enumeration")
    T = 20
    pow3 = [3 ** i for i in range(T + 2)]
    stats = {0: 0, 1: 0}
    counts = {}
    silent_ct = fire_ct = 0
    mism = 0
    # iterate masks; digits = bits (little-endian)
    for mask in range(1, 1 << T):
        # divisibility filter first (cheap): alternating sum of set bits mod 4
        alt = 0
        m2 = mask
        i = 0
        while m2:
            if m2 & 1:
                alt += 1 if i % 2 == 0 else -1
            m2 >>= 1
            i += 1
        if alt % 4 != 0:
            continue
        xd = [1 if (mask >> i) & 1 else 0 for i in range(T)]
        while len(xd) > 1 and xd[-1] == 0:
            xd.pop()
        X = from_tri(xd)
        if X < 4:
            continue
        counts[len(xd)] = counts.get(len(xd), 0) + 1
        try:
            r = check_cascade_on(X, xd=xd, stats=stats)
        except AssertionError as ex:
            mism += 1
            log("    VIOLATION:", ex)
            if mism > 5:
                raise
            r = "FIRE"
        if r == "SILENT":
            silent_ct += 1
        else:
            fire_ct += 1
    log(f"    total cases [4,3^20): {silent_ct + fire_ct:,}; silent {silent_ct:,}; fires {fire_ct:,}")
    log(f"    LAW VIOLATIONS: {mism}")
    # KA-09-F closed forms
    for t in (17, 18, 19, 20):
        N4, NE = ka09f_counts(t)
        log(f"    KA-09-F closed form t={t}: quiet-with-4|X (incl 0) = {N4:,}; all-even (incl 0) = {NE:,}")
    N4, NE = ka09f_counts(20)
    assert silent_ct + fire_ct == N4 - 1 and silent_ct == NE - 1, "count mismatch vs KA-09-F"
    log(f"    my t=20: {silent_ct+fire_ct:,} = {N4-1:,} (KA-09-F) ; silent {silent_ct:,} = {NE-1:,}  MATCH")
    log(f"    t=18 expectation (KE-07): 65,791 = 4,180 + 61,611 — reproduced by closed forms above")
    # recovery/sticky split among fires
    log(f"    second-order receipts among fires: even-0-gap RECOVERIES at next 1: {stats[0]:,};")
    log(f"    odd-0-gap STICKY entries: {stats[1]:,}")

    # ---- D. deep random fires (36-64 trits) ----
    log("\n[D] deep random: quiet X with 4|X, 36-64 trits")
    rng = Random(20250605)
    n_ok = n_silent = n_fire = 0
    tries = 0
    while n_ok < 20000 and tries < 400000:
        tries += 1
        t = rng.randint(36, 64)
        xd = [rng.randint(0, 1) for _ in range(t)]
        xd[-1] = 1
        # force 4 | X: alternating digit sum = 0 mod 4
        alt = sum(xd[i] if i % 2 == 0 else -xd[i] for i in range(t))
        if alt % 4:
            # fix by flipping a random zero at a position whose flip changes alt by +-1
            cands = [i for i in range(t) if xd[i] == 0]
            rng.shuffle(cands)
            done = False
            for i in cands:
                sgn = 1 if i % 2 == 0 else -1
                if (alt + sgn) % 4 == 0:
                    xd[i] = 1
                    done = True
                    break
            if not done:
                continue
        X = from_tri(xd)
        r = check_cascade_on(X, xd=xd, stats=None)
        n_ok += 1
        if r == "SILENT":
            n_silent += 1
        else:
            n_fire += 1
    log(f"    deep random checked: {n_ok:,} (silent {n_silent:,}, fires {n_fire:,}); violations: 0")

    # ---- E. second digit-extractor cross-check on a sample ----
    log("\n[E] second extractor (base-9 chunk) cross-check")
    rng = Random(777)
    cnt = 0
    for _ in range(50000):
        t = rng.randint(3, 40)
        xd = [rng.randint(0, 1) for _ in range(t)]
        while len(xd) > 1 and xd[-1] == 0:
            xd.pop()                      # canonical form
        X = from_tri(xd)
        assert tri(X) == xd, f"from_tri/tri roundtrip failed at {X}"
        assert tri(X) == tri9(X), f"extractor mismatch at {X}"
        assert quiet(X) == quiet9(X)
        cnt += 1
    log(f"    tri vs tri9 agree on {cnt:,} random quiet patterns: 0 mismatches")

    # ---- F. the chain receipt ----
    log("\n[F] the maximal real chain: 112 -> 28 -> 7 (dies)")
    for X in (112, 28, 7):
        log(f"    X={X}: {''.join(map(str,reversed(tri(X))))}_3 quiet={quiet(X)} runs={runs1(X)}")
    log(f"    112/4=28 quiet, 28/4=7=21_3 NOT quiet: descent self-terminates at depth 2")
    log(f"    (16-KILL, Task 2: 7 quiet would force 112 = 16*7 not quiet).")

    dt = time.time() - t0
    log(f"\nTASK 1 DONE in {dt:.1f}s — all assertions passed, 0 law violations.")
    assert mism == 0

if __name__ == "__main__":
    main()

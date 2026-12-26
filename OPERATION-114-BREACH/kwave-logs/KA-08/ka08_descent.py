"""KA-08 descent table: 4^m for m = 0..40 (+ evidence scan to m = 200).

For each m: quiet? / ternary span / maximal 1-run lengths (with parities) /
first odd run end / first2 position.  Receipts:
  * 4^m quiet <=> m in {0,1,4} for m <= 40 (re-verifies banked range <= 30,
    extends to 40 as EVIDENCE; banked claim is <= 30).
  * m >= 2, m = 2 mod 3 => first2(4^m) <= 1 (banked Theorem 1 receipt:
    16u^3 = 7 or 2 mod 9).
  * the ONLY m with 4^m quiet AND all runs even is m = 1 (and m = 0 has an
    odd run; m = 4 has odd runs) -- i.e. in the verified range the descent
    lemma's premise (m >= 6, quiet, even runs) is vacuous.
  * descent receipt on the only instance: 4^1 = 11_3 (even run) -> 4^0 = 1
    quiet, isolated 1s (odd run) -> one step only, second step dead
    (1 is not divisible by 4).
  * law receipt on quiet powers: 4^4 = 256 = 100111_3 (runs 3,1 -- odd):
    256/4 = 64 = 2101_3 NOT quiet, first2 at position 3 = end(first odd
    run) + 1 = 2 + 1.
"""
import sys, time
sys.path.insert(0, '/home/z/breach-reports/K-work/KA-08')
from ka08_lib import quiet, first2, tern, POW3


def digit_runs(xd):
    out = []
    p = 0
    while p < len(xd):
        if xd[p] == 1:
            q = p
            while q < len(xd) and xd[q] == 1:
                q += 1
            out.append((p, q - p))
            p = q
        else:
            p += 1
    return out


def supp_string(xd):
    """ternary digit string, most significant first"""
    if not xd:
        return "0"
    return "".join(str(d) for d in reversed(xd))


def main(log=print):
    t0 = time.time()
    rows = []
    quiet_set = []
    for m in range(0, 41):
        X = 4 ** m
        xd = tern(X)
        q = all(d <= 1 for d in xd)
        runs = digit_runs(xd)
        parities = "".join("E" if L % 2 == 0 else "o" for (_, L) in runs)
        first_odd_end = -1
        for (s, L) in runs:
            if L % 2 == 1:
                first_odd_end = s + L - 1
                break
        f2 = first2(X)
        rows.append((m, q, len(xd), runs, parities, first_odd_end, f2))
        if q:
            quiet_set.append(m)
        if m >= 2 and m % 3 == 2 and f2 > 1:
            raise AssertionError(f"Theorem 1 receipt fails at m={m}")
    if quiet_set != [0, 1, 4]:
        raise AssertionError(f"quiet powers set changed: {quiet_set}")
    ev_quiet = [m for m in quiet_set
                if all(L % 2 == 0 for (_, L) in rows[m][3])]
    if ev_quiet != [1]:
        raise AssertionError(f"even-run quiet powers changed: {ev_quiet}")
    # descent receipt on the only instance m=1
    assert rows[1][3] == [(0, 2)] and quiet(1) and (4 // 4) == 1
    # law receipt on m=4
    assert rows[4][3] == [(0, 3), (5, 1)] and not quiet(64) and first2(64) == 3
    assert rows[4][5] == 2   # first odd run ends at position 2

    log("m | quiet | span | 1-runs (start,len) | parities | firstOddEnd | first2")
    for (m, q, span, runs, par, fod, f2) in rows:
        log(f"{m:2d} | {'YES' if q else 'no '} | {span:3d} | {runs} | "
            f"{par} | {fod} | {f2}")
    log(f"quiet powers of 4 in [0,40]: {quiet_set} "
        f"(banked range was m<=30: {{0,1,4}})")
    log(f"quiet powers with ALL runs even in [0,40]: {ev_quiet} "
        f"(descent premise m>=6 vacuous in range)")
    log("descent instance m=1: 4=11_3 (run len 2, even) -> 4^0=1 quiet, "
        "isolated 1s (odd run); 1 not divisible by 4 -> chain stops (1 step)")
    log("law receipt m=4: 256=100111_3 runs (0,3),(5,1) odd -> 256/4=64="
        "2101_3 NOT quiet, first2=3=2+1: OK")
    log("Theorem 1 receipt: all m=2 mod 3, m>=2, in [0,40] have first2<=1: OK")

    # evidence scan m in [41, 200]: any quiet?
    eq = []
    for m in range(41, 201):
        if quiet(4 ** m):
            eq.append(m)
    log(f"EVIDENCE scan m in [41,200]: quiet 4^m instances: {eq} "
        f"(none expected)")
    log(f"[descent] wall time {time.time()-t0:.1f}s")


if __name__ == '__main__':
    main()

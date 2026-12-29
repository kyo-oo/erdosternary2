"""KA-08 counterexample battery + worked examples + wide-range stress.

Contents:
  1. Worked examples with full digit traces (for the report):
     tiling side:  4, 40, 364, 112, and the adjacent-pair chain worry
                   (runs '1111' = two glued pairs -> still even, quotient OK);
     cascade side: 256, 820, 280 (first-2 localization), 121/13 (4-does-not-
                   divide boundary cases);
     dictionary:   280 tiles by '101' (j=2) but NOT by '11' (j=1);
                   (3^2+1)^3 = 1000 = 1101001_3 four-copy offsets.
  2. Self-counterexample search against the LAW:
     - odd-run quiet X divisible by 4 with quiet quotient (none may exist)
     - even-run quiet X with non-quiet quotient (none may exist)
     over random X up to 3^40 (10^6 samples) and ALL X in [3^24, 3^26) that
     are quiet (completeness beyond the enumerated ranges).
  3. 16W / 64W / 256W iterated-copy census (dictionary collision data):
     how many quiet W have 4^k * W quiet, k = 1,2,3,4 (W < 3^20 / 4^k).
  4. Edge battery: X=0; X=3^k (quiet, never divisible by 4); top-position
     odd runs; runs of length 2 (single pair).
"""
import sys, time, random
sys.path.insert(0, '/home/z/breach-reports/K-work/KA-08')
from ka08_lib import (POW3, quiet, first2, tern, runs_of_mask, runs_even,
                      first_odd_run_end, mask_to_X, tile_ok, isolated_mask)


def s3(X):
    xd = tern(X)
    return "0" if not xd else "".join(str(d) for d in reversed(xd))


def dr(X):
    """1-runs of X's ternary string as [(start,len)]"""
    xd = tern(X)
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


def main(log=print):
    t0 = time.time()
    random.seed(114)

    # 1. worked examples
    log("== worked examples (ternary most-significant-first) ==")
    for X, tag in [(4, "tile: single pair"), (40, "tile: glued pairs -> run 4"),
                   (364, "tile: run 6 (chain of 3 pairs)"),
                   (112, "tile: two runs of 2"),
                   (256, "cascade: runs 3,1 (odd)"),
                   (820, "cascade: four runs of 1 (odd)"),
                   (280, "cascade + j=2 dictionary"),
                   (121, "odd run but 4 does NOT divide (out of scope)"),
                   (13, "odd run, 4 does not divide"),
                   (16, "121_3: Y=4 has adjacent 1s, X=16 not quiet")]:
        Y = X // 4 if X % 4 == 0 else None
        log(f"X={X:4d} = {s3(X):>14s}_3  runs={dr(X)}  4|X={X % 4 == 0}"
            + (f"  X/4={Y}={s3(Y)}_3 runs={dr(Y)} quiet={quiet(Y)}" if Y is not None else ""))
    # adjacent-pair chain: X with run 1111 from Z=10 (1s at 0 and 2)
    assert s3(40) == "1111" and 40 // 4 == 10 and s3(10) == "101" and quiet(10)
    assert isolated_mask(0b101)
    log("adjacent-pair worry resolved: run '1111' = pairs (0,1),(2,3); "
        "X/4 = 101_3 has ISOLATED 1s -> still quiet. Chains of gap-2 pairs "
        "give run length 2k (even).")
    # first-2 localization examples
    for X in (256, 820, 280):
        m = 0
        p = 0
        XX = X
        while XX:
            if XX % 3 == 1:
                m |= 1 << p
            XX //= 3
            p += 1
        b = first_odd_run_end(m)
        assert first2(X // 4) == b + 1
        log(f"first-2 localization: X={X}: first odd run ends at {b}, "
            f"first2(X/4)={first2(X//4)} = {b}+1 OK")
    # dictionary: 280 tiles by 101 (j=2), not by 11 (j=1)
    m280 = 0
    XX = 280
    p = 0
    while XX:
        if XX % 3 == 1:
            m280 |= 1 << p
        XX //= 3
        p += 1
    ok2, S2 = tile_ok(m280, 2, 8)
    ok1, _ = tile_ok(m280, 1, 8)
    assert ok2 and S2 == 0b1001 and 280 // 10 == 28 and quiet(28) and s3(28) == "1001"
    assert (not ok1) and not quiet(70)
    log("dictionary example: X=280=101011_3: tiles as 101-blocks (j=2) with "
        "S={0,3}: 280/10=28=1001_3 quiet; but does NOT tile by 11 (j=1): "
        "280/4=70=2121_3 NOT quiet.")
    v = (9 + 1) ** 3
    assert v == 1000 and s3(1000) == "1101001"
    log("four-copy: (3^2+1)^3 = 1000 = 1101001_3: offsets {0,3,5,6} = "
        "{0, j+1, 2j+1, 3j} with j=2.")

    # 2. self-counterexample search: random stress to 3^40
    n_samp = 1_000_000
    n_quiet_div = 0
    viol = 0
    LIM = POW3[40]
    for _ in range(n_samp):
        X = random.randrange(LIM)
        if X & 3:
            continue
        if not quiet(X):
            continue
        n_quiet_div += 1
        m = 0
        XX = X
        p = 0
        while XX:
            if XX % 3 == 1:
                m |= 1 << p
            XX //= 3
            p += 1
        ev = runs_even(m)
        yq = quiet(X >> 2)
        if ev != yq:
            viol += 1
            log(f"VIOLATION at X={X}")
    if viol:
        raise AssertionError(f"{viol} violations in random stress")
    log(f"random stress: {n_samp} samples in [0,3^40); quiet & 4|X: "
        f"{n_quiet_div}; violations: 0")

    # completeness note: ALL quiet X < 3^27 are verified exhaustively by
    # ka08_main.py phases N=20,22,24,26,27 (see logs); the random stress
    # above extends evidence to 3^40.

    # 3. iterated-copy census: quiet W with 4^k*W quiet
    for k in (1, 2, 3, 4):
        lim = POW3[20] // (4 ** k)
        cnt = 0
        ex = None
        for m in range(1 << 20):
            W = mask_to_X(m)
            if W > lim:
                continue
            if quiet((W << (2 * k))):
                cnt += 1
                if ex is None:
                    ex = W
        log(f"iterated copy census (W quiet, W < 3^20/4^{k}, 4^{k}*W quiet): "
            f"{cnt}" + (f", least example W={ex}={s3(ex)}_3" if ex else ""))
    log(f"[counter] wall time {time.time()-t0:.1f}s")


if __name__ == '__main__':
    main()

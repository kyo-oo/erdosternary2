"""KA-08 main machine verification of Bridge B (the ternary division law).

LAW UNDER TEST (this seat's charter):
  For every quiet X >= 0 with 4 | X:
      X/4 is quiet  <=>  every maximal 1-run of X's ternary expansion is EVEN.

Phases: N = 20 (full, direct set equality, all side receipts),
        N = 22 (full, direct set equality),
        N = 24 (full: per-element both-directions check + Z-side construction),
        N = 26 (same architecture as 24; bonus).

Universe: all masks over N ternary positions = ALL quiet X < 3^N (incl. X = 0).
X = 3^N itself is quiet but 3^N mod 4 in {1,3}, so '<= 3^N' and '< 3^N' give
identical divisible sets.

Methods:
  (1) X-side big-int (primary): X % 4 == 0 via X & 3; runs from the mask;
      quiet(X/4) via X >> 2 and digit scan with first-2 tracking.
      BOTH directions asserted per element inside the loop.
  (2) Z-side construction: X = 4Z over all quiet Z with isolated 1s
      (positions <= N-2); constructed set must equal the X-side even-run set A
      (checked by membership + count bijection).
  (3) division automaton (ka08_lib.ydigits_automaton) vs big-int X//4, N=20,
      every survivor.
Extra receipts: popcount mod-4 divisibility trick vs X % 4 (N=20, all masks);
  even-runs => 4|X over ALL quiet X (N=20, all masks, unfiltered);
  carry-cascade corollary: X quiet, 4|X, some odd run => first2(X/4) equals
  (end of the lowest odd run) + 1 exactly;
  X in A => X/4 quiet with ISOLATED 1s (descent engine);
  X in A and 16|X => X/16 NOT quiet (second division step dies);
  census: quiet X, 16|X, X/16 quiet (any run structure) -- report data.
"""
import sys, time
sys.path.insert(0, '/home/z/breach-reports/K-work/KA-08')
from ka08_lib import (POW3, quiet, first2, tern, runs_of_mask, runs_even,
                      first_odd_run_end, isolated_mask, isolated_digits,
                      mask_to_X, ydigits_automaton)


def build_halves(N):
    half = N // 2
    H = 1 << (N - half)
    L = 1 << half
    lowv = [0] * L
    for i in range(1, L):
        b = (i & -i).bit_length() - 1
        lowv[i] = lowv[i & (i - 1)] + POW3[b]
    highv = [0] * H
    for i in range(1, H):
        b = (i & -i).bit_length() - 1
        highv[i] = highv[i & (i - 1)] + POW3[half + b]
    return half, H, L, lowv, highv


def zmask_of(X):
    """ternary support mask (bit p set iff d_p(X)==1) of a quiet X."""
    m = 0
    p = 0
    while X:
        if X % 3 == 1:
            m |= 1 << p
        X //= 3
        p += 1
    return m


def phase(N, set_equality, extras=False, log=print):
    t0 = time.time()
    half, H, L, lowv, highv = build_halves(N)

    n_quiet = L * H                     # every mask is quiet; includes X = 0
    n_div4 = 0
    nA = 0          # 4|X and all 1-runs even
    nB = 0          # 4|X and X/4 quiet
    loc_checked = 0
    iso_checked = 0
    n16_in_A = 0
    n16_in_A_bad = 0          # X in A, 16|X, X/16 quiet  -> must stay 0
    n16_any_quotient_quiet = 0  # quiet X, 16|X, X/16 quiet (census, any runs)
    A = set() if set_equality else None
    B = set() if set_equality else None
    A_small = set()           # even-run X's (for Z-side bijection receipt)

    for h in range(H):
        Xh = highv[h]
        mh = h << half
        for l in range(L):
            X = Xh + lowv[l]
            if X & 3:
                continue
            n_div4 += 1
            m = mh | l
            if X & 15 == 0 and X >= 16 and quiet(X >> 4):
                n16_any_quotient_quiet += 1
            ev = runs_even(m)
            # quotient scan with first-2 tracking
            y = X >> 2
            p = 0
            q = True
            f2 = -1
            while y:
                y, d = divmod(y, 3)
                if d == 2:
                    q = False
                    f2 = p
                    break
                p += 1
            if q:
                nB += 1
                if set_equality:
                    B.add(X)
            if ev:
                nA += 1
                A_small.add(X)
                if set_equality:
                    A.add(X)
                # (<=) direction: even runs => quotient quiet
                if not q:
                    raise AssertionError(
                        f"LAW (<=) VIOLATION: X={X} even runs but X/4 not quiet")
                yd = tern(X >> 2)
                if not isolated_digits(yd):
                    raise AssertionError(
                        f"X={X} even runs but X/4={X//4} not isolated")
                iso_checked += 1
                if X & 15 == 0 and X >= 16:
                    n16_in_A += 1
                    if quiet(X >> 4):
                        n16_in_A_bad += 1
            else:
                # (=>) direction: quotient quiet => even runs
                if q:
                    raise AssertionError(
                        f"LAW (=>) VIOLATION: X={X} quiet quotient "
                        f"but an odd run exists")
                b = first_odd_run_end(m)
                if f2 != b + 1:
                    raise AssertionError(
                        f"cascade localization FAILS at X={X}: "
                        f"first2(X/4)={f2}, end of first odd run={b}")
                loc_checked += 1

    if set_equality:
        if A != B:
            raise AssertionError(f"N={N}: A != B as sets "
                                f"(|A|={len(A)}, |B|={len(B)})")
        if len(A) != nA or len(B) != nB:
            raise AssertionError("count/set mismatch")
    else:
        if nA != nB:
            raise AssertionError(f"N={N}: |A|={nA} != |B|={nB}")

    # ---- method (2): Z-side construction ----
    zcount = 0
    all_in_A = True
    for z in range(1 << (N - 1)):
        if z & (z << 1):
            continue                  # Z must have isolated 1s
        Zval = mask_to_X(z)
        X = 4 * Zval
        if X >= POW3[N]:
            continue
        zcount += 1
        if X not in A_small:
            all_in_A = False
        # spot-verify the construction: 4Z/4 == Z, X quiet, X's runs all even
        if zcount <= 5 or zcount % 977 == 0:
            if (X >> 2) != Zval or not quiet(X) or not runs_even(zmask_of(X)):
                raise AssertionError(f"Z-side construction broken at z={z}")
    if zcount != nA or not all_in_A:
        raise AssertionError(f"N={N}: Z-side mismatch: zcount={zcount}, "
                             f"nA={nA}, all 4Z in A: {all_in_A}")

    log(f"[N={N}] quiet X < 3^{N} (incl. 0): {n_quiet}")
    log(f"[N={N}] quiet X with 4|X (incl. 0): {n_div4}")
    log(f"[N={N}] |A| = #(4|X, all 1-runs even) = {nA}")
    log(f"[N={N}] |B| = #(4|X, X/4 quiet)      = {nB}")
    log(f"[N={N}] per-element both-directions check: "
        f"{n_div4} survivors, 0 violations")
    log(f"[N={N}] set equality A==B: "
        f"{'DIRECT (Python sets)' if set_equality else '|A|==|B| + Z-side bijection'}")
    log(f"[N={N}] Z-side: #isolated Z with 4Z<3^{N} = {zcount} (== |A|; "
        f"every 4Z in A)")
    log(f"[N={N}] cascade localization (odd-run survivors, first2(X/4) == "
        f"end(first odd run)+1): {loc_checked}, all passed")
    log(f"[N={N}] X in A with isolated X/4: {iso_checked}/{nA} passed")
    log(f"[N={N}] X in A with 16|X: {n16_in_A}; of those X/16 quiet: "
        f"{n16_in_A_bad} (must be 0)")
    log(f"[N={N}] census quiet X, 16|X, X/16 quiet (any runs): "
        f"{n16_any_quotient_quiet}")

    if extras:
        # popcount mod-4 trick vs big-int X % 4, ALL masks
        EM = 0
        for i in range((N + 1) // 2):
            EM |= 1 << (2 * i)
        OM = EM << 1
        for m in range(1 << N):
            pe = bin(m & EM).count('1')
            po = bin(m & OM).count('1')
            trick = ((pe - po) % 4 == 0)
            Xv = mask_to_X(m)
            if trick != (Xv % 4 == 0):
                raise AssertionError(f"popcount trick fails at mask {m}")
        log(f"[N={N}] popcount mod-4 divisibility trick vs X%4: all "
            f"{1 << N} masks agree")

        # even-runs => 4|X over ALL quiet X (unfiltered)
        er = 0
        for m in range(1, 1 << N):
            if runs_even(m):
                if mask_to_X(m) % 4:
                    raise AssertionError(
                        "even-run quiet X NOT divisible by 4")
                er += 1
        log(f"[N={N}] quiet X (unfiltered) with all runs even: {er}; "
            f"all automatically divisible by 4")

        # method (3): automaton vs big-int division on every survivor
        auto_ok = 0
        for h in range(H):
            Xh = highv[h]
            mh = h << half
            for l in range(L):
                X = Xh + lowv[l]
                if X & 3:
                    continue
                xd = [0] * N
                mm = mh | l
                while mm:
                    b = (mm & -mm).bit_length() - 1
                    xd[b] = 1
                    mm &= mm - 1
                ys, term = ydigits_automaton(xd, extra=3)
                if not term:
                    raise AssertionError(f"automaton did not terminate X={X}")
                ybig = tern(X >> 2)
                if (ys[:len(ybig)] != ybig
                        or any(v != 0 for v in ys[len(ybig):])):
                    raise AssertionError(
                        f"automaton != big-int division at X={X}")
                auto_ok += 1
        log(f"[N={N}] automaton vs big-int X//4 digit agreement: "
            f"{auto_ok}/{n_div4} survivors")
    log(f"[N={N}] phase wall time: {time.time()-t0:.1f}s")
    return dict(N=N, n_quiet=n_quiet, n_div4=n_div4, nA=nA, nB=nB,
                zcount=zcount, loc=loc_checked)


if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else '20'
    if which == '20':
        phase(20, set_equality=True, extras=True)
    elif which == '22':
        phase(22, set_equality=True)
    elif which == '24':
        phase(24, set_equality=False)
    elif which == '26':
        phase(26, set_equality=False)
    elif which == '27':
        phase(27, set_equality=False)
    else:
        raise SystemExit('usage: ka08_main.py 20|22|24|26|27')

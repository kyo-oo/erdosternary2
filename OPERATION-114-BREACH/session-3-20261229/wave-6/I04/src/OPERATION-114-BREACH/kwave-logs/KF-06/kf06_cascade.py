"""KF-06 TASK 1+2 — THE CASCADE LAW (corrected statement) + THE TILING THEOREM.
Seat KF-06, K-WAVE, OPERATION 114.  Every load-bearing check run TWO ways:
  (M1) direct big-int digit extraction of X/4 (division then divmod chain);
  (M2) the independent division carry machine (kf06_lib.step), whose output is
       asserted to reconstruct X/4 exactly (Lemma A: the digits are FORCED).
Corrected cascade statement certified here:
  X >= 4 quiet, 4|X, some odd maximal 1-run, first odd run [s, e] (e = END):
     d_{e+1}(X/4) = 2, and d_p(X/4) != 2 for ALL p <= e, and d_e(X/4) = 1,
     and the first odd run is never the top run (e+1 < span of X).
Tiling theorem: X >= 1 quiet, 4|X:  X/4 quiet <=> all maximal 1-runs even.
"""
import random
import sys

sys.path.insert(0, "/home/z/breach-reports/K-work/KF-06")
from kf06_lib import (terr, from_terr, d, quiet, first2, runs_of, all_even,
                      first_odd_run, divide_machine, divide_check, step)


def check_X(X, use_machine=True):
    """All per-X assertions; returns 'even' | 'odd' (run structure class)."""
    assert quiet(X) and X >= 4 and X % 4 == 0
    ds = terr(X)
    Y = X // 4
    yds = terr(Y)
    rs = runs_of(X)

    # --- TILING THEOREM (biconditional) ------------------------------------
    if all_even(X):
        assert quiet(Y), f"tiling <= FAILED: X={X} all-even but X/4 not quiet"
        # domino structure: 1s of Y exactly at the left edges e, e+2, ..., e+2L-2
        expect = sorted(s + 2 * j for (s, L) in rs for j in range(L // 2))
        got = sorted(i for i, dig in enumerate(yds) if dig == 1)
        assert expect == got, f"domino tiling positions FAILED X={X}"
        # no two adjacent 1s in Y (isolated)
        assert all(not (yds[i] == 1 and i + 1 < len(yds) and yds[i + 1] == 1)
                   for i in range(len(yds))), f"Y not isolated X={X}"
        if use_machine:
            ys, term = divide_machine(ds)
            assert term and from_terr(ys) == Y
        return 'even'
    else:
        fo = first_odd_run(X)
        assert fo is not None
        s, e = fo
        assert not quiet(Y), f"tiling => FAILED: X={X} has odd run but X/4 quiet"
        # --- CASCADE LAW (corrected statement) ------------------------------
        assert d(e + 1, Y) == 2, f"cascade: d_(e+1)(X/4)!=2 at X={X}, (s,e)={fo}"
        for p in range(0, e + 1):
            assert d(p, Y) != 2, f"cascade: early 2 at p={p}, X={X}, (s,e)={fo}"
        assert d(e, Y) == 1, f"cascade: d_e(X/4)!=1 at X={X}"
        assert first2(Y) == e + 1, f"cascade: first2 mismatch X={X}, {fo}"
        # first odd run never the top run: a 1 must sit strictly above e
        top = len(ds) - 1
        assert e + 1 < top or (e + 1 <= top and any(
            d(k, X) == 1 for k in range(e + 2, top + 1))), \
            f"top-run impossibility X={X}"
        # the digit above the run's end is 0 (maximality within quiet digits)
        assert d(e + 1, X) == 0, f"maximality X={X}"
        if use_machine:
            ys, term = divide_machine(ds)
            assert term and from_terr(ys) == Y
            assert ys[e + 1] == 2 and all(y != 2 for y in ys[:e + 1]) \
                and ys[e] == 1, f"machine disagrees with cascade at X={X}"
        return 'odd'


def main():
    print("=== TASK 1: exhaustive sweep, all quiet 4|X in [4, 3^18) ===")
    T = 18
    p3 = [3 ** k for k in range(T + 1)]
    n_even = n_odd = 0
    # mask enumeration of quiet numbers with < 3^18 (positions 0..T-1), 4|X
    # (X = 3^18 itself is quiet but odd, so [4,3^18) == [4,3^18] here)
    stack = [(0, 0)]  # (position, value)
    total = 0
    while stack:
        pos, X = stack.pop()
        if pos == T:
            if X >= 4 and X % 4 == 0:
                total += 1
                if check_X(X) == 'even':
                    n_even += 1
                else:
                    n_odd += 1
            continue
        stack.append((pos + 1, X))                      # digit 0 at pos
        stack.append((pos + 1, X + p3[pos]))            # digit 1 at pos
    print(f"quiet 4|X in [4,3^{T}): {total}  (all-even/silent: {n_even}, "
          f"odd-run fires: {n_odd})")
    assert n_even + n_odd == total
    print("KD-08/KE-07 receipts: 65,791 total / 4,180 even / 61,611 fires "
          f"=> match: {total == 65791 and n_even == 4180 and n_odd == 61611}")

    print("=== TASK 2: deep random quiet X, 36..64 digits ===")
    rng = random.Random(20261226)
    fires = evens = 0
    for _ in range(30000):
        h = rng.randint(36, 64)
        mask = rng.getrandbits(h)
        X = sum(3 ** k for k in range(h) if (mask >> k) & 1)
        if X < 4 or X % 4 != 0:
            continue
        if check_X(X) == 'even':
            evens += 1
        else:
            fires += 1
    print(f"deep random: {fires} fires + {evens} even, 0 violations")

    print("=== TASK 3: the literal KD-08 typo IS a counterexample (X=28) ===")
    X = 28  # 1001_3, quiet, 4|28; first odd run [0,0], e = 0
    s, e = first_odd_run(X)
    Y = X // 4
    print(f"X=28=1001_3: first odd run (s,e)=({s},{e}); X/4={Y}="
          f"{terr(Y)[::-1]} reversed-little-endian; d_e(Y)={d(e, Y)} "
          f"(KD-08 typo said 2), d_(e+1)(Y)={d(e + 1, Y)} (law says 2)")
    assert d(e, Y) == 1 and d(e + 1, Y) == 2 and first2(Y) == e + 1 == 1
    check_X(28)

    print("=== TASK 4: minimal chains + edge cases ===")
    for X in (4, 16, 28, 112, 256, 1024):   # 4=11_3, 16=121_3(!), 112=11011_3
        if quiet(X) and X >= 4 and X % 4 == 0:
            cls = check_X(X)
            print(f"  X={X} = {terr(X)[::-1]}_3 -> {cls}, X/4={X//4} "
                  f"= {terr(X // 4)[::-1]}_3")
        else:
            print(f"  X={X}: not applicable (quiet={quiet(X)}, 4|X={X % 4 == 0})")
    # 16 = 121_3 is NOT quiet; the cascade law's hypothesis excludes it.
    assert not quiet(16)
    # KA-09-B(ii)'s minimal witness for "Y quiet essential": X=28, Y=7=21_3
    assert terr(7) == [1, 2]

    print("=== TASK 5: machine-only cross-check of Lemma A (forced digits) ===")
    # For every quiet X (4|X or not): if 4|X the machine reconstructs X/4;
    # if not, the machine emits a 2 (first2 prediction) and never terminates.
    rng = random.Random(97531)
    ok4 = okodd = 0
    for _ in range(20000):
        h = rng.randint(1, 24)
        mask = rng.getrandbits(h)
        X = sum(3 ** k for k in range(h) if (mask >> k) & 1)
        if X < 4:
            continue
        if X % 4 == 0:
            ok4 += int(divide_check(X))
        else:
            ys, term = divide_machine(terr(X))
            # a non-4-divisible quiet X must make the machine fail to
            # terminate (some odd run) — its emitted stream contains a 2
            assert (not term) or (2 in ys), f"X={X}"
            okodd += 1
    print(f"machine reconstruction: {ok4} exact X/4 reconstructions; "
          f"{okodd} non-divisible (each emits a 2 / never terminates)")

    print("ALL CASCADE + TILING CHECKS PASSED (two methods, 0 violations)")


if __name__ == "__main__":
    main()

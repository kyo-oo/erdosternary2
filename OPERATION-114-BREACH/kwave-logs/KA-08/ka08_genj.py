"""KA-08 general-j law (the dictionary anchor) + shift-product receipts.

GENERAL LAW UNDER TEST (j >= 1, d = 3^j + 1):
  For every quiet X with d | X:
      X/d is quiet  <=>  supp(X) = S disjoint-union (S+j) for some S
                     <=>  X's 1s tile as blocks 1 0^{j-1} 1 (starts disjoint).
  For j = 1 this is Bridge B (the block is '11' and the tiling condition is
  'every maximal 1-run even').

Receipts produced here:
  * j=1: tile_ok(m,1) == runs_even(m) for every quiet mask (N=18 positions).
  * j=1,2,3 over all quiet X < 3^18: per-element both directions, set equality
    of the two sides, and a Z-side construction (Z quiet with no two 1s at
    distance exactly j, X = d*Z < 3^18) matching by bijection; also
    supp(X/d) == greedy tile-start set S.
  * (3^j+1)^3 has digits exactly at {0, j+1, 2j+1, 3j} for j >= 2 (four-copy
    shift-product identity), and the j=1 degenerate collision 4^3 = 64 =
    2101_3 (offsets 0 and 3 collide: 3j = 2j+1).
  * block-copy cleanliness: for random quiet Z and j >= span(Z)+1,
    Z*(3^j+1) is quiet with supp = supp(Z) disjoint-union (supp(Z)+j).
"""
import sys, time, random
sys.path.insert(0, '/home/z/breach-reports/K-work/KA-08')
from ka08_lib import (POW3, quiet, tern, runs_even, mask_to_X, tile_ok,
                      no_two_at_distance)

N = 18


def supp_mask(X):
    m = 0
    p = 0
    while X:
        if X % 3 == 1:
            m |= 1 << p
        X //= 3
        p += 1
    return m


def main(log=print):
    t0 = time.time()
    random.seed(114114)
    # j = 1: tile_ok == runs_even on ALL quiet masks over N positions
    for m in range(1 << N):
        ok, _ = tile_ok(m, 1, N)
        if ok != runs_even(m):
            raise AssertionError(f"tile_ok(m,1) != runs_even(m) at mask {m}")
    log(f"[j=1] tile_ok(m,1) == runs_even(m) for all {1 << N} quiet masks: OK")

    for j in (1, 2, 3):
        d = POW3[j] + 1
        n_div = 0
        nA = 0   # tileable
        nB = 0   # quiet quotient
        viol = 0
        Aset = set()
        Bset = set()
        for m in range(1 << N):
            X = mask_to_X(m)
            if X % d:
                continue
            n_div += 1
            ok, S = tile_ok(m, j, N)
            yq = quiet(X // d)
            if ok:
                nA += 1
                Aset.add(X)
                if not yq:
                    viol += 1
                    log(f"VIOLATION (<=) j={j}: X={X}")
            if yq:
                nB += 1
                Bset.add(X)
                if not ok:
                    viol += 1
                    log(f"VIOLATION (=>) j={j}: X={X}")
                # supp(X/d) must equal greedy tile starts
                ysupp = supp_mask(X // d)
                if ysupp != S:
                    viol += 1
                    log(f"supp mismatch j={j}: X={X}")
        if viol:
            raise AssertionError(f"j={j}: {viol} violations")
        if Aset != Bset:
            raise AssertionError(f"j={j}: A != B")
        # Z-side construction
        zc = 0
        for z in range(1 << (N - 1)):
            if not no_two_at_distance(z, j):
                continue
            Z = mask_to_X(z)
            X = d * Z
            if X >= POW3[N]:
                continue
            zc += 1
            if X not in Aset:
                raise AssertionError(f"j={j}: d*Z={X} not in A")
        if zc != nA:
            raise AssertionError(f"j={j}: Z-side count {zc} != |A| {nA}")
        log(f"[j={j}] d=3^{j}+1={d}: quiet X<3^{N} with d|X: {n_div}; "
            f"|A|=|tileable|={nA}; |B|=|X/d quiet|={nB}; "
            f"sets EQUAL; Z-side count {zc}; supp(X/d)==tile starts: OK")

    # four-copy shift-product identity
    for j in range(2, 17):
        v = (POW3[j] + 1) ** 3
        sup = supp_mask(v)
        want = (1 << 0) | (1 << (j + 1)) | (1 << (2 * j + 1)) | (1 << (3 * j))
        if sup != want or not quiet(v):
            raise AssertionError(f"four-copy identity fails at j={j}")
    log("[(3^j+1)^3] digits exactly at {0, j+1, 2j+1, 3j} and quiet for "
        "all j in [2,16]: OK")
    # j=1 degenerate collision: 4^3 = 64 = 2101_3
    v = 64
    if tern(v) != [1, 0, 1, 2]:
        raise AssertionError("4^3 != 2101_3 ?!")
    log("[j=1 cube] 4^3 = 64 = 2101_3: offsets 3j=3 and 2j+1=3 COLLIDE "
        "(digit 2) -- j=1 is the collision zone of the copy monoid")

    # block-copy cleanliness for j >= span+1
    ok_cnt = 0
    for _ in range(3000):
        zmask = random.getrandbits(N)
        Z = mask_to_X(zmask)
        span = len(tern(Z))
        j = span + 1 + random.randrange(3)
        X = Z * (POW3[j] + 1)
        if not quiet(X):
            raise AssertionError("block copy not quiet despite j >= span+1")
        if supp_mask(X) != (zmask | (zmask << j)):
            raise AssertionError("block copy support mismatch")
        ok_cnt += 1
    log(f"[block copy] {ok_cnt} random quiet Z with j >= span(Z)+1: "
        f"Z*(3^j+1) quiet, supp = supp(Z) disjoint-union (supp(Z)+j): OK")
    log(f"[genj] wall time {time.time()-t0:.1f}s")


if __name__ == '__main__':
    main()

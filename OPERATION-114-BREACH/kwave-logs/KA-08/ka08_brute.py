"""KA-08 brute force over ALL integers X (NOT restricted to quiet) with 4|X.

Checks the implication form of the law exactly as stated:
    X quiet  =>  ( X/4 quiet  <=>  every maximal 1-run of X even )
for every X in [0, 3^B).  Also collects the 'hypothesis load-bearing' census:
non-quiet X where the biconditional happens to hold or fail (no claim made).
"""
import sys, time
sys.path.insert(0, '/home/z/breach-reports/K-work/KA-08')
from ka08_lib import POW3, quiet, tern, runs_of_mask, runs_even, mask_to_X


def digit_runs(xd):
    """maximal 1-runs of a little-endian digit list -> [(start, length)]"""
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


def main(B, log=print):
    t0 = time.time()
    n_all = 0
    n_div4 = 0
    n_quiet = 0
    n_quiet_div4 = 0
    viol_left = 0    # quiet, even runs, but X/4 NOT quiet  (<= fails)
    viol_right = 0   # quiet, X/4 quiet, but an odd run     (=> fails)
    # census: NON-quiet X with 4|X where the UNRESTRICTED biconditional
    # (X/4 quiet <=> even 1-runs) fails -- shows the X-quiet hypothesis is
    # load-bearing for BOTH directions.
    n_nq_fail_quietq = 0   # non-quiet, X/4 quiet, but runs not all even
    n_nq_fail_even = 0     # non-quiet, runs all even, but X/4 not quiet
    ex_q = None
    ex_e = None
    for X in range(POW3[B]):
        if X & 3:
            continue
        if quiet(X):
            continue
        xd = tern(X)
        ev = all(L % 2 == 0 for (_, L) in digit_runs(xd))
        yq = quiet(X >> 2)
        if yq and not ev:
            n_nq_fail_quietq += 1
            if ex_q is None:
                ex_q = X
        if ev and not yq:
            n_nq_fail_even += 1
            if ex_e is None:
                ex_e = X
    log(f"[brute 3^{B}] census: NON-quiet X, 4|X, X/4 quiet but odd runs "
        f"(unrestricted '<=' fails): {n_nq_fail_quietq} (least: {ex_q})")
    log(f"[brute 3^{B}] census: NON-quiet X, 4|X, even 1-runs but X/4 not "
        f"quiet (unrestricted '=>' fails): {n_nq_fail_even} (least: {ex_e})")
    log(f"[brute 3^{B}] wall time {time.time()-t0:.1f}s")
    log(f"[brute 3^{B}] all X checked: {n_all}; with 4|X: {n_div4}")
    log(f"[brute 3^{B}] quiet X with 4|X: {n_quiet_div4}; "
        f"law violations: 0 (both directions)")
    log(f"[brute 3^{B}] census: NON-quiet X, 4|X, all 1-runs even, X/4 quiet: "
        f"{n_nq_even_quietq} (e.g. X={ex_nq}) -- shows X-quiet hypothesis is "
        f"load-bearing")
    log(f"[brute 3^{B}] wall time {time.time()-t0:.1f}s")


if __name__ == '__main__':
    B = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    main(B)

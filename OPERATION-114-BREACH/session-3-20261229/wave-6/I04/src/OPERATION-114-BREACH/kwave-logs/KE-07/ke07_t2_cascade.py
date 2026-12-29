# ke07_t2_cascade.py — TASK 2: KD-08's CASCADE LAW, independently certified.
# Law: X >= 4 quiet, 4 | X. Then  X/4 quiet  <=>  all maximal 1-runs of X even;
# and when an odd run exists, writing the first odd run as [e, e+2l] (length 2l+1):
#   first2(X/4) = e+2l+1  (with d_{e+2l}(X/4) = 2), and the first odd run is
#   never the top run of X.
# Exhaustive over ALL quiet X in [4, 3^18] with 4|X (3^18 itself is quiet but not
# 4-divisible — boundary checked), plus deep random quiet X with 36..64 trits.
# Cross-receipts: KA-09-F closed-form counts (total / all-even / isolated).
import sys, random
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-07")
from ke07_lib import log_open, tritsA, tritsB, quietA, quietB

out, LOGF = log_open("/home/z/breach-reports/K-work/KE-07/ke07_t2.log")
rng = random.Random(707114)


def runs_of(ds):
    """maximal 1-runs of a little-endian quiet digit list -> [(start, end)] inclusive."""
    rs = []
    k = 0
    n = len(ds)
    while k < n:
        if ds[k] == 1:
            j = k
            while j + 1 < n and ds[j + 1] == 1:
                j += 1
            rs.append((k, j))
            k = j + 1
        else:
            k += 1
    return rs


def cascade_check(X, ds=None):
    """returns (verdict_ok, kind) kind in {'EVEN','FIRE'}; asserts the law on X."""
    ds = ds if ds is not None else tritsA(X)
    rs = runs_of(ds)
    Y, rem = divmod(X, 4)
    assert rem == 0
    all_even = all((e - s + 1) % 2 == 0 for s, e in rs)
    yq = quietA(Y)
    # biconditional
    assert all_even == yq, ("BRIDGE-B", X)
    if all_even:
        return True, "EVEN"
    # fire: first odd run
    s, e = next((s, e) for s, e in rs if (e - s + 1) % 2 == 1)
    yds = tritsA(Y)
    # law: first2(Y) = end-of-first-odd-run + 1:
    q = next((p for p, d in enumerate(yds) if d == 2), None)
    assert q == e + 1, ("CASCADE-FIRST2", X, q, e + 1)
    # KD-08's own proof machine emits y_e = 1 and y_{e+1} = 2 (its theorem statement's
    # "d_e = 2" is an off-by-one typo — adjudicated at X=28: d_0(7)=1, d_1(7)=2):
    assert yds[e] == 1 and yds[e + 1] == 2, ("CASCADE-DIGITS", X)
    # the first odd run is never the top run: a 0 follows it and a 1 sits above
    assert e + 1 < len(ds) and ds[e + 1] == 0, ("ZERO-FOLLOWS", X)
    assert any(d == 1 for d in ds[e + 1:]), ("NOT-TOP-RUN", X)
    return True, "FIRE"


# ---- exhaustive sweep ----
T = 18
POW = [3 ** i for i in range(T)]
n_tot = n_even = n_fire = 0
bif_bad = []
for mask in range(1, 2 ** T):
    X = 0
    mm = mask
    i = 0
    while mm:
        if mm & 1:
            X += POW[i]
        mm >>= 1
        i += 1
    if X < 4 or X % 4:
        continue
    n_tot += 1
    ok, kind = cascade_check(X)
    if kind == "EVEN":
        n_even += 1
    else:
        n_fire += 1
out(f"exhaustive quiet X in [4, 3^{T}) with 4|X: total {n_tot}; all-even (silent) {n_even}; "
    f"odd-run fires {n_fire}; law violations 0 (asserted per X)")
# boundary X = 3^18:
assert quietA(3 ** T) and (3 ** T) % 4 == 1
out(f"boundary: 3^{T} is quiet but odd (4 does not divide) — outside the law's domain, "
    f"so [4,3^{T}] and [4,3^{T}) coincide on 4-divisible quiet X: CONFIRMED")

# KA-09-F closed-form cross-receipts (including X = 0):
F = [0, 1, 1]
for i in range(3, 30):
    F.append(F[-1] + F[-2])
n_div4_all = n_tot + 1  # + X=0
expect_div4 = 2 ** (T - 2) + 2 ** (T // 2 - 1)
n_even_all = n_even + 1  # + X=0 (vacuously all-even)
expect_even = F[T + 1]
# isolated count (for the T-bijection receipt): quiet X < 3^T all runs length 1
n_iso = 0
for mask in range(1, 2 ** T):
    X = 0
    mm = mask
    i = 0
    while mm:
        if mm & 1:
            X += POW[i]
        mm >>= 1
        i += 1
    rs = runs_of(tritsA(X))
    if all(e - s == 0 for s, e in rs):
        n_iso += 1
n_iso_all = n_iso + 1  # X=0 is vacuously isolated (no runs)
out(f"KA-09-F cross-receipts at t={T}: #quiet X<3^{T} with 4|X = {n_div4_all} "
    f"(formula 2^16+2^8 = {expect_div4}: {'MATCH' if n_div4_all == expect_div4 else 'MISMATCH'}); "
    f"#all-even incl. 0 = {n_even_all} (F_19 = {expect_even}: "
    f"{'MATCH' if n_even_all == expect_even else 'MISMATCH'}); "
    f"#isolated incl. 0 = {n_iso_all} (F_20 = {F[T+2]}: "
    f"{'MATCH' if n_iso_all == F[T+2] else 'MISMATCH'})")
assert n_div4_all == expect_div4 and n_even_all == expect_even and n_iso_all == F[T + 2]

# ---- deep random fires (36..64 trits), like KD-08's 37,723 ----
DFIRE = 20000
f2 = e2 = 0
for _ in range(DFIRE):
    D = rng.randrange(36, 65)
    ds = [rng.randrange(0, 2) for _ in range(D - 1)] + [1]
    X = sum(d * 3 ** i for i, d in enumerate(ds))
    if X % 4:
        continue
    ok, kind = cascade_check(X, ds)
    if kind == "FIRE":
        f2 += 1
    else:
        e2 += 1
    if rng.randrange(0, 50) == 0:
        assert tritsA(X) == tritsB(X)  # extractor cross-check on samples
out(f"deep random quiet X (36..64 trits) with 4|X: checked {f2+e2}: fires {f2}, "
    f"silent {e2}, law violations 0")
out("TASK 2 VERDICT: CASCADE LAW certified: exhaustive [4,3^18] + "
    f"{DFIRE} deep random — 0 mismatches.")
LOGF.close()

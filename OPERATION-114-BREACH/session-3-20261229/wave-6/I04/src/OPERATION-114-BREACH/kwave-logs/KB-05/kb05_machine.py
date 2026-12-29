#!/usr/bin/env python3
"""KB-05 Task 1 — THE F0 WINDOW MACHINE: derivation receipts on the F0 cores.

Machine (unit case): n with first2(n) = p >= 1, n = n0 + 3^p*w, n0 = n mod 3^p
(fully quiet, n0 = 1 mod 3 after 3-stripping), w = 2 mod 3.  Then EXACTLY

    n^3 = A + B*3^(p+1) + C*3^(2p+1) + D*3^(3p),
    A = n0^3,  B = n0^2*w,  C = n0*w^2,  D = w^3,
    B = 2 mod 3 (SEED +2 at column p+1),  C = 1 mod 3 (SEED +1 at 2p+1),
    D = 2 mod 3 (SEED +2 at 3p),  GP structure B^2 = A*C, B*C = A*D, C^2 = B*D.

Carry automaton on columns j = 0..3p+2 (window), little-endian:
    kappa_0 = 0
    sigma_j = a_j + b_{j-p-1}*[j>=p+1] + c_{j-2p-1}*[j>=2p+1] + d_{j-3p}*[j>=3p] + kappa_j
    s_j = sigma_j mod 3            (quiet <=> s_j != 2)
    kappa_{j+1} = sigma_j // 3
Forced: kappa_{p+1} = 0 (columns 0..p are pure a-digits); quiet at p+1 forces
a_{p+1} in {1,2} and ALWAYS injects kappa = 1 into column p+2; a_j = 0 for
j >= 3p (A < 3^(3p)).

This script verifies every line of that on the three machine-verified F0
non-quiet cores {562, 7489, 61933} (they SURVIVE the machine: n^3 quiet, n not
quiet), plus worked KILL examples (16, 64, 1024 = 4^2, 4^3, 4^5) where the
machine's forced columns are the kill columns, plus the p=0/p=1 laws.
"""
import sys

POW3 = [3 ** i for i in range(200)]


def digs(X):
    d = []
    while X:
        d.append(X % 3)
        X //= 3
    return d


def tri(X):
    d = digs(X)
    return "0" if not d else "".join(str(t) for t in reversed(d))


def quiet(X):
    return all(t <= 1 for t in digs(X))


def first2(X):
    for i, t in enumerate(digs(X)):
        if t == 2:
            return i
    return None


def dcol(X, j):
    return (X // POW3[j]) % 3


def machine_window(n, label, log):
    """Run the full F0 window machine on n; return dict of receipts."""
    p = first2(n)
    n0 = n % POW3[p]
    w = (n - n0) // POW3[p]
    A, B, C, D = n0 ** 3, n0 * n0 * w, n0 * w * w, w ** 3
    n3 = n ** 3
    log(f"\n=== {label}: n = {n} = {tri(n)}_3 ===")
    log(f"first2(n) = p = {p};  n quiet? {quiet(n)};  n^3 quiet? {quiet(n3)}")
    assert not quiet(n) and p is not None and p >= 1
    # decomposition receipts
    assert n0 == n % 3 ** p and 0 <= n0 < 3 ** p
    log(f"n0 = n mod 3^p = {n0} = {tri(n0)}_3 (quiet: {quiet(n0)}, n0 mod 3 = {n0 % 3})")
    log(f"w = (n-n0)/3^p = {w}, w mod 3 = {w % 3}")
    assert quiet(n0) and n0 % 3 == 1 and w % 3 == 2   # unit case hypotheses
    log(f"A = n0^3 = {A}, B = n0^2*w = {B}, C = n0*w^2 = {C}, D = w^3 = {D}")
    # identity (exact integer)
    assert n3 == A + B * POW3[p + 1] + C * POW3[2 * p + 1] + D * POW3[3 * p]
    log("identity n^3 = A + B*3^(p+1) + C*3^(2p+1) + D*3^(3p): EXACT")
    # seeds
    assert B % 3 == 2 and C % 3 == 1 and D % 3 == 2
    log(f"SEEDS: B mod 3 = {B % 3} (+2 @ col p+1={p+1}), C mod 3 = {C % 3} "
        f"(+1 @ col 2p+1={2*p+1}), D mod 3 = {D % 3} (+2 @ col 3p={3*p})")
    # GP structure
    assert B * B == A * C and B * C == A * D and C * C == B * D
    log("GP structure: B^2 = A*C, B*C = A*D, C^2 = B*D  (verified)")
    # A < 3^(3p): a-digits exhausted at column 3p
    assert A < POW3[3 * p]
    log(f"A = {A} < 3^(3p) = {POW3[3*p]}  => a_j = 0 for j >= 3p")
    a = digs(A) + [0] * (3 * p + 3)
    b = digs(B) + [0] * (3 * p + 3)
    c = digs(C) + [0] * (3 * p + 3)
    d = digs(D) + [0] * (3 * p + 3)
    # window automaton
    W = 3 * p + 2   # last window column
    log(f"--- window carry automaton, columns 0..{W} (a,b,c,d digits + carry) ---")
    log("  col |  a   b   c   d  | k_in | sigma | s=k_out=... (s must be <=1 for quiet)")
    kappa = 0
    rows = []
    for j in range(W + 1):
        al = a[j] if j < len(a) else 0
        be = b[j - p - 1] if j >= p + 1 else 0
        ga = c[j - 2 * p - 1] if j >= 2 * p + 1 else 0
        de = d[j - 3 * p] if j >= 3 * p else 0
        sig = al + be + ga + de + kappa
        s = sig % 3
        kap_out = sig // 3
        # cross-check against direct digit of n^3
        assert s == dcol(n3, j), f"automaton mismatch at column {j}"
        rows.append((j, al, be, ga, de, kappa, sig, s, kap_out))
        log(f"  {j:3d} |  {al}   {be}   {ga}   {de}  |  {kappa}   |  {sig:2d}   | s={s} k'={kap_out}"
            + ("   <-- B-seed col" if j == p + 1 else "")
            + ("   <-- C-seed col" if j == 2 * p + 1 else "")
            + ("   <-- D-seed col" if j == 3 * p else ""))
        kappa = kap_out
    # forced receipts
    kin_p1 = rows[p + 1][5]
    a_p1 = rows[p + 1][1]
    kin_p2 = rows[p + 2][5] if p + 2 <= W else 0
    assert kin_p1 == 0
    log(f"FORCED: carry INTO column p+1 = {kin_p1} (identically 0: cols 0..p are pure a-digits)")
    log(f"a_(p+1) = {a_p1}  (quiet at p+1 forces a_(p+1) in {{1,2}}; 0 => KILL s=2)")
    if p + 2 <= W:
        log(f"FORCED: carry into p+2 = {kin_p2} (must be 1 on the quiet branch)")
        assert (a_p1 in (1, 2)) == (kin_p2 == 1) and (a_p1 == 0) == (kin_p2 == 0)
    # quiet gate / verdict
    window_quiet = all(r[7] <= 1 for r in rows)
    log(f"window digits all quiet (cols 0..{W})? {window_quiet}")
    log(f"full n^3 quiet? {quiet(n3)}   (core survives machine: {quiet(n3) and not quiet(n)})")
    return {"p": p, "n0": n0, "w": w, "A": A, "B": B, "C": C, "D": D,
            "window_quiet": window_quiet, "rows": rows}


def main():
    L = []
    log = L.append
    log("KB-05 Task 1: F0 window machine — receipts on F0 cores + kill examples")

    # ---- the three machine-verified F0 non-quiet cores (survivors of the machine)
    for n in (562, 7489, 61933):
        r = machine_window(n, f"F0 CORE {n}", log)
        assert r["window_quiet"]
        p = r["p"]
        # a-gate: columns 0..p of n^3 = a-digits 0..p must be quiet
        assert all(r["rows"][j][7] == r["rows"][j][1] for j in range(p + 1))
        a_p1 = r["rows"][p + 1][1]
        log(f"a-gate: columns 0..{p} of n^3 are the a-digits of n0^3 (quiet, verified); "
            f"a_(p+1)={a_p1} -> seed digit s_(p+1) = (a+2)%3 = {(a_p1+2)%3}, carry 1 into p+2")
        # the cores escape the seed-kill: s_{p+1} in {0,1} with forced carry 1
        assert a_p1 in (1, 2)

    # ---- worked KILL examples: powers of 4 (v = 2,3,5) — machine fires
    for n, expect_kill_col in ((16, 2), (64, 4), (1024, 2)):
        n3 = n ** 3
        k = first2(n3)
        p = first2(n)
        log(f"\n=== KILL EXAMPLE n = 4^{ {16:2,64:3,1024:5}[n] } = {n}: first2(n) = {p}, "
            f"first kill column of n^3 = {k} ===")
        assert k == expect_kill_col, (k, expect_kill_col)
        if k == p + 1:
            n0 = n % POW3[p]
            a_p1 = dcol(n0 ** 3, p + 1)
            assert a_p1 == 0
            log(f"kill at SEED column p+1 = {p+1}: a_(p+1) = digit {p+1} of n0^3 = 0 "
                f"-> s_(p+1) = (0+2)%3 = 2  [seed kill]")
        else:
            log("kill beyond seed column (absorption/carry branch)")

    # ---- p=0 law: n = 2 mod 3 => n^3 = 2 mod 3 (kill at column 0). F0 p=0 is a TOTAL kill.
    bad = [n for n in range(2, 200000, 3) if dcol(n ** 3, 0) != 2]
    assert not bad
    log(f"\np=0 law: all n = 2 mod 3, n < 200000 have d_0(n^3) = 2: verified "
        f"{len(range(2,200000,3))} cases (total kill at column 0)")
    # and 4^v = 1 mod 3 always: p=0 impossible for powers of 4
    assert all(pow(4, v, 3) == 1 for v in range(1, 100))
    log("4^v = 1 mod 3 for all v (verified v<100): first2(4^v)=0 NEVER occurs "
        "(census p=0 is vacuously empty)")

    # ---- p=1 unit law: n = 7 mod 9 => n0 = 1, a_2 = 0 => d_2(n^3) = 2 (kill at column 2)
    bad = [n for n in range(7, 300000, 9) if dcol(n ** 3, 2) != 2]
    assert not bad
    log(f"p=1 unit law: all n = 7 mod 9, n < 300000 have d_2(n^3) = 2 (total kill at "
        f"column p+1=2): verified {len(range(7,300000,9))} cases")
    badF1 = [n for n in range(7, 300000, 9) if dcol(4 * n ** 3, 2) != 2]
    assert not badF1
    log(f"p=1 unit law, F1 twin: all n = 7 mod 9 have d_2(4n^3) = 2 as well "
        f"(verified {len(range(7,300000,9))} cases)")

    # ---- 3-strip reduction: n = 3^t n' => n^3 = 3^(3t) n'^3 (digit shift by 3t)
    for (n, t) in ((3 * 562, 1), (9 * 7489, 2), (27 * 61933, 3), (1686, 1)):
        np_ = n // 3 ** t
        dn, dnp = digs(n ** 3), digs(np_ ** 3)
        assert dn[3 * t:] == dnp
        log(f"3-strip: n = {n} = 3^{t}*{np_}: digits of n^3 shifted by {3*t} equal digits of "
            f"{np_}^3: {dn[3*t:] == dnp}; quiet(n^3) = quiet(n'^3) = {quiet(n**3)}")
        assert quiet(n ** 3) == quiet(np_ ** 3)

    print("\n".join(L))
    with open("/home/z/breach-reports/K-work/KB-05/kb05_machine.log", "w") as f:
        f.write("\n".join(L) + "\n")
    print("\nALL MACHINE RECEIPTS PASSED (exit 0)")


if __name__ == "__main__":
    sys.exit(main())

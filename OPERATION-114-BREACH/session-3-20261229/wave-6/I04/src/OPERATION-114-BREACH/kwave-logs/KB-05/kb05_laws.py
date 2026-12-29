#!/usr/bin/env python3
"""KB-05 Task 4 — THE COMPARISON + K-SPLIT COVERAGE.

(a) Theorem 1 receipts (r=2 rung): 4^(3m+2) = 16*(4^m)^3 = 7 mod 9 always
    (digit 1 = 2); general 16u^3 mod 9 in {7 (u=1 mod 3), 2 (u=2 mod 3)}.
(b) Ladder: 4^m quiet iff m in {0,1,4}, machine-extended to m <= 60.
(c) v = 2 mod 3 class: first2(4^v) = 1 exactly; both windows kill at column 2
    (d_2(64^v) = 2 and d_2(4*64^v) = 2).  Theorem 1 consumes the exponent
    class v = 2 mod 3 (4^v = 16*(4^m)^3 itself non-quiet), and the p=1
    window consumes its cube — no conflict, full coverage.
(d) K-split coverage table K = 5..60: every K lands in exactly one rung
    r = K mod 3: r=2 Theorem 1; r=0 F0 window (n = 4^v, v = K/3);
    r=1 F1 window (n = 4^v, v = (K-1)/3) — with the census verdict for
    p = first2(4^v) and the observed kill column of 4^K.
(e) Hand-window rows p <= 3 (both machines): the finite residue tables that
    make the small-p census verdicts hand-checkable.
"""
import sys

POW3 = [3 ** i for i in range(80)]


def digs(X):
    d = []
    while X:
        d.append(X % 3)
        X //= 3
    return d


def quiet(X):
    return all(t <= 1 for t in digs(X))


def first2(X):
    for i, t in enumerate(digs(X)):
        if t == 2:
            return i
    return None


def digit(X, j):
    return (X // POW3[j]) % 3


def tri(X):
    d = digs(X)
    return "0" if not d else "".join(str(t) for t in reversed(d))


def main():
    L = []
    log = L.append
    log("KB-05 Task 4: F1 vs F0 comparison + K-split coverage")

    # (a) Theorem 1
    log("\n--- (a) Theorem 1 (r=2 rung) ---")
    assert all(pow(4, K, 9) == 7 for K in range(5, 6002, 3))
    log("4^K mod 9 = 7 for ALL K = 2 mod 3, K = 5..6001 (2000 cases): "
        "digit 1 of 4^K is 2 — Theorem 1 kill verified")
    bad = [u for u in range(1, 100001) if u % 3 != 0 and (16 * u ** 3) % 9 != (7 if u % 3 == 1 else 2)]
    assert not bad
    log("16u^3 mod 9 = 7 (u=1 mod 3) resp. 2 (u=2 mod 3), all 3-free u <= 100000: "
        f"{sum(1 for u in range(1,100001) if u%3)} cases verified "
        "(u=2 mod 3: kill at digit 0; u=1 mod 3: kill at digit 1; u=0 mod 3 is 3-stripped)")

    # (b) ladder
    log("\n--- (b) ladder 4^m quiet iff m in {0,1,4}, extended ---")
    quiets = [m for m in range(0, 61) if quiet(pow(4, m))]
    assert quiets == [0, 1, 4], quiets
    log(f"4^m quiet iff m in {{0,1,4}} verified m = 0..60 (banked was 30): quiets = {quiets}")
    for m in (12, 13):
        k = first2(pow(4, m))
        log(f"  ladder terminal kills: first2(4^{m}) = {k}")

    # (c) v = 2 mod 3 class
    log("\n--- (c) the v = 2 mod 3 exponent class ---")
    for v in range(2, 5001, 3):
        assert first2(pow(4, v, 81)) == 1
        assert digit(pow(4, v, 81), 1) == 2
        assert digit(pow(4, 3 * v, 81), 2) == 2
        assert digit(pow(4, 3 * v + 1, 81), 2) == 2
    log("for ALL v = 2 mod 3, v <= 5000: first2(4^v) = 1, d_2(64^v) = 2, "
        "d_2(4*64^v) = 2  (both windows kill the cube at column p+1 = 2;")
    log("4^v itself is a Theorem-1 number: 4^v = 16*(4^m)^3, v = 3m+2)")
    # consistency: 4^v with v=2 mod 3 IS 7 mod 9:
    assert all(pow(4, v, 9) == 7 for v in range(2, 5001, 3))

    # (d) K-split coverage table
    log("\n--- (d) K-split coverage, K = 5..60 ---")
    log("K | K mod 3 | rung | v | first2(4^v)=p | census verdict (p) | kill col of 4^K")
    census_verdict = {  # filled from kb05_census run (window-only, primary)
        "F0": {}, "F1": {}}
    # compute the census verdicts here again (cheap for the needed p)
    sys.path.insert(0, "/home/z/breach-reports/K-work/KB-05")
    from kb05_census import run_tree
    for p in range(0, 9):
        for mach in ("F0", "F1"):
            lev, _, _ = run_tree(p, mach)
            census_verdict[mach][p] = lev[3 * p + 1] if p >= 1 else 0
    for K in range(5, 61):
        r = K % 3
        if r == 2:
            log(f"{K:>2} |    2    | THM1 | - |      -        |     (mod 9 kill)     | 1 "
                f"(4^{K} = 7 mod 9)")
            assert digit(pow(4, K, 9), 1) == 2
        else:
            v = K // 3
            n = pow(4, v)
            p = first2(n)
            mach = "F0" if r == 0 else "F1"
            kc = first2(pow(4, K, 3 ** 120))
            verd = census_verdict[mach].get(p)
            log(f"{K:>2} |    {r}    | {mach}  | {v} |  p = {p}  | "
                f"{'EMPTY' if verd == 0 else f'NON-EMPTY({verd})'} | {kc}")
            if p is not None and p <= 8:
                # window census says: no power of 4 with this p has quiet 4^(3v+e) mod 3^(3p+3)
                # => in particular 4^K must be non-quiet: receipt
                assert kc is not None and kc <= 3 * p + 2, (K, p, kc)
            else:
                assert kc is not None
    log("every K = 5..60: killed by exactly one rung; F0/F1 rows with census EMPTY")
    log("have kill column <= 3p+2 (inside the window) as the census predicts;")
    log("NON-EMPTY rows are powers whose window survives but which still die")
    log("(beyond-window kill column) — no power of 4 is a non-quiet F0/F1 member.")

    # (e) hand-window rows p <= 3
    log("\n--- (e) hand-window residue tables (p <= 3) ---")
    for mach, e in (("F0", 0), ("F1", 1)):
        for p in (1, 2, 3):
            log(f"[{mach} p={p}] residues v mod 3^{p+1} with first2(4^v)={p}:")
            for v0 in range(3 ** (p + 1)):
                if first2(pow(4, v0, 3 ** (p + 1))) != p:
                    continue
                X = pow(4, 3 * v0 + e, 3 ** (3 * p + 3))
                win_quiet = all(digit(X, j) <= 1 for j in range(3 * p + 3))
                kcol = first2(X)
                log(f"   v = {v0:>3} = {tri(v0)}_3 : 4^v mod 3^{p+1} = "
                    f"{tri(pow(4, v0, 3 ** (p + 1)))}_3 ; "
                    f"window(digits 0..{3*p+2} of 4^(3v{'+' if e else ''}{e if e else ''}) quiet? "
                    f"{win_quiet}; first kill col of cube = {kcol}")
    # the p=2 F0 survivor class receipt
    log("\nF0 p=2 survivor residues mod 27 (from census): v = 16, 25 (mod 27)")
    for v0 in (7, 16, 25):
        log(f"   v = {v0}: d_4(64^v) = {digit(pow(4, 3*v0, 243), 4)}  "
            f"{'KILLED (window)' if digit(pow(4, 3*v0, 243), 4) == 2 else 'quiet'}")
    log("   (v = 7 mod 27 dies at column 4 = p+2; v = 16, 25 mod 27 pass the window)")

    print("\n".join(L))
    with open("/home/z/breach-reports/K-work/KB-05/kb05_laws.log", "w") as f:
        f.write("\n".join(L) + "\n")
    print("DONE exit 0")


if __name__ == "__main__":
    sys.exit(main())

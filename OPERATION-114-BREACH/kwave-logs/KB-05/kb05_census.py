#!/usr/bin/env python3
"""KB-05 Task 2/3/4 — THE F0 KILL CENSUS on n = 4^v (+ F1 comparison).

Joint conditions on the exponent v (n = 4^v, machine M in {F0, F1}):
  (A) first2(4^v) = p   [digits 1..p-1 of 4^v quiet, digit p == 2]
  (B) 4^(3v)   [F0]  resp. 4^(3v+1) [F1]  quiet mod 3^(3p+3)
      (digits 0..3p+2 of X_v = 64^v resp. 4*64^v all in {0,1})

PERIOD (cycle law): ord_{3^T}(64) = 3^(T-2) (verified), so X_v mod 3^(3p+3)
is 3^(3p+1)-periodic in v; 4^v mod 3^(p+1) is 3^p-periodic.  The joint
condition is therefore fully determined by v mod 3^(3p+1): the census is the
COMPLETE 3-ary survivor tree on v mod 3^t run to level t = 3p+1.

Level bookkeeping (node = v mod 3^t):  v mod 3^t determines 4^v mod 3^(t+1)
and 64^v mod 3^(t+2) [and 4*64^v mod 3^(t+2)].  Branching (t-1 -> t)
(choosing digit t-1 of v) reveals digit t of 4^v and digit t+1 of X_v.
Conditions: digit t of 4^v quiet for t<p, ==2 for t==p; digit t+1 of X_v
quiet for t+1 <= 3p+2.  Last check at branching t=3p+1 (digit 3p+2 of X).

Branch digit law (proved in report, machine-sampled here): for j in {0,1,2}
    d_t(4^(v+j*3^(t-1)))      = (d_t(4^v)      + j) mod 3
    d_{t+1}(64^(v+j*3^(t-1))) = (d_{t+1}(64^v) + j) mod 3   (same for 4*64^v)
so each condition alone kills exactly one of the three children: for t > p
the tree grows EXACTLY x2 per level (asserted in run).

Outputs: verdict table p=0..8 (empty or not), per-level attrition, cross-tab
by v mod 3, sample kill columns of survivors; SECOND METHOD (direct full-
period enumeration) for p <= 4 both machines; extended tree to level 3p+3.
"""
import sys, time

POW3 = [3 ** i for i in range(40)]


def first2(X):
    p = 0
    while X:
        if X % 3 == 2:
            return p
        X //= 3
        p += 1
    return None


def digit(X, j):
    return (X // POW3[j]) % 3


def run_tree(p, machine, T_extra=0, extended_quiet=False, log=None):
    """Joint survivor tree to level T = 3p+1 (+T_extra if extended_quiet).
    Returns (level_counts, leaves, branchstats).  extended_quiet=False:
    X-quietness checked only through column 3p+2 (condition (B) exactly);
   extended_quiet=True: X-quietness also checked at columns 3p+3..T+1."""
    F1 = (machine == "F1")
    if p == 0:
        # (A) requires d_0(4^v) = 2; but 4^v = 1 mod 3 always: census empty.
        if log:
            log(f"[{machine} p=0] d_0(4^v)=1 for all v => (A) unsatisfiable: census EMPTY")
        return [1, 0], [], None
    T = 3 * p + 1 + (T_extra if extended_quiet else 0)
    lev = [0] * (T + 1)
    lev[0] = 1
    nodes = [0]
    st = {"same_kill": 0, "diff_kill": 0, "surv_hist": {0: 0, 1: 0, 2: 0, 3: 0},
           "p_pass": 0, "p_kill": 0}
    for t in range(1, T + 1):
        step = POW3[t - 1]
        M4, MX = POW3[t + 1], POW3[t + 2]
        check4 = (t <= p)
        checkX = True if extended_quiet else (t + 1 <= 3 * p + 2)
        new = []
        ap = new.append
        e = 1 if F1 else 0
        for v in nodes:
            surv = 0
            d0_4 = d0_X = None
            for j in (0, 1, 2):
                vp = v + j * step
                dX = digit(pow(4, 3 * vp + e, MX), t + 1) if checkX else None
                if check4:
                    d4 = digit(pow(4, vp, M4), t)
                    if t == p:
                        ok = (d4 == 2)
                    else:
                        ok = (d4 <= 1)
                    if ok and checkX:
                        ok = (dX <= 1)
                else:
                    ok = (dX <= 1) if checkX else True
                if j == 0 and check4 and checkX:
                    d0_4, d0_X = d4, dX
                if ok:
                    ap(vp)
                    surv += 1
            st["surv_hist"][surv] += 1
            if check4 and checkX and t < p:
                if d0_4 == d0_X:
                    st["same_kill"] += 1
                else:
                    st["diff_kill"] += 1
            if t == p:
                st["p_pass" if surv >= 1 else "p_kill"] += 1
        nodes = new
        lev[t] = len(nodes)
        if not extended_quiet and t > p:
            assert lev[t] == 2 * lev[t - 1], f"x2 growth violated t={t} ({lev[t]} vs {2*lev[t-1]})"
    return lev, nodes, st


def census_direct(p, machine, log=None):
    """SECOND METHOD: direct enumeration over the full period 3^(3p+1)."""
    F1 = (machine == "F1")
    assert p >= 1
    T = 3 * p + 1
    M = 3 ** (3 * p + 3)
    M4 = 3 ** (p + 1)
    assert pow(64, 3 ** T, M) == 1 and pow(4, 3 ** T, M4) == 1  # period receipts
    X = 4 if F1 else 1          # X = 4^(3v+e) mod M at v = 0
    Y = 1                        # 4^v mod 3^(p+1)
    surv = []
    for v in range(3 ** T):
        y = Y                    # (A): digits 0..p-1 quiet, digit p == 2
        okA = True
        for _ in range(p):
            if y % 3 == 2:
                okA = False
                break
            y //= 3
        if okA and (Y // POW3[p]) % 3 == 2:
            x = X                # (B): all digits of X quiet
            while x:
                if x % 3 == 2:
                    break
                x //= 3
            else:
                surv.append(v)
        X = X * 64 % M
        Y = Y * 4 % M4
    if log:
        log(f"[{machine} p={p}] DIRECT full-period enumeration over 3^{T} = {3**T}: "
            f"{len(surv)} survivors")
    return surv


def kill_column(v, machine, cap=256):
    """first column where 4^(3v) resp. 4^(3v+1) has digit 2 (capped scan)."""
    e = 1 if machine == "F1" else 0
    k = 2
    while k <= cap:
        X = pow(4, 3 * v + e, 3 ** (k + 1))
        f = first2(X)
        if f is not None and f <= k:
            return f
        k = k + 1 if k < 8 else k * 2
    return None


def main():
    t0 = time.time()
    L = []
    log = L.append
    log(f"KB-05 census run, start {time.strftime('%H:%M:%S')}")

    # ---- branch digit law sampling (attrition lemma)
    ok = 0
    for t in range(1, 12):
        for v in range(0, 200, 7):
            for j in (1, 2):
                M = 3 ** (t + 3)
                b4, b0, b1 = pow(4, v, M), pow(4, 3 * v, M), pow(4, 3 * v + 1, M)
                w = v + j * POW3[t - 1]
                c4, c0, c1 = pow(4, w, M), pow(4, 3 * w, M), pow(4, 3 * w + 1, M)
                assert digit(c4, t) == (digit(b4, t) + j) % 3
                assert digit(c0, t + 1) == (digit(b0, t + 1) + j) % 3
                assert digit(c1, t + 1) == (digit(b1, t + 1) + j) % 3
                ok += 3
    log(f"branch digit law (+j at the newly revealed column): {ok} sampled assertions PASSED "
        f"(4^v @col t; 4^(3v), 4^(3v+1) @col t+1)")

    # order receipt: ord_{3^T}(64) = 3^(T-2) exactly
    for T in range(3, 34):
        M = 3 ** T
        assert pow(64, 3 ** (T - 2), M) == 1
        if T >= 4:
            assert pow(64, 3 ** (T - 3), M) != 1
    log("order law ord_{3^T}(64) = 3^(T-2) exact, T=3..33: PASSED "
        "=> census period 3^(3p+1) in v is exact (tree covers ALL v)")

    # ---- PRIMARY census runs (cached), verdict table
    R = {}
    for p in range(0, 9):
        for mach in ("F0", "F1"):
            lev, leaves, st = run_tree(p, mach)
            R[(p, mach)] = (lev, leaves, st)

    log("\n===== VERDICT TABLE: joint survivor census {v mod 3^(3p+1): (A) and (B)} =====")
    log(" p |     F0: N_p   census   verdict    |     F1: N_p   census   verdict")
    for p in range(0, 9):
        l0, lf0, _ = R[(p, "F0")]
        l1, lf1, _ = R[(p, "F1")]
        c0 = 0 if p == 0 else l0[3 * p + 1]
        c1 = 0 if p == 0 else l1[3 * p + 1]
        n0 = "-" if p == 0 else l0[p]
        n1 = "-" if p == 0 else l1[p]
        log(f" {p} |  {str(n0):>6} {c0:>8}  {'EMPTY' if c0 == 0 else 'NON-EMPTY'}"
            f"     |  {str(n1):>6} {c1:>8}  {'EMPTY' if c1 == 0 else 'NON-EMPTY'}")
    log("N_p = survivors at level p; census = N(3p+1) = |(A)and(B)| over the full period;")
    log("law census = N_p * 2^(2p+1) (x2 growth beyond level p, asserted in-run).")

    # ---- SECOND METHOD p <= 4 both machines: exact set match
    log("\n===== SECOND METHOD (direct full-period enumeration), p <= 4 =====")
    for p in range(1, 5):
        for mach in ("F0", "F1"):
            lev, leaves, st = R[(p, mach)]
            direct = census_direct(p, mach, log=log)
            assert direct == sorted(leaves), f"MISMATCH {mach} p={p}"
    log("tree census set == direct enumeration set: 8/8 EXACT MATCHES (F0,F1 x p=1..4)")

    # ---- extended tree to level 3p+3 (quiet checks continued past window)
    log("\n===== EXTENDED TREE (X-quietness continued past window) to level 3p+3 =====")
    log(" p |   F0: N(3p+1)  N(3p+2)  N(3p+3) |   F1: N(3p+1)  N(3p+2)  N(3p+3)")
    for p in range(1, 9):
        r = {}
        for mach in ("F0", "F1"):
            lev, _, _ = run_tree(p, mach, T_extra=2, extended_quiet=True)
            r[mach] = (lev[3 * p + 1], lev[3 * p + 2], lev[3 * p + 3])
        log(f" {p} |  {r['F0'][0]:>10} {r['F0'][1]:>8} {r['F0'][2]:>8} "
            f"|  {r['F1'][0]:>10} {r['F1'][1]:>8} {r['F1'][2]:>8}")

    # ---- cross-tab + kill columns
    log("\n===== CROSS-TAB (census survivors by v mod 3 / v mod 9) + kill columns =====")
    for p in range(1, 9):
        for mach in ("F0", "F1"):
            lev, leaves, st = R[(p, mach)]
            if not leaves:
                log(f"[{mach} p={p}] census EMPTY")
                continue
            by3 = {0: 0, 1: 0, 2: 0}
            by9 = {}
            for v in leaves:
                by3[v % 3] += 1
                by9[v % 9] = by9.get(v % 9, 0) + 1
            log(f"[{mach} p={p}] census={len(leaves)}  v mod 3: {dict(sorted(by3.items()))}"
                f"  v mod 9: {dict(sorted(by9.items()))}")
            sample = leaves if len(leaves) <= 12 else leaves[:: max(1, len(leaves) // 10)][:12]
            kcs = [(v, kill_column(v, mach)) for v in sample]
            tag = "4^(3v+1)" if mach == "F1" else "4^(3v)"
            log(f"   sample (v, first2({tag})): {kcs}")

    # ---- attrition tables
    log("\n===== ATTRITION: per-level node counts N_t =====")
    for p in range(2, 9):
        l0 = R[(p, "F0")][0]
        l1 = R[(p, "F1")][0]
        log(f"p={p}: t    : " + " ".join(f"{t:>7d}" for t in range(1, 3 * p + 2)))
        log(f"   F0 N_t : " + " ".join(f"{l0[t]:>7d}" for t in range(1, 3 * p + 2)))
        log(f"   F1 N_t : " + " ".join(f"{l1[t]:>7d}" for t in range(1, 3 * p + 2)))
    log("\nbranch stats, levels 1..p-1 (both conditions active; same-kill => 2 children survive,")
    log("diff-kill => 1) and the level-p bottleneck (the d_p=2 child of 4^v must ALSO be X-quiet):")
    for p in range(2, 9):
        for mach in ("F0", "F1"):
            st = R[(p, mach)][2]
            log(f"[{mach} p={p}] same_kill={st['same_kill']} diff_kill={st['diff_kill']} "
                f"| level-p: parents_pass={st['p_pass']} parents_killed={st['p_kill']}"
                f" | surv/parent hist={dict(sorted(st['surv_hist'].items()))}")

    log(f"\nDone in {time.time()-t0:.1f}s")
    print("\n".join(L))
    with open("/home/z/breach-reports/K-work/KB-05/kb05_census.log", "w") as f:
        f.write("\n".join(L) + "\n")


if __name__ == "__main__":
    sys.exit(main())

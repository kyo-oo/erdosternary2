#!/usr/bin/env python3
"""KG-05 Task 2 — THE 16-KILL THEOREM + the 3-consecutive law + the +-2 power law.
THEOREM (16-KILL, proved here): Z quiet, Z >= 1  =>  16Z is NOT quiet.
Proof: column machine of 16Z = Z + 2*(3Z) + 9Z: col k sum = z_k + 2 z_{k-1} + z_{k-2} + c_k,
carry c <= 2. At the top 1 of Z (position t): columns t+1, t+2 die in ALL cases
(six-case table). Corollaries: KA-09-D (no X, X/4, X/16 all quiet — second proof),
no quiet powers of 4 at distance 2 (BOTH directions m-2 and m+2), every quiet multiple
of 16 has non-quiet cofactor."""
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-05")
from kg05_lib import tri, tri9, from_tri, quiet, quiet9, first2, runs1, isolated, MultAut
from random import Random

def log(*a):
    print(*a, flush=True)

def quiet_by_machine(zd, M=16):
    """run the multiplication machine on quiet digit list zd; return output digits."""
    aut = MultAut(M)
    m = aut.m
    r = aut.r
    b = (0,) * r
    c = 0
    out = []
    for z in zd:
        s = m[0] * z + sum(m[i] * b[i - 1] for i in range(1, r + 1)) + c
        out.append(s % 3)
        c = s // 3
        b = (z,) + b[: r - 1]
    n = 0
    while (b != (0,) * r) or c != 0:
        s = sum(m[i] * b[i - 1] for i in range(1, r + 1)) + c
        out.append(s % 3)
        c = s // 3
        b = (0,) + b[: r - 1]
        n += 1
        if n > 4 * len(zd) + 16:
            return None          # cannot happen: 16Z finite
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out

def main():
    t0 = time.time()
    log("=" * 78)
    log("KG-05 TASK 2 — 16-KILL: Z quiet >= 1  =>  16Z not quiet (PROOF + verification)")
    log("=" * 78)

    # ---- A. the proof: six-case death table at the top 1 of Z ----
    log("\n[A] PROOF RECEIPT. 16 = 121_3: m = (1,2,1) little-endian. Column sum of 16Z:")
    log("    s_k = z_k + 2 z_{k-1} + z_{k-2} + c_k, digit = s_k mod 3, carry c' = s_k // 3 <= 2")
    log("    (since s_k <= 1+2+1+2 = 6). Let t = top position of Z (z_t = 1, z_{>t} = 0),")
    log("    c := c_{t+1} in {0,1,2} arbitrary. Columns t+1, t+2 (z_{t+1} = z_{t+2} = 0):")
    log("      s_{t+1} = 2*z_t + z_{t-1} + c = 2 + z_{t-1} + c")
    log("      s_{t+2} = 2*z_{t+1} + z_t + c_{t+2} = 1 + c_{t+2}")
    log("    six cases (z_{t-1}, c):")
    deaths = []
    for zm1 in (0, 1):
        for c in (0, 1, 2):
            s1 = 2 + zm1 + c
            d1 = s1 % 3
            c2 = s1 // 3
            s2 = 1 + c2
            d2 = s2 % 3
            dead_at = "t+1" if d1 == 2 else ("t+2" if d2 == 2 else "SURVIVES")
            deaths.append(dead_at)
            log(f"      z_(t-1)={zm1}, c={c}: s_(t+1)={s1} (digit {d1}, carry {c2}); "
                f"s_(t+2)={s2} (digit {d2})  ->  dies at {dead_at}")
    assert all(d in ("t+1", "t+2") for d in deaths), "a top state survives!"
    log("    ALL SIX CASES DIE by column t+2: a digit 2 is FORCED in 16Z.  Q.E.D.")
    log("    (The pairwise 121-block analysis of the charter is subsumed: the machine")
    log("     enumerates every carry configuration, including multi-block rescues.)")

    # ---- B. machine vs big-int on all quiet Z < 3^14 (both methods) ----
    log("\n[B] multiplication machine vs big-int 16*Z, all quiet Z in [1, 3^14)")
    mism = ct = 0
    for mask in range(1, 1 << 14):
        zd = [1 if (mask >> i) & 1 else 0 for i in range(14)]
        while len(zd) > 1 and zd[-1] == 0:
            zd.pop()
        Z = from_tri(zd)
        out = quiet_by_machine(zd, 16)
        ref = tri(16 * Z)
        if out != ref:
            mism += 1
            if mism < 4:
                log("    MISMATCH", Z, out, ref)
        ct += 1
    log(f"    checked {ct:,} quiet Z; machine==big-int mismatches: {mism}")
    assert mism == 0

    # ---- C. exhaustive: no quiet Z in [1, 3^22) with 16Z quiet (big-int) ----
    log("\n[C] EXHAUSTIVE HUNT: quiet Z in [1, 3^22), is 16Z ever quiet?")
    survivors = 0
    ct = 0
    for mask in range(1, 1 << 22):
        # quick pre-filter using the machine's low columns? just do big-int:
        Z = 0
        m2 = mask
        i = 0
        while m2:
            if m2 & 1:
                Z += 3 ** i
            m2 >>= 1
            i += 1
        ct += 1
        if quiet(16 * Z):
            survivors += 1
            log("    SURVIVOR:", Z)
    log(f"    checked {ct:,} quiet Z < 3^22; survivors (16Z quiet): {survivors}")
    assert survivors == 0

    # ---- D. contrapositive side: quiet X < 3^20, 16 | X  =>  X/16 NOT quiet ----
    log("\n[D] contrapositive form: quiet X in [16, 3^20) with 16|X: X/16 never quiet")
    ct = bad = 0
    quiet16 = []
    for mask in range(1, 1 << 20):
        alt = 0
        m2 = mask
        i = 0
        while m2:
            if m2 & 1:
                alt += 1 if i % 2 == 0 else -1
            m2 >>= 1
            i += 1
        if alt % 16 != 0:            # cheap mod-16 pre-filter (3^i mod 16 = +-3^j pattern)
            continue
        X = 0
        m2 = mask
        i = 0
        while m2:
            if m2 & 1:
                X += 3 ** i
            m2 >>= 1
            i += 1
        if X % 16:
            continue                  # filter was only necessary
        if not quiet(X):
            continue                  # (mask enumeration is all-quiet by construction)
        ct += 1
        quiet16.append(X)
        if quiet(X // 16):
            bad += 1
            log("    COUNTEREXAMPLE:", X, X // 16)
    log(f"    quiet multiples of 16 in [16,3^20): {ct:,}; with X/16 quiet: {bad}")
    assert bad == 0
    # cross-check count vs KE-07 C3b (65,655)
    log(f"    (KE-07 C3b reports 65,655 quiet X <= 3^20 with 16|X — expect exact match)")

    # ---- E. deep + structured hunts beyond 3^26 ----
    log("\n[E] beyond 3^26: deep random + structured double-tiling candidates")
    rng = Random(424242)
    n = 0
    for _ in range(100000):
        t = rng.randint(30, 64)
        zd = [rng.randint(0, 1) for _ in range(t)]
        zd[-1] = 1
        Z = from_tri(zd)
        assert Z > 3 ** 29
        if quiet(16 * Z):
            log("    DEEP SURVIVOR:", Z)
            n += 1
    log(f"    deep random quiet Z (30-64 trits, > 3^29): 100,000 checked, survivors: {n}")
    # structured: sparse Z = sum 3^g with gaps in [2,6] (4Z-quiet-compatible), 12-20 blocks
    n = 0
    for _ in range(100000):
        blocks = rng.randint(12, 20)
        g = [rng.randint(2, 6) for _ in range(blocks)]
        Z = 0
        p = 0
        for gap in g:
            p += gap
            Z += 3 ** p
        if quiet(16 * Z):
            log("    STRUCTURED SURVIVOR:", Z, g)
            n += 1
    log(f"    structured double-tiling candidates (12-20 blocks, gaps 2..6, Z > 3^24):"
        f" 100,000 checked, survivors: {n}")
    # exhaustive small-gap patterns: all gap patterns with <= 6 blocks, gaps in 2..8
    n = ct2 = 0
    from itertools import product as iproduct
    for blocks in range(1, 7):
        for g in iproduct(range(2, 9), repeat=blocks):
            Z = 0
            p = 0
            for gap in g:
                p += gap
                Z += 3 ** p
            ct2 += 1
            if quiet(16 * Z):
                log("    SMALL-PATTERN SURVIVOR:", Z, g)
                n += 1
    log(f"    exhaustive structured: ALL gap patterns, 1..6 blocks, gaps in [2,8]:"
        f" {ct2:,} checked, survivors: {n}")
    assert n == 0

    # ---- F. the DFA decision (proof-grade, all Z) ----
    log("\n[F] automaton decision (complete for ALL Z): M = 16")
    aut = MultAut(16)
    empty, nstates, acc = aut.language_empty()
    log(f"    reachable states: {nstates}; accepted top states: {len(acc)}")
    log(f"    language {{quiet Z>=1: 16Z quiet}} EMPTY: {empty}")
    assert empty
    log(f"    count_lang(16, t=22) = {aut.count_lang(22)} (must be 0)")
    assert aut.count_lang(22) == 0

    # ---- G. corollaries ----
    log("\n[G] corollaries")
    log("    (1) KA-09-D re-proved in one line: X, X/4, X/16 all quiet => X=16Z with Z quiet")
    log("        => 16-KILL says X = 16Z not quiet. Contradiction. (Also D1: no 3 quiet")
    log("        consecutive powers: take X = 4^(j+2).)")
    log("    (2) EVERY quiet multiple of 16 has a NON-QUIET cofactor: X=256=100111_3 quiet,")
    log(f"        X/16 = 16 = {''.join(map(str, reversed(tri(16))))}_3 NOT quiet (the charter's")
    log("        'no positive multiple of 16 is quiet' is FALSE as stated; cofactor form is exact).")
    for X in (256, 16, 64, 1024, 4096):
        log(f"        X={X}: quiet={quiet(X)}, X%16={X%16}, X/16={X//16} quiet={quiet(X//16) if X%16==0 else 'n/a'}")
    # (3) the +-2 power law: 4^m quiet => 4^(m+-2) not quiet; ladder receipt
    log("    (3) +-2 LAW: 4^m quiet => 16*4^m = 4^(m+2) not quiet AND (m>=2) 4^(m-2) not quiet.")
    Q = [quiet(4 ** m) for m in range(0, 310)]
    quiet_set = [m for m in range(310) if Q[m]]
    log(f"        quiet powers 4^m, m<310: {quiet_set} (expect {{0,1,4}})")
    assert quiet_set == [0, 1, 4]
    pairs2 = [(m, m + 2) for m in range(307) if Q[m] and Q[m + 2]]
    log(f"        pairs (m, m+2) both quiet: {pairs2} (expect [])")
    assert pairs2 == []
    log(f"        spot checks: 4^2={16}={tri(16)[::-1]}_3, 4^3={64}={tri(64)[::-1]}_3,"
        f" 4^6={4096}: quiet? {quiet(4096)}")
    dt = time.time() - t0
    log(f"\nTASK 2 DONE in {dt:.1f}s.")
    log("VERDICT: 16-KILL PROVED (six-case table + machine) + exhaustive 3^22 + DFA-decided;")
    log("no X, X/4, X/16 all quiet at ANY size; no quiet 4-powers at distance 2.")

if __name__ == "__main__":
    main()

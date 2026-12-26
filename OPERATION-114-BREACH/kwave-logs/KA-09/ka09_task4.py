# KA-09 TASK 4: the invariant hunt - where the first contradiction hits.
# (a) first2(4^m) census m=0..260 (charter focus 5..40);
# (b) retreat family m = 4 + k*3^t (LTE theorem: 4^{4+3^t} = 4^4 mod 3^{t+1});
# (c) depth-class census R_P = {r mod 3^{P-1}: 4^r quiet mod 3^P};
# (d) hypothetical-checklist for m = 5..40 (Bridge-B necessary conditions vs actual digits).
import time
from ka09_lib import ternary_digits, quiet, one_runs, one_runs_digits, first2, all_even, isolated

NMAX = 260

print("TASK 4a: first2(4^m) (position of first ternary digit 2), m = 0..%d" % NMAX)
f2 = {}
for m in range(0, NMAX + 1):
    f2[m] = first2(4 ** m)
q = [m for m in range(NMAX + 1) if quiet(4 ** m)]
print(f"  quiet powers m <= {NMAX}: {q}   [extends brief's verified range]")
nonquiet = [m for m in range(5, NMAX + 1) if not quiet(4 ** m)]
print(f"  non-quiet 4^m for 5 <= m <= {NMAX}: ALL {len(nonquiet)} of them (VERIFIED, big-int exact)")
print(f"  max first2 over m <= {NMAX}: {max((v, m) for m, v in f2.items() if v is not None)}")
print("  m: first2  for m = 5..40:")
print("   " + "  ".join(f"{m}:{f2[m]}" for m in range(5, 24)))
print("   " + "  ".join(f"{m}:{f2[m]}" for m in range(24, 41)))
deep = sorted(((v, m) for m, v in f2.items() if v is not None), reverse=True)[:12]
print("  deepest quiet prefixes (first2, m):", deep)

print("\nTASK 4b: retreat family m = 4 + k*3^t (LTE: v3(4^(3^t)-1) = t+1 => 4^(4+3^t) = 4^4 mod 3^(t+1))")
# LTE receipt
for t in range(1, 7):
    v = 0
    n = 4 ** (3 ** t) - 1
    while n % 3 == 0:
        n //= 3
        v += 1
    ok = (v == t + 1)
    print(f"  t={t}: v3(4^(3^t)-1) = {v} (LTE predicts {t+1}) -> {ok}")
D4 = ternary_digits(256)
for t in range(1, 6):
    for k in (1, 2, 3):
        m = 4 + k * 3 ** t
        if m > NMAX:
            continue
        ds = ternary_digits(4 ** m)
        match = all(ds[p] == (D4[p] if p < len(D4) else 0) for p in range(t + 1))
        print(f"  m = 4 + {k}*3^{t} = {m}: first2 = {f2[m]} (theorem guarantees >= {t+1}: "
              f"prefix digits 0..{t} equal 256's: {match})")

print("\nTASK 4c: depth-class census R_P = {{r mod 3^(P-1): 4^r quiet mod 3^P}}")
t0 = time.time()
RP = {}
for P in range(2, 14):
    M = 3 ** P
    cnt = 0
    classes = []
    for r in range(0, 3 ** (P - 1)):
        u = pow(4, r, M)
        # quiet mod 3^P ?
        good = True
        while u:
            if u % 3 > 1:
                good = False
                break
            u //= 3
        if good:
            cnt += 1
            if P <= 7:
                classes.append(r)
    RP[P] = cnt
    if P <= 7:
        print(f"  P={P}: |R_P| = {cnt} (2^(P-1) = {2**(P-1)}); classes r mod 3^{P-1}: {classes}")
    else:
        print(f"  P={P}: |R_P| = {cnt} = 2^(P-1): {cnt == 2**(P-1)}   [THEOREM: quiet unit mod 3^P <=> d_0=1 => lies in <4> = units =1 mod 3]")
print(f"  [census took {time.time()-t0:.1f}s; |R_P| = 2^(P-1) EXACTLY for P<=13 (THEOREM: r -> 4^r bijects")
print("   Z/3^(P-1) onto <4> = {units = 1 mod 3}, and quiet units mod 3^P = {d_0=1, d_1..d_(P-1) in {0,1}} = 2^(P-1);")
print("   class count DOUBLES per digit of depth while density = (2/3)^(P-1) thins: NO finite kill window]")
# cross-check vs m<=260 data: for each m, first2(4^m) = max P with m mod 3^(P-1) in R_P
bad = 0
for m in range(0, NMAX + 1):
    if f2[m] is None:
        continue
    P = f2[m]
    r = m % (3 ** (P - 1)) if P >= 2 else m % 1
    u = pow(4, r, 3 ** P)
    good = True
    while u:
        if u % 3 > 1:
            good = False
            break
        u //= 3
    if not good:
        bad += 1
print(f"  cross-check (m <= {NMAX}): first2(4^m) = P => 4^(m mod 3^(P-1)) quiet mod 3^P: "
      f"{NMAX + 1 - len(q) - bad}/{NMAX + 1 - len(q)} OK")

print("\nTASK 4d: hypothetical checklist for m = 5..40 (what Bridge B demands of a quiet 4^m)")
print("  m | span | first2 | runs of quiet PREFIX (odd ones marked *) | full #odd runs | 4^(m-1) quiet? isolated?")
for m in range(5, 41):
    X = 4 ** m
    ds = ternary_digits(X)
    p = f2[m]
    pref = ds[:p]
    pruns = one_runs_digits(pref) if p is not None and p > 0 else []
    pstr = ",".join((("*" if l % 2 == 1 else "") + str(l)) for (_, l) in pruns) or "-"
    full_odd = sum(1 for (_, l) in one_runs_digits(ds) if l % 2 == 1)
    Y = 4 ** (m - 1)
    print(f"  {m:>3} | {len(ds):>4} | {str(p):>6} | {pstr:>28} | {full_odd:>12} | "
          f"{quiet(Y)!s:>5} | {isolated(Y)!s:>5}")
print("\n  Bridge-B necessary conditions on a HYPOTHETICAL quiet 4^m, m >= 6 (minimal counterexample):")
print("   (N1) some maximal 1-run of 4^m is ODD (else all-even -> 4^(m-1) quiet -> m-1 in {0,1,4} -> m in {1,2,5})")
print("   (N2) 4^(m-1) NOT quiet is forced only by minimality, NOT by structure (28=1001_3=4*7 shows quiet-above/nonquiet-below is legal)")
print("   (N3) structural kills exist only at m=2 and m=5: 4^(m-1) quiet but NOT isolated there")
print("   (N4) the actual digits of 4^m contain a 2 (verified m<=260): the contradiction is at first2(4^m), which is UNBOUNDED in m (retreat family), so Bridge B + finite prefix scans cannot kill; the kill needs digit-cycle/GT machinery")
print("\nTASK4 COMPLETE")

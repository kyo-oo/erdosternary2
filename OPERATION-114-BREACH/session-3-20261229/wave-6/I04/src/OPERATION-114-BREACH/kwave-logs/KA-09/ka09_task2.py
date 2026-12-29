# KA-09 TASK 2: Bridge B verification on ALL quiet X <= 3^t divisible by 4 (t=20 charter,
# extended to 21, 22), second-method DP counts to t=26, structural receipts
# (depth-2 obstruction, T-map isolatedness, H-map, alt==X mod 4), specials.
import time
from ka09_lib import (ternary_digits, quiet, one_runs, one_runs_digits,
                      all_even, isolated, H_map, alt_sum, fib)

def brute_bridge(t, alt_receipt=True):
    """Enumerate ALL quiet X <= 3^t (masks over t+1 ternary positions), X >= 1, 4 | X.
    Verify Bridge B: X/4 quiet  <=>  all maximal 1-runs of X even."""
    BOUND = 3 ** t
    T = t + 1
    pow3 = [3 ** k for k in range(T)]
    delta = [(pow3[i] + 1) // 2 for i in range(T)]  # mask-counter update, tz = i
    X = 0
    n4 = 0; n_even = 0; n_odd = 0; mism = 0
    n16 = 0; n16_d2 = 0; n16_bad = 0
    # n16: quiet multiples of 16; n16_d2: of those, X/4 quiet (legal depth-2 chains);
    # n16_bad: X/4 AND X/16 BOTH quiet (depth-3 chain: must be 0)
    nT_bad = 0               # all-even X with X/4 not isolated (must be 0)
    n_alt_bad = 0            # X%4 != alt mod 4 (receipt of the mod-4 law)
    examples = []
    for m in range(1, 1 << T):
        tz = (m & -m).bit_length() - 1
        X += delta[tz]
        if X > BOUND or (X & 3):
            continue
        n4 += 1
        ds = ternary_digits(X)
        if alt_receipt and alt_sum(ds) % 4 != 0:
            n_alt_bad += 1
        runs = one_runs_digits(ds)
        alleven = all(l % 2 == 0 for (_, l) in runs)
        yq = quiet(X // 4)
        if alleven != yq:
            mism += 1
            if len(examples) < 5:
                examples.append((X, runs, X // 4))
        if alleven:
            n_even += 1
            if not isolated(X // 4):
                nT_bad += 1
        else:
            n_odd += 1
        if X & 15 == 0:
            n16 += 1
            if quiet(X // 4):
                n16_d2 += 1
                if quiet(X // 16):
                    n16_bad += 1
                    if len(examples) < 5:
                        examples.append((X, "DEPTH-3 CHAIN", X // 4, X // 16))
    return dict(t=t, bound=BOUND, n4=n4, n_even=n_even, n_odd=n_odd,
                mismatches=mism, n16=n16, n16_d2=n16_d2, n16_bad=n16_bad, nT_bad=nT_bad,
                alt_bad=n_alt_bad, examples=examples)

def dp_counts(t):
    """Second method: exact counts by digit DP over {0,1}-strings of length t (X < 3^t).
    N4  = # strings with X = 0 mod 4 (alt-sum mod 4 == 0)   [includes X=0]
    NE  = # strings with all 1-runs even                     [includes X=0]
    NI  = # strings with all 1-runs isolated (length 1)      [includes X=0]
    NE_alt0 = # all-even with alt == 0 mod 4 (theorem says == NE)"""
    altc = {0: 1}
    ne = {0: 1}     # runstate 0 = even-so-far/no open run, 1 = open odd run
    ni = {0: 1}     # 0 = last digit not 1, 1 = last digit 1
    ne_alt = {(0, 0): 1}
    for k in range(t):
        sg = 1 if k % 2 == 0 else -1
        naltc = {}
        for a, c in altc.items():
            naltc[a] = naltc.get(a, 0) + c
            naltc[(a + sg) % 4] = naltc.get((a + sg) % 4, 0) + c
        altc = naltc
        a0 = ne.get(0, 0); a1 = ne.get(1, 0)
        ne = {0: a0 + a1, 1: a0}   # eps=0: valid only from 0->0 ; eps=1: 0->1, 1->0
        b0 = ni.get(0, 0); b1 = ni.get(1, 0)
        ni = {0: b0 + b1, 1: b0}   # eps=0: any->0 ; eps=1: only from last-not-1
        nnea = {}
        for (a, s), c in ne_alt.items():
            if s == 0:  # eps=0 closes fine
                nnea[(a, 0)] = nnea.get((a, 0), 0) + c
            nnea[((a + sg) % 4, 1 - s)] = nnea.get(((a + sg) % 4, 1 - s), 0) + c
        ne_alt = nnea
    NE = ne.get(0, 0)
    NE_alt0 = sum(c for (a, s), c in ne_alt.items() if s == 0 and a == 0)
    NE_alt_any = sum(c for (a, s), c in ne_alt.items() if s == 0)
    return dict(t=t, N4=altc.get(0, 0), NE=NE, NI=ni.get(0, 0) + ni.get(1, 0),
                NE_alt0=NE_alt0, NE_alt_any=NE_alt_any,
                total_strings=sum(altc.values()))

print("=" * 100)
print("KA-09 TASK 2: Bridge B census  [X quiet & 4|X:  X/4 quiet <=> all maximal 1-runs even]")
print("=" * 100)

# ---- specials: the three quiet powers + the structural kill demo ----
print("\n--- quiet powers of 4 under Bridge B ---")
for (m, note) in [(0, "4^0 = 1: not divisible by 4 -> Bridge B not applicable"),
                  (1, "4^1 = 4"), (4, "4^4 = 256")]:
    X = 4 ** m
    runs = one_runs(X)
    print(f"m={m}: X={X} ternary=" + "".join(str(d) for d in reversed(ternary_digits(X))) + "_3",
          f"runs={runs} all_even={all_even(runs)} quiet(X/4)={quiet(X//4) if X%4==0 else 'N/A'}  [{note}]")
print("structural kill rule (4^m quiet => 4^(m-1) quiet AND isolated):")
for m in (2, 5):
    Y = 4 ** (m - 1)
    print(f"  m={m}: 4^(m-1) = {Y} isolated={isolated(Y)} -> "
          f"4^m = {4**m} quiet? {quiet(4**m)} (kill fires: {quiet(Y) and not isolated(Y)})")
print("counterexample to '4Y quiet => Y quiet' (why Bridge B needs X/4 quiet as hypothesis):")
print(f"  X=28=1001_3 quiet, X/4=7=21_3 NOT quiet; runs(28)={one_runs(28)} (odd) -> Bridge B consistent")

# ---- brute census ----
print("\n--- brute-force census (mask enumeration, all quiet X <= 3^t with 4|X) ---")
res = {}
for t in (20, 21, 22):
    t0 = time.time()
    res[t] = brute_bridge(t, alt_receipt=(t <= 21))
    r = res[t]
    print(f"t={t} (X <= 3^{t} = {r['bound']}): #quiet&4|X = {r['n4']}, "
          f"all-even (= X/4 quiet) = {r['n_even']}, odd-runs (= X/4 not quiet) = {r['n_odd']}, "
          f"BRIDGE-B MISMATCHES = {r['mismatches']}, quiet-mult-of-16 = {r['n16']} "
          f"(X/4 quiet: {r['n16_d2']} [legal depth-2 chains]; X/4 AND X/16 both quiet: "
          f"{r['n16_bad']} [depth-3, must be 0]), all-even with X/4 not isolated: "
          f"{r['nT_bad']} [must be 0], alt-receipt violations: {r['alt_bad']} "
          f"[{time.time()-t0:.1f}s]")
    if r["examples"]:
        print("   !!! BRIDGE B COUNTEREXAMPLES:", r["examples"])

# ---- second method: DP ----
print("\n--- second method: digit-DP exact counts (strings length t <=> X < 3^t, incl. X=0) ---")
ok_dp = True
for t in range(2, 27):
    d = dp_counts(t)
    # closed forms (proved): N4 = 2^(t-2) + 2^(floor(t/2)-1) ; NE = F_{t+1} ; NI = F_{t+2}
    n4_formula = 2**(t - 2) + 2**(t // 2 - 1)
    ne_formula = fib(t + 1)
    ni_formula = fib(t + 2)
    line_ok = (d["N4"] == n4_formula and d["NE"] == ne_formula and d["NI"] == ni_formula
               and d["NE_alt0"] == d["NE"] and d["total_strings"] == 2 ** t)
    ok_dp = ok_dp and line_ok
    if t in (4, 8, 12, 16, 20, 21, 22, 24, 26) or not line_ok:
        print(f"t={t:2d}: N4={d['N4']} (formula {n4_formula}) NE={d['NE']} (F_(t+1)={ne_formula}) "
              f"NI={d['NI']} (F_(t+2)={ni_formula}) NE&alt0={d['NE_alt0']} "
              f"total={d['total_strings']} == 2^t:{d['total_strings']==2**t}  {'OK' if line_ok else 'FAIL'}")
print("DP closed forms N4 = 2^(t-2)+2^(floor(t/2)-1), NE = F_(t+1), NI = F_(t+2) hold for all t in [2,26]:", ok_dp)

print("\n--- DP vs brute cross-check (X >= 1: subtract the X=0 string) ---")
for t in (20, 21, 22):
    d = dp_counts(t)
    r = res[t]
    c1 = (d["N4"] - 1 == r["n4"])
    c2 = (d["NE"] - 1 == r["n_even"])
    c3 = (r["n_odd"] == r["n4"] - r["n_even"])
    print(f"t={t}: DP(N4)-1={d['N4']-1} vs brute n4={r['n4']} -> {c1}; "
          f"DP(NE)-1={d['NE']-1} vs brute all-even={r['n_even']} -> {c2}; odd split -> {c3}")

# ---- third method: direct scan 1..10^6 (no masks) + H-map + depth-2 ----
print("\n--- third method: direct scan X=1..10^6 (independent enumeration) + H-map + depth-2 ---")
n_q4 = 0; mism2 = 0; n_h = 0; h_bad = 0; d2_bad = 0; n_d2 = 0
for X in range(1, 10 ** 6 + 1):
    if X & 3:
        # H-map check runs on any X (digits 0/1/2) with all maximal nonzero runs even
        pass
    ds = ternary_digits(X)
    # H-map: all maximal runs of EQUAL NONZERO digit even => 4|X and X/4 == H(X)
    k = 0; ok = True
    while k < len(ds):
        if ds[k] != 0:
            j = k
            while j < len(ds) and ds[j] == ds[k]:
                j += 1
            if (j - k) % 2 == 1:
                ok = False
            k = j
        else:
            k += 1
    if ok:
        n_h += 1
        if X % 4 != 0 or X // 4 != H_map(X):
            h_bad += 1
    if quiet(X):
        if X & 3 == 0:
            n_q4 += 1
            alleven = all(l % 2 == 0 for (_, l) in one_runs_digits(ds))
            if alleven != quiet(X // 4):
                mism2 += 1
            if X & 15 == 0:
                n_d2 += 1
                if quiet(X // 4) and quiet(X // 16):
                    d2_bad += 1
print(f"scan 1..10^6: quiet&4|X: {n_q4}, Bridge-B mismatches: {mism2} [must be 0]; "
      f"X with all-runs-even (any digits): {n_h}, H-map violations: {h_bad} [must be 0]; "
      f"quiet multiples of 16: {n_d2}, with X/4 AND X/16 both quiet: {d2_bad} [depth-3, must be 0]")

# ---- 3-consecutive-quiet-powers law receipt (powers of 4 up to 260) ----
quietpow = [m for m in range(0, 261) if quiet(4 ** m)]
trip = [j for j in range(0, 259) if all(m in quietpow for m in (j, j + 1, j + 2))]
print(f"\nquiet powers 4^m for m <= 260: {quietpow}; 3-consecutive triples: {trip} [must be empty]")
print("domino law on powers: for every m<=260 with 4^(m-1) quiet: 4^m quiet <=> 4^(m-1) isolated:")
viol = []
for m in range(1, 261):
    Y = 4 ** (m - 1)
    if quiet(Y):
        if quiet(4 ** m) != isolated(Y):
            viol.append(m)
print(f"  quiet levels m-1 in [0,259]: {[m-1 for m in range(1,261) if quiet(4**(m-1))]}"
      f" -> violations: {viol} [must be empty]")

# ---- T-bijection range check ----
print("\n--- T-bijection: {quiet X all-even runs} <-> {quiet Y isolated, via X=4Y} ---")
for t in (12, 16, 20):
    lhs = 0; rhs = 0
    B = 3 ** t
    # lhs: quiet X < B all-even (X>=1)  [brute force small t]
    # rhs: quiet isolated Y >= 1 with 4Y < B
    # enumerate masks over t positions
    T = t
    pow3 = [3 ** k for k in range(T)]
    delta = [(pow3[i] + 1) // 2 for i in range(T)]
    X = 0
    for m in range(1, 1 << T):
        tz = (m & -m).bit_length() - 1
        X += delta[tz]
        ds = ternary_digits(X)
        if all_even(one_runs_digits(ds)):   # X quiet by construction
            lhs += 1
        if isolated(X) and 4 * X < B:
            rhs += 1
    print(f"t={t}: #quiet all-even X < 3^t = {lhs}  vs  #quiet isolated Y with 4Y < 3^t = {rhs}  equal: {lhs == rhs}")

print("\nTASK2 COMPLETE")

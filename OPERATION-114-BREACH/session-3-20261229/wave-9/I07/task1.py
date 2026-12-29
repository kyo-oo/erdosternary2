import sys, time
from collections import Counter
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07")
from i07lib import *

out = open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07/task1.txt", "w")
def P(*a):
    print(*a); print(*a, file=out)

# ---------- (a) brute force of the truncation rule ----------
t0 = time.time()
viol_rule = 0; viol_univ = 0; min_gap = 10**9; gap_at = None
notsharp = Counter(); max_lag = 0; max_lag_at = None
checked = 0
for s in range(1, 41):
    for Pp in range(1, 201):
        Kp = Krule(s, Pp)
        # scan k in (Kp, 2Pp+20]: beyond that e_k >= k >= 2Pp+20 > Pp (e_k >= k for s>=1)
        for k in range(Kp + 1, 2 * Pp + 21):
            ek = e_val(k, s)
            checked += 1
            if ek < Pp:
                viol_rule += 1
            if ek - Pp < min_gap:
                min_gap = ek - Pp; gap_at = (s, Pp, k)
        # universal rule k >= P
        for k in range(Pp, 2 * Pp + 21):
            if e_val(k, s) < Pp:
                viol_univ += 1
        ks = ksharp(s, Pp)
        lag = Kp - ks
        if lag > 0:
            notsharp[lag] += 1
        if lag > max_lag:
            max_lag = lag; max_lag_at = (s, Pp, Kp, ks)
P("TASK 1(a): truncation rule K(P)=floor((2P-1)/(2s+1)), s=1..40, P=1..200")
P("  values of e_k checked beyond K(P):", checked, " violations (e_k < P):", viol_rule)
P("  min over all s,P,k>K(P) of e_k - P =", min_gap, "at (s,P,k) =", gap_at)
P("  universal rule K=P-1: violations:", viol_univ)
P("  (s,P) pairs where K(P) is NOT the sharp truncation (sharp < K(P)): %d of 8000" % sum(notsharp.values()))
P("  lag K(P)-sharp histogram:", dict(sorted(notsharp.items())), " max lag", max_lag, "at", max_lag_at)
P("  time %.1fs" % (time.time() - t0))

# ---------- (b) truncated-sum identity, all charts K <= 3000, P = 50 ----------
t0 = time.time()
Pp = 50; M = 3 ** Pp
ch = charts(3000)
ok_full = ok_trunc = ok_sharp = ok_minus = 0
need_last = 0; bad = []
prev_e = Counter()   # for the 'naive stop at first e_k >= P' rule: does it fail?
naive_ok = 0
for (K, s, a, j) in ch:
    A = series(K, s, a, j, Pp)
    orc = pow(4, K, M)
    Kp = Krule(s, Pp)
    ks = ksharp(s, Pp)
    full = sum(A) % M
    trunc = sum(A[:Kp + 1]) % M
    sharp = sum(A[:ks + 1]) % M
    minus = sum(A[:Kp]) % M          # drop term K(P)
    ok_full += (full == orc); ok_trunc += (trunc == orc); ok_sharp += (sharp == orc); ok_minus += (minus == orc)
    if e_val(Kp, s) < Pp:
        need_last += 1
        if minus == orc:
            bad.append((K, s, a, j))
    # naive rule: stop at first k with e_k >= P
    kstop = next(k for k in range(1, Pp + 1) if e_val(k, s) >= Pp)
    naive_ok += (sum(A[:kstop + 1]) % M == orc)
P("TASK 1(b): truncated identity 4^K = 4^a sum_{k<=K(P)} T_k mod 3^50, all charts K <= 3000 (%d charts)" % len(ch))
P("  full series == oracle:", ok_full, " truncated at K(P) == oracle:", ok_trunc, " sharp truncation == oracle:", ok_sharp)
P("  term K(P) has e_K < P (genuinely non-zero mod 3^50):", need_last, " of those, dropping it still gives oracle:", len(bad))
P("  dropped-term failures (should equal need_last):", ok_minus)
P("  naive 'stop at first e_k>=P' rule holds:", naive_ok, "of", len(ch))
P("  time %.1fs" % (time.time() - t0))
out.close()

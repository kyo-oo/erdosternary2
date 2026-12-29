"""A05 Theorem A (two-term zone, sharp).  Rows s+1..2s (positions s+2..2s+2).
 (1) exhaustive over ALL digit vectors c mod 3^(2s+1) (s=1..4, all admissible a): the two-term formula
     d_i = (L_i + q_{i-s-1} + gamma_i) mod 3 agrees with the full-order truncated exponential on every zone row;
     longest run of consecutive cancelled hits in the zone = s; count of c attaining it, with/without quiet low rows.
 (2) construction realised as integers K and checked with the oracle pow(4,K,3^(p+1))//3^p%3 for s=1..40, all a.
"""
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-4/A05')
from lib import *


def zone_digits_two_term(a, s, c):
    """rows s+1..2s via c + 3^(s+1) q, q = c^2 * inv(2*4^a) mod 3^s; returns (physical digits, L digits, q digits)"""
    n = s + 1
    L = digits_low(c, 2 * s + 1)
    q = c * c % P3[s] * pow(2 * 4 ** a, -1, P3[s]) % P3[s]
    qd = digits_low(q, s)
    out, gam = [], 0
    for i in range(n, 2 * s + 1):
        tot = L[i] + qd[i - n] + gam
        out.append(tot % 3); gam = 1 if tot >= 3 else 0
    return out, L[n:2 * s + 1], qd


tot_checks = 0
for s in range(1, 5):
    n = s + 1
    for a in [a for a in range(3 ** s) if 4 ** a < 3 ** n]:
        rfull = rows_needed(s, 2 * s)
        best = 0; natt = 0; natt_quiet = 0; mism = 0; nz = 3 ** (2 * s + 1)
        for c in range(nz):
            phys, Lz, qd = zone_digits_two_term(a, s, c)
            full = H_rows(a, s, c, 2 * s + 1, rfull)
            for i in range(s):
                if full[n + i] != phys[i]:
                    mism += 1
            flags = [(Lz[i] == 2 and phys[i] != 2) for i in range(s)]
            rl, _ = max_run(flags)
            if rl > best:
                best, natt, natt_quiet = rl, 1, 0
            elif rl == best:
                natt += 1
            if rl == s:
                low = digits_low(c, n)
                if all(t <= 1 for t in low):
                    natt_quiet += 1
            tot_checks += s
        print(f"(1) s={s} a={a}: all {nz} digit vectors, zone rows={s*nz}, two-term vs full-order mismatches={mism}; "
              f"max run={best} (zone length {s}); #c attaining={natt}; of which with quiet low rows 0..s: {natt_quiet}", flush=True)
print("total zone rows checked (1):", tot_checks)

# (2) construction + oracle
print("(2) construction c: low s digits x quiet if possible such that q=2*4^-a x^2 mod 3^s has digits 1..s-1 != 2; rows s+1..2s all 2")
ok = 0; tot = 0; quiet_ok = 0; nxt = 0
for s in range(1, 41):
    n = s + 1
    for a in [a for a in range(3 ** s) if 4 ** a < 3 ** n]:
        tot += 1
        inv = pow(2 * 4 ** a, -1, P3[s])
        xs = None
        for x in range(2 ** s):
            # x is the integer with quiet digits; skip x=0 (then 3|c, q=0, first hit not cancelled)
            v = 0
            for t in range(s):
                if (x >> t) & 1:
                    v += P3[t]
            if v == 0:
                continue
            q = v * v % P3[s] * inv % P3[s]
            qd = digits_low(q, s)
            if all(qd[t] != 2 for t in range(1, s)):
                xs = v; break
        if xs is None:
            c_low = pow(2, a + 1, P3[s])   # A01's construction: q = 2 mod 3^s
            kind = 'unconstrained'
        else:
            c_low = xs; kind = 'quiet-low'
        # digit_s of c: 0 (quiet); rows s+1..2s: all 2
        c = c_low + sum(2 * P3[i] for i in range(n, 2 * s + 1))
        j = c * pow(4 ** a * ustar(2 * s + 1), -1, P3[2 * s + 1]) % P3[2 * s + 1]
        if j == 0:
            j = P3[2 * s + 1]
        K = a + P3[s] * j
        OR = oracle_rows(a, s, j, 2 * s + 2)
        cc = digits_low(c_mod(a, j, 2 * s + 1), 2 * s + 1)
        good = all(cc[i] == 2 for i in range(n, 2 * s + 1)) and all(OR[i] != 2 for i in range(n, 2 * s + 1)) \
            and all(cc[i] == OR[i] for i in range(n))
        # low digits of 4^K (positions 0..s) equal digits of c (rows 0..s); report whether c low rows are quiet
        lowquiet = all(cc[i] <= 1 for i in range(n))
        next2 = (OR[2 * s + 1] == 2)
        ok += good; quiet_ok += (good and lowquiet); nxt += next2
        ok += good; quiet_ok += (good and lowquiet)
        if not good or s <= 6:
            print(f"    s={s} a={a} kind={kind} c_low={c_low} j={j} K={K} oracle-zone-digits={OR[n:2*s+1]} low-quiet={lowquiet} next-row-digit={OR[2*s+1]} OK={good}")
print(f"(2) constructions verified by oracle: {ok}/{tot}; with quiet low rows: {quiet_ok}/{tot}; run followed by a real 2 at row 2s+1: {nxt}/{tot}")

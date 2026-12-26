# KC-03 Task 3 (+5): depth chain verification — m_k = c * prod_{i<k} (3^{4^i (M+1)}+1),
# chain law M_k = 4^k (M+1) - 1; four-copy block identities at every depth;
# digit-copy non-quietness inheritance at every depth; power-of-2 exclusion.
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-03')
from kc03_lib import *

def depth_chain(c, K=3):
    c3 = c ** 3
    M = span(c3)          # M_0
    T = M + 1
    print("=" * 78)
    print(f"DEPTH CHAIN for c = {c}:  M = {M}, T = {T}")
    print("=" * 78)
    m = c
    m3 = c3
    Mk = M
    all_ok = True
    for k in range(1, K + 1):
        j = Mk + 1                        # next clean shift = M_{k-1}+1 = 4^{k-1}(M+1)
        exp_j = 4 ** (k - 1) * T
        assert j == exp_j, f"chain shift mismatch at k={k}"
        prev3, prev_span, prev_m = m3, Mk, m
        m = m * (3 ** j + 1)
        m3 = m ** 3
        m3_alt = prev3 * (3 ** j + 1) ** 3     # second computation path
        assert m3 == m3_alt, f"depth-{k} cube two-path mismatch"
        Mk = span(m3)
        exp_Mk = 4 ** k * T - 1
        q = quiet(m3)                          # both extractors inside
        nq = not quiet(m)
        # four-copy block identities: blocks of prev3 (= m_{k-1}^3) at 0, j+1, 2j+1, 3j
        ident, b1, b2, b3, b4 = blockcopy_check(m, prev3, j, prev_span)
        # digit-copy inheritance: m = prev_m + prev_m * 3^j, blocks disjoint (j >= span(prev_m))
        s = span(prev_m)
        dm = digits_agree(m)
        dprev = digits_agree(prev_m)
        copy_low  = dm[:s] == dprev
        copy_high = dm[j:j + s] == dprev
        # power-of-2 exclusion: odd part of m is divisible by odd prime c > 1
        mm = m
        while mm % 2 == 0:
            mm //= 2
        odd_carrier = (m % c == 0) and (mm % c == 0) and mm > 1
        ok = (q and nq and Mk == exp_Mk and ident and b1 and b2 and b3 and b4
              and copy_low and copy_high and odd_carrier)
        all_ok = all_ok and ok
        print(f"depth k={k}: shift j_{k} = M_{{k-1}}+1 = {j} (= 4^{k-1}*T = {exp_j})")
        print(f"  m_{k} has {span(m)} trits; m_{k}^3 quiet (2 extractors): {q}; "
              f"m_{k} non-quiet: {nq}")
        print(f"  span(m_{k}^3) = M_{k} = {Mk};  chain law 4^{k}(M+1)-1 = {exp_Mk}: "
              f"{'VERIFIED' if Mk == exp_Mk else 'FAIL'}")
        print(f"  four-copy block identities vs m_{k-1}^3: ident={ident} b1={b1} b2={b2} "
              f"b3={b3} b4={b4}")
        print(f"  digit-copy of m_{k-1} at offsets 0 and j={j}: low={copy_low} high={copy_high} "
              f"(span(m_{k-1}) = {s} <= j)")
        print(f"  power-of-2 exclusion: c = {c} divides m_{k}; odd part of m_{k} = "
              f"{mm} > 1 and divisible by c: {odd_carrier}")
        print(f"  => depth-{k} ALL CHECKS: {'PASS' if ok else 'FAIL'}")
    # also: every j-sweep member carries the odd prime c (task 5, depth-1 family)
    print(f"\npower-of-2 exclusion, depth-1 family (j = 0..M+5): every c*(3^j+1) divisible by "
          f"odd prime c = {c}: ", end="")
    ok5 = all(((c * (3 ** j + 1)) % c == 0) and c > 1 for j in range(0, M + 6))
    print("TRIVIAL (c | c*(3^j+1) always, c odd prime > 1) — VERIFIED" if ok5 else "FAIL")
    return all_ok and ok5

ok = True
for c in [7489, 61933]:
    ok = depth_chain(c) and ok
print()
print("DEPTH CHAINS (k=1,2,3) BOTH CORES:", "ALL PASS" if ok else "CHECK OUTPUT")

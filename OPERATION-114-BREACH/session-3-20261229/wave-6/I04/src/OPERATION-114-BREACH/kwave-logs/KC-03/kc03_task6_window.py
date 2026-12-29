# KC-03 Task 6: window-machine signature + comparison table.
# For each F0 core (562, 7489, 61933) and the F1 falsifier (871070230939, contrast):
#   p = first2(c), n0 = c mod 3^p, w = c // 3^p;
#   c^3 = A + B + C + D, A = n0^3, B = n0^2 w 3^(p+1), C = n0 w^2 3^(2p+1), D = w^3 3^(3p)
#   (F1 machine: same with 4* each term, target 4c^3).
# Forced +2 at column p+1 (seed), absorption carry tree, forced-zero window [p+2, 2p].
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-03')
from kc03_lib import *

def col_str(X, lo, hi):
    ds = digits_agree(X)
    return ''.join(str(ds[i]) if i < len(ds) else '0' for i in range(lo, hi + 1))

def window_machine(c, mult, label):
    """mult=1: F0 machine on c^3; mult=4: F1 machine on 4c^3."""
    tgt = mult * c ** 3
    p = first2(c)
    n0 = c % (3 ** p)
    w = c // (3 ** p)
    A = mult * n0 ** 3
    B = mult * n0 ** n0 and None  # placeholder replaced below
    B = mult * (n0 ** 2 * w) * 3 ** (p + 1)
    C = mult * (n0 * w ** 2) * 3 ** (2 * p + 1)
    D = mult * (w ** 3) * 3 ** (3 * p)
    assert A + B + C + D == tgt, "decomposition identity FAILS"
    ad = digits_agree(A); bd = digits_agree(B // 3 ** (p + 1))
    td = digits_agree(tgt)
    print(f"\n--- {label}: c = {c}, first2 p = {p}, n0 = {n0} (={str3(n0)}_3), "
          f"w = {w} (={str3(w)}_3) ---")
    print(f"    n0 quiet: {quiet(n0)}, n0 mod 3 = {n0 % 3} (expect 1), w mod 3 = {w % 3} (expect 2)")
    print(f"    target = {mult}*c^3 {'quiet' if quiet(tgt) else 'NOT quiet'}; "
          f"span = {span(tgt)}")
    # forced 2 at column p+1: seed digit of B at its bottom column p+1
    seed = (mult * n0 ** 2 * w) % 3
    a_p1 = ad[p + 1] if p + 1 < len(ad) else 0
    d_p1 = td[p + 1] if p + 1 < len(td) else 0
    print(f"    SEED at col p+1 = {p+1}: seed digit = (mult*n0^2*w) mod 3 = {seed} "
          f"(FORCED 2) + a_(p+1) = {a_p1} + carry 0 -> sum {a_p1 + seed}: "
          f"digit {d_p1}, carry 1 injected")
    # carry tree: propagate A + B from column p+1 upward until carry dies; report run length
    carry = 0
    runstart = None
    run = []
    i = p + 1
    carry_in = 0
    while True:
        a_i = ad[i] if i < len(ad) else 0
        b_i = bd[i - (p + 1)] if 0 <= i - (p + 1) < len(bd) else 0
        # C enters at 2p+1 (mult*n0w^2 bottom digit), D at 3p — include for exactness
        c_i = (digits_agree(C // 3 ** (2 * p + 1))[i - (2 * p + 1)]
               if 2 * p + 1 <= i < 2 * p + 1 + span(C // 3 ** (2 * p + 1)) else 0)
        d_i = (digits_agree(D // 3 ** (3 * p))[i - 3 * p]
               if 3 * p <= i < 3 * p + span(D // 3 ** (3 * p)) else 0)
        s = a_i + b_i + c_i + d_i + carry_in
        digit = s % 3
        carry_out = s // 3
        if i <= 2 * p + 3:
            run.append((i, a_i, b_i, c_i, d_i, carry_in, digit, carry_out))
        carry_in = carry_out
        if carry_in == 0 and i > 2 * p + 1:
            break
        i += 1
        if i > span(tgt) + 1:
            break
    print(f"    absorption columns (col, a, b, c-term, d-term, carry_in, digit, carry_out):")
    for r in run:
        print(f"      {r}")
    # forced-zero window [p+2, 2p]
    if 2 * p >= p + 2:
        win = col_str(tgt, p + 2, 2 * p)
        wz = all(ch == '0' for ch in win)
        print(f"    WINDOW [p+2, 2p] = [{p+2}, {2*p}] in target digits: '{win}'  "
              f"all-zero: {wz}")
    else:
        win = "(empty: 2p < p+2)"
        wz = None
        print(f"    WINDOW [p+2, 2p] = [{p+2}, {2*p}]: {win}")
    print(f"    target digit map, columns {p-1}..{2*p+3}: "
          f"'{col_str(tgt, max(0, p-1), 2*p+3)}'  (cols {max(0,p-1)}..{2*p+3}, "
          f"p+1={p+1} is index {p+1 - max(0,p-1)} in string)")
    return dict(c=c, p=p, M=span(c ** 3), T=span(c ** 3) + 1, win=win, winzero=wz,
                s=span(c), f2=first2(c))

print("=" * 78)
print("TASK 6a — WINDOW-MACHINE SIGNATURE, F0 machine (target c^3, mult=1)")
print("=" * 78)
rows = [window_machine(c, 1, f"F0 core {c}") for c in [562, 7489, 61933]]
print()
print("=" * 78)
print("TASK 6b — F1-style machine on the F0 cores (target 4c^3, mult=4) [contrast data]")
print("=" * 78)
rows4 = [window_machine(c, 4, f"4*({c})^3") for c in [562, 7489, 61933]]
print()
print("=" * 78)
print("TASK 6c — F1 falsifier 871070230939 (target 4n^3 = its F1 machine; and n^3 contrast)")
print("=" * 78)
f1 = 871070230939
rowf1 = window_machine(f1, 4, "F1 falsifier, 4n^3")
print(f"    (F1 falsifier: 4n^3 quiet = {quiet(4 * f1 ** 3)}, n^3 quiet = {quiet(f1 ** 3)}, "
      f"n quiet = {quiet(f1)}")

print()
print("=" * 78)
print("TASK 6d — COMPARISON TABLE (F0 primitive cores; 562 from KC-02, re-derived here)")
print("=" * 78)
hdr = (f"{'core':>7} {'factorization':>16} {'odd-prime carrier':>18} {'span(c)':>7} "
       f"{'first2':>6} {'c mod 3':>7} {'M':>3} {'T=M+1':>5} {'M1':>4} {'M2':>5} "
       f"{'win[p+2,2p] c^3':>17} {'all0?':>6}")
print(hdr)
facts = {562: "2*281", 7489: "7489 (prime)", 61933: "61933 (prime)"}
carriers = {562: "281", 7489: "7489", 61933: "61933"}
for r, r4 in zip(rows, rows4):
    c = r['c']; M = r['M']; T = r['T']
    print(f"{c:>7} {facts[c]:>16} {carriers[c]:>18} {r['s']:>7} {r['p']:>6} "
          f"{c % 3:>7} {M:>3} {T:>5} {4*T-1:>4} {16*T-1:>5} {r['win']:>17} {str(r['winzero']):>6}")
print()
print("F1 contrast: 871070230939 = 254731*3419569, first2 = "
      f"{rowf1['p']}, carrier 254731 & 3419569, 4n^3 window [p+2,2p] = '{rowf1['win']}' "
      f"all-zero: {rowf1['winzero']}")

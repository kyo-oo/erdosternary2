# KC-03 Task 2 + 4: full j-sweep 1..M+5 — quiet-cube set (expect exactly j >= M+1),
# collision set Col(c) emptiness, and member non-quietness table (small-j + all j).
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-03')
from kc03_lib import *

def sweep(c):
    c3 = c ** 3
    M = span(c3)
    T = M + 1
    print("=" * 78)
    print(f"CORE c = {c}:  M = {M}, T = M+1 = {T}, span(c) = {span(c)}")
    print("=" * 78)
    print(f"{'j':>3} {'span(n)':>8} {'quiet(n)':>8} {'quiet(n^3)':>10} {'#2s(n^3)':>8} "
          f"{'first2(n^3)':>11} {'span(n^3)':>9}  note")
    quiet_cube_js = []
    quiet_member_js = []
    for j in range(0, M + 6):
        n = c * (3 ** j + 1)
        n3 = n ** 3
        n3_alt = c3 * (3 ** j + 1) ** 3          # second computation path
        assert n3 == n3_alt, f"two-path cube mismatch at j={j}"
        assert digits3_divmod(n3) == digits3_pow(n3)  # both extractors agree
        qc = quiet(n3)
        qn = quiet(n)
        f2 = first2(n3)
        note = ""
        if qc:
            quiet_cube_js.append(j)
            note = "QUIET CUBE"
        if qn:
            quiet_member_js.append(j)
            note += " QUIET MEMBER(!)"
        if j == M:
            note += f" T-1: expect one 2 at col {3*M}"
        print(f"{j:>3} {span(n):>8} {str(qn):>8} {str(qc):>10} {count2s(n3):>8} "
              f"{str(f2):>11} {span(n3):>9}  {note}")
    print(f"\nquiet-cube shifts found: {quiet_cube_js}")
    expected = list(range(T, M + 6))
    print(f"expected (>= T = {T}):    {expected}")
    col = [j for j in quiet_cube_js if j < T]
    print(f"COLLISION SET Col(c) = {{j < T : cube quiet}} = {col}  ->  "
          f"{'EMPTY (KA-06 claim VERIFIED)' if not col else 'NON-EMPTY!! SURPRISE!!'}")
    exact = (quiet_cube_js == expected)
    print(f"quiet-cube set == exactly [T..M+5]: {exact}")
    print(f"quiet MEMBERs (n itself quiet) among j=0..M+5: {quiet_member_js}  "
          f"({'NONE — all members non-quiet (Task 4)' if not quiet_member_js else 'SURPRISE'})")
    return quiet_cube_js == expected and not col and not quiet_member_js

ok = True
for c in [7489, 61933]:
    ok = sweep(c) and ok
print()
print("BOTH SWEEPS:", "ALL PASS" if ok else "CHECK OUTPUT")

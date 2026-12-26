# kc06_t1x_patterns.py — print U15 table + verify the "1 0^{a-1} 1 0^{a-2} 1" family law:
#   n_a = 1 + 3^a + 3^{2a-1}  (a >= 3):
#   n_a^3 = 3^{6a-3} + 3^{5a-1} + 3^{4a} + 3^{4a-1} + 3^{3a+1} + 3^{2a+1} + 3^{2a} + 3^{a+1} + 1
#   (nine 1s at distinct columns for a >= 3; a = 1, 2 die: 7^3 = 343, 37^3 = 50653).
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-06")
from kc06_lib import tri, tstr, quiet, quiet_digits, span, rep, one01

WORK = "/home/z/breach-reports/K-work/KC-06"
U15 = [int(x) for x in open(f"{WORK}/f0_unit15.txt").read().split()]
U13 = [int(x) for x in open(f"{WORK}/f0_unit13.txt").read().split()]
print(f"U15 = {len(U15)} 3-free members; NEW vs U13 ({len(U13)}):")
s13 = set(U13)
for u in U15:
    tag = ""
    for t in range(1, 30):
        if rep(t) == u:
            tag = f" = 1^{t} (repunit r_{t})"
            break
    if not tag:
        for t in range(0, 20):
            if one01(t) == u:
                tag = f" = 10^{t}1"
                break
    if not tag:
        for a in range(3, 12):
            if 1 + 3**a + 3**(2*a-1) == u:
                tag = " = 1+3^%d+3^%d (family-A a=%d)" % (a, 2*a-1, a)
                break
    mark = "" if u in s13 else "  <== NEW at 3^15"
    print(f"  {u:>9} = {tstr(u)}_3{tag}{mark}")

print("\nFAMILY A LAW: n_a = 1+3^a+3^(2a-1), a = 1..14:")
for a in range(1, 15):
    n = 1 + 3**a + 3**(2*a-1)
    Q = quiet(n**3)
    if a >= 3:
        pos = {0, a+1, 2*a, 2*a+1, 3*a+1, 4*a-1, 4*a, 5*a-1, 6*a-3}
        assert Q, a
        assert sum(3**p for p in pos) == n**3, a
        assert set(i for i, d in enumerate(tri(n**3)) if d == 1) == pos, a
    else:
        assert not Q, a
    print(f"  a={a}: n = {n}, quiet(n^3) = {Q}")
print("family A: member <=> a >= 3, exact 9-column formula verified a = 3..14; "
      "a=1 (n=7) and a=2 (n=37) die (37^3 = 50653 has digit 2 at column 9 = 3a+1+... collision 4a-1=3a+1)")
# receipt for the a=2 failure columns: 3a+1 = 7 and 4a-1 = 7 collide -> 2*3^7 in 37^3
ds37 = tri(37**3)
print(f"  37^3 = {37**3}: 2-columns = {[i for i,d in enumerate(ds37) if d==2]} "
      f"(predicted {{9}}: 3a+1=7 collides with 4a-1=7 carrying to col 8,9)")

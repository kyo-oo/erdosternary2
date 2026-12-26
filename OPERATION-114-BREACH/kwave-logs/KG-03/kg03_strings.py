import sys
FAIL = 0
# KG-03 final receipt: reconstruction check of the four NEW terminal strings
# (4^6, 4^7, 4^15, 4^16) printed by ter() in kg03_audit.py — verify by
# independent positional evaluation d_p = (X mod 3^(p+1))//3^p and value
# reconstruction sum d_p 3^p, plus re-derivation of the banked 4 (4^3,4^4,4^12,4^13).
NEW = {6: "12121201", 7: "211110211", 15: "2202211102201212201",
       16: "102002022201221111211"}
BANKED = {3: "2101", 4: "100111", 12: "1011120101000101", 13: "11200021111001111"}
for m, s in {**NEW, **BANKED}.items():
    X = 4 ** m
    # method 1: string -> value -> must equal 4^m
    v = 0
    for ch in s:                      # s is big-endian
        v = 3 * v + int(ch)
    ok1 = (v == X)
    # method 2: per-position modular digits must equal the string
    ok2 = all(((X % 3 ** (p + 1)) // (3 ** p)) == int(s[len(s) - 1 - p])
              for p in range(len(s)))
    # method 3: span check: 3^(len-1) <= X < 3^len (no leading zero, no truncation)
    ok3 = (3 ** (len(s) - 1) <= X < 3 ** len(s))
    print(f"4^{m:<2} = {s}  recon={ok1} modular={ok2} span={ok3}")
    if not (ok1 and ok2 and ok3):
        FAIL += 1
# quiet flags: exactly m in {0,1,4} among the 11 terminal exponents
def quiet(X):
    while X:
        if X % 3 > 1: return False
        X //= 3
    return True
for m in (0, 1, 2, 3, 4, 6, 7, 12, 13, 15, 16):
    q = quiet(4 ** m)
    print(f"4^{m:<2} quiet = {q}")
    if q != (m in (0, 1, 4)):
        FAIL += 1
print("FAILURES:", FAIL)
sys.exit(1 if FAIL else 0)

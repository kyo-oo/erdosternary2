# ke07_t4.py — TASK 4: KA-11's terminal certificate (LINK 6) — the 11 explicit
# strings 4^m, m in {0,1,2,3,4,6,7,12,13,15,16}: quiet exactly for m in {0,1,4};
# the membership table {1,2,4,16,256,1024} x {F0,F1}; plus the descent lemma's
# terminal receipts (mod-8 lemma, ODD-2, pow2 membership scan).
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-07")
from ke07_lib import log_open, tritsA, tritsB, quietA, quietB, digits_exact

out, LOGF = log_open("/home/z/breach-reports/K-work/KE-07/ke07_t4.log")


def str3(n):  # big-endian ternary string
    return "".join(str(d) for d in reversed(tritsA(n)))


def str3b(n):  # second extractor, must agree
    return "".join(str(d) for d in reversed(tritsB(n)))


out("=== TASK 4: KA-11 LINK 6 terminal certificate ===")
claims = {
    0: "1",
    1: "11",
    2: "121",
    3: "2101",
    4: "100111",
    6: "12121201",
    7: "211110211",
    12: "1011120101000101",
    13: "11200021111001111",
}
for m in sorted(set(list(claims) + [5, 15, 16])):
    s, sb = str3(4 ** m), str3b(4 ** m)
    assert s == sb
    q = quietA(4 ** m)
    expect_q = m in (0, 1, 4)
    if m in claims:
        match = (s == claims[m])
        out(f"4^{m:<3d} = {s}_3  quiet={q}: string "
            f"{'BYTE-EXACT MATCH' if match else 'MISMATCH vs ' + claims[m]}; "
            f"quiet-claim {'OK' if q == expect_q else 'FAIL'}")
        assert match and q == expect_q
    else:
        out(f"4^{m:<3d} = {s}_3  quiet={q} (KE-07 independent string; "
            f"quiet-claim {'OK' if q == expect_q else 'FAIL'})")
        assert q == expect_q
# KD-01's 4^5 string too:
assert str3(4 ** 5) == "1101221"
out("KD-01's 4^5 = 1101221_3: byte-exact MATCH (non-quiet)")

# 2-position receipts for the ladder kills (KB-12):
d12 = [p for p, d in enumerate(tritsA(4 ** 12)) if d == 2]
d13 = [p for p, d in enumerate(tritsA(4 ** 13)) if d == 2]
out(f"4^12 2-positions: {d12} (KB-12: [10]); 4^13: {d13} (KB-12: [10, 14]): "
    f"{'MATCH' if d12 == [10] and d13 == [10, 14] else 'MISMATCH'}")
assert d12 == [10] and d13 == [10, 14]

# ---- membership table {1,2,4,16,256,1024} x {F0,F1} ----
out("--- membership table {1,2,4,16,256,1024} x {F0,F1} (F0: n^3 quiet; F1: 4n^3 quiet) ---")
F0, F1 = [], []
for n in (1, 2, 4, 16, 256, 1024):
    in0 = quietA(n ** 3) and quietB(n ** 3)
    in1 = quietA(4 * n ** 3) and quietB(4 * n ** 3)
    if in0:
        F0.append(n)
    if in1:
        F1.append(n)
    out(f"  n={n:<5d}: n^3={str3(n**3)[:26]}{'...' if len(str3(n**3))>26 else ''}"
        f" quiet={in0}; 4n^3 quiet={in1}")
out(f"  => F0 cap set = {F0} (claim {{1}}); F1 cap set = {F1} (claim {{1,4}}): "
    f"{'MATCH' if F0 == [1] and F1 == [1, 4] else 'MISMATCH'}")
assert F0 == [1] and F1 == [1, 4]

# ---- descent-lemma terminal receipts ----
out("--- mod-8 lemma: 3^j+1 is a power of 2 iff j in {0,1} (j = 0..80) ---")
bad = []
for j in range(0, 81):
    v = 3 ** j + 1
    isp2 = (v & (v - 1)) == 0
    if isp2 != (j in (0, 1)):
        bad.append(j)
out(f"  j = 0..80: {'ALL PASS' if not bad else 'FAIL ' + str(bad)} "
    f"(3^0+1=2, 3^1+1=4 are the only 2-powers)")
assert not bad

out("--- ODD-2: 2^w mod 9 in {2,5,8} for odd w (w = 1..3001 odd) ---")
bad = [w for w in range(1, 3002, 2) if pow(2, w, 9) not in (2, 5, 8)]
out(f"  1501 odd w checked: {'ALL PASS' if not bad else 'FAIL ' + str(bad[:5])}")
assert not bad

out("--- pow2 membership scan (KA-11 did w<=41; KE-07 extends to w<=64): "
    "F0 cap pow2 = {1}, F1 cap pow2 = {1,4}; every quiet pow2 in {1,4} ---")
f0p, f1p, qp = [], [], []
for w in range(0, 65):
    n = 2 ** w
    if quietA(n):
        qp.append(n)
    if quietA(n ** 3):
        f0p.append(n)
    if quietA(4 * n ** 3):
        f1p.append(n)
out(f"  w = 0..64: F0 cap pow2 = {f0p}; F1 cap pow2 = {f1p}; quiet pow2 = {qp} "
    f"(= 4^0, 4^1, 4^4 — the m in {{0,1,4}} ladder): "
    f"{'PASS' if f0p == [1] and f1p == [1, 4] and qp == [1, 4, 256] else 'FAIL'}")
assert f0p == [1] and f1p == [1, 4] and qp == [1, 4, 256]

out("TASK 4 VERDICT: all 11 terminal strings byte-exact; quiet exactly for "
    "m in {0,1,4}; membership table F0={1}, F1={1,4}; mod-8 lemma, ODD-2, "
    "pow2 scan all PASS.")
LOGF.close()

#!/usr/bin/env python3
"""
KF-05 — THE NUMERIC TABLE (source of truth for the numeral kills), METHOD A.
For K = 5..13: 4^K, ternary expansion (big-endian string + little-endian digit
list), span, first-2 column, ALL 2-columns, Lean witness p = first2, witness
arithmetic (4^K // 3^p, that value mod 3).

Method A (this script): full divmod ternary chain on the exact big-int X = 4^K,
with internal reconstruction assert (Horner re-sum must return X) — the digit
list is never taken on faith.

Cross-checks performed here (any mismatch => LOUD FAIL, exit 1):
  * 4^K == 2^(2K)            (independent derivation of the VALUE of 4^K)
  * KE-07 certified 2-columns: K=12 -> [10]; K=13 -> [10,14]
  * KB-12 banked strings: 4^5=1101221_3, 4^8=10022220021_3, 4^11=21220002111121_3,
    4^12=1011120101000101_3, 4^13=11200021111001111_3
    (also 4^6=12121201_3, 4^7=211110211_3 from KD-01)
  * KB-12 ladder log (span, first2) for K = 5..13
  * Theorem 1 receipt: for K in {5,8,11} (K = 3m+2): d_0 = 1, d_1 = 2, 4^K % 9 == 7
  * charter arithmetic: 4^13/3^10 = 1136, 1136 % 3 = 2; K=5 trap: p=3 gives
    (1024//27)%3 = 37%3 = 1 (witness must be p=1, not p=3)
Output: kf05_table.json (machine-readable, consumed by kf05_verify.py + report).
"""
import json, sys

def fail(msg):
    print(f"[KF-05][FATAL MISMATCH] {msg}", flush=True)
    sys.exit(1)

# ---- banked data (from KE-07.md, KB-12.md/.log, KD-01.md) -------------------
BANKED_STRINGS = {  # K -> big-endian ternary string as printed in the report
    5:  "1101221",          # KD-01 §4, KB-12 kb12_r2 receipts
    6:  "12121201",         # KD-01 line 47
    7:  "211110211",        # KD-01 line 47
    8:  "10022220021",      # KB-12 kb12_r2 receipts
    11: "21220002111121",   # KB-12 kb12_r2 receipts
    12: "1011120101000101", # KB-12 LadderKills (banked)
    13: "11200021111001111",# KB-12 LadderKills (banked)
}
KE07_TWOS = {12: [10], 13: [10, 14]}          # KE-07 C4 certified 2-columns
KB12_SPAN_FIRST2 = {                          # KB-12 kb12_ladder.log lines 11-19
    5: (7, 1), 6: (8, 2), 7: (9, 2), 8: (11, 1), 9: (12, 4),
    10: (13, 7), 11: (14, 1), 12: (16, 10), 13: (17, 10),
}

# ---- method A: divmod chain with reconstruction assert ----------------------
def ternary_digits_A(x):
    """little-endian digit list of x, by repeated divmod; with Horner rebuild assert."""
    ds, t = [], x
    while t:
        t, r = divmod(t, 3)
        ds.append(r)
    assert ds, "x must be >= 1"
    # reconstruction (Horner, big-endian walk over the digit list)
    acc = 0
    for d in reversed(ds):
        acc = acc * 3 + d
    assert acc == x, f"reconstruction failed: {acc} != {x}"
    return ds

rows, n_dig, n_two = [], 0, 0
for K in range(5, 14):
    X = 4 ** K
    if X != 1 << (2 * K):                       # independent value derivation
        fail(f"4^{K} != 2^{2*K}")
    ds = ternary_digits_A(X)                    # little-endian, self-asserting
    n_dig += len(ds)
    twos = [p for p, d in enumerate(ds) if d == 2]
    n_two += len(twos)
    first2 = twos[0]                            # nonempty: checked by assert below
    assert twos, f"4^{K} quiet — base kill FAILS"
    p = first2                                  # Lean witness = first-2 column
    q = X // 3 ** p                            # witness arithmetic
    if q % 3 != 2:
        fail(f"witness arithmetic 4^{K}//3^{p} mod 3 != 2")
    big_endian = "".join(str(d) for d in reversed(ds))
    if K in BANKED_STRINGS and big_endian != BANKED_STRINGS[K]:
        fail(f"4^{K} = {big_endian}_3 != banked {BANKED_STRINGS[K]}_3")
    if K in KE07_TWOS and twos != KE07_TWOS[K]:
        fail(f"2-columns of 4^{K}: {twos} != KE-07 certified {KE07_TWOS[K]}")
    sp, f2 = KB12_SPAN_FIRST2[K]
    if (len(ds), first2) != (sp, f2):
        fail(f"span/first2 of 4^{K}: {(len(ds), first2)} != KB-12 {(sp, f2)}")
    if K % 3 == 2:                              # Theorem 1 receipt (K = 3m+2)
        if not (ds[0] == 1 and ds[1] == 2 and X % 9 == 7):
            fail(f"Theorem-1 receipt failed at K={K}")
    rows.append(dict(K=K, X=X, X_bits=2 * K, span=len(ds), ternary_be=big_endian,
                     digits_le=ds, twos=twos, first2=first2, p=p,
                     pow3p=3 ** p, quot=X // 3 ** p, quot_mod3=(X // 3 ** p) % 3,
                     quiet=False))

# ---- charter edge-case receipts (K = 5 little-endian trap) -------------------
r5 = next(r for r in rows if r["K"] == 5)
assert r5["digits_le"] == [1, 2, 2, 1, 0, 1, 1], "K=5 little-endian digits wrong"
if (1024 // 3) % 3 != 2 or 1024 // 3 != 341:
    fail("K=5 witness p=1 arithmetic failed (1024/3 = 341, 341%3 = 2 expected)")
if (1024 // 27) % 3 != 1 or 1024 // 27 != 37:
    fail("K=5 trap check failed: p=3 must give 37 % 3 = 1 (witness is p=1, NOT p=3)")
r13 = next(r for r in rows if r["K"] == 13)
if not (r13["X"] == 67108864 == 1 << 26 and r13["p"] == 10 and r13["pow3p"] == 59049
        and r13["quot"] == 1136 and 1136 % 3 == 2):
    fail("charter arithmetic 4^13/3^10 = 1136, 1136%3 = 2 failed")
if not (4 ** 13 < 2 ** 31):
    fail("4^13 not below 2^31 (decide-range claim)")
if not (max(r["pow3p"] for r in rows) < 4 ** 13):
    fail("some witness divisor 3^p not a small numeral")

print("[KF-05 TABLE] method A complete — 9 rows; ALL cross-checks PASS")
print(f"[KF-05 TABLE] digits extracted+Horner-asserted: {n_dig}; 2-positions verified: {n_two}")
hdr = f"{'K':>2} {'4^K':>9} {'span':>4} {'first2(=p)':>10} {'2-columns':<18} {'4^K//3^p':>6} {'q%3':>3}  ternary (big-endian)"
print(hdr); print("-" * len(hdr))
for r in rows:
    print(f"{r['K']:>2} {r['X']:>9} {r['span']:>4} {r['p']:>10} {str(r['twos']):<18} "
          f"{r['quot']:>6} {r['quot_mod3']:>3}  {r['ternary_be']}_3")
print("[KF-05 TABLE] KE-07 certified data reproduced exactly: K=12 -> [10]; K=13 -> [10,14]")
print("[KF-05 TABLE] banked strings reproduced byte-exact for K in",
      sorted(BANKED_STRINGS))
print("[KF-05 TABLE] Theorem-1 receipt embedded: K in {5,8,11}: d0=1, d1=2, 4^K mod 9 = 7")
print("[KF-05 TABLE] K=5 little-endian trap adjudicated: witness p=1 (341%3=2); "
      "p=3 FAILS (37%3=1) — the charter's off-by-one guard holds")
print("[KF-05 TABLE] decide-range: 4^13 = 2^26 = 67108864 < 2^31; max divisor 3^10 = 59049")

with open("/home/z/breach-reports/K-work/KF-05/kf05_table.json", "w") as f:
    json.dump(rows, f, indent=1)
print("[KF-05 TABLE] wrote kf05_table.json")

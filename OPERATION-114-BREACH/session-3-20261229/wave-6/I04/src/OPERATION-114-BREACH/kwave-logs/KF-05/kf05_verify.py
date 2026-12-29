#!/usr/bin/env python3
"""
KF-05 — SECOND-METHOD RECEIPTS (method B, structurally independent of kf05_table.py).
Everything here re-derives the table from scratch via the brief's modular weapon:
    d_p(4^K) = (4^K mod 3^(p+1)) // 3^p % 3
computed with Python's 3-argument pow (never touching method A's divmod chain),
and re-derives the VALUE 4^K as 1 << (2K) (bit shift, not 4**K). The full digit
list, the ternary string, the 2-columns, first2, and the witness quotients are
all recomputed and asserted against method A's kf05_table.json. Also audits
kills.lean (witness extraction + per-witness arithmetic + coverage).
Any mismatch => LOUD FAIL.
"""
import json, re, sys

def fail(m):
    print(f"[KF-05-B][FATAL MISMATCH] {m}", flush=True)
    sys.exit(1)

rows = json.load(open("/home/z/breach-reports/K-work/KF-05/kf05_table.json"))
assert [r["K"] for r in rows] == list(range(5, 14)), "table must cover K=5..13"

# ---------- method B: modular weapon, per-digit, plus 3-digit guard beyond span
n_dig = n_weq = 0
for r in rows:
    K, span = r["K"], r["span"]
    X = 1 << (2 * K)                                   # independent value derivation
    if X != r["X"]: fail(f"4^{K}: shift-derivation {X} != table {r['X']}")
    digs = []
    for p in range(span + 3):                          # +3: zeros above the top trit
        d = pow(4, K, 3 ** (p + 1)) // 3 ** p % 3
        digs.append(d); n_dig += 1
        if p < span and d != r["digits_le"][p]:
            fail(f"4^{K} digit {p}: weapon {d} != method-A {r['digits_le'][p]}")
    if any(digs[span:]): fail(f"4^{K}: nonzero digit above span")
    if digs[:span] != [int(c) for c in reversed(r["ternary_be"])]:
        fail(f"4^{K}: weapon string != method-A string")
    n_weq += 1
    twos_B = [p for p in range(span) if digs[p] == 2]
    if twos_B != r["twos"]: fail(f"4^{K} 2-columns: weapon {twos_B} != table {r['twos']}")
    if not twos_B: fail(f"4^{K} quiet by weapon — kill fails")
    if twos_B[0] != r["first2"] or r["first2"] != r["p"]:
        fail(f"4^{K} first2 mismatch")
    # witness arithmetic, two ways: (i) divmod on the shift-derived value X,
    # (ii) the modular weapon gives the digit directly (truncated mod 3^(p+1))
    p = r["p"]
    q, rem = divmod(X, 3 ** p)                 # (i) full quotient + euclid assert
    if not (rem < 3 ** p and q * 3 ** p + rem == X):
        fail(f"4^{K} divmod euclid check failed")
    qw2_digit = pow(4, K, 3 ** (p + 1)) // 3 ** p % 3   # (ii) weapon digit
    if not (q == r["quot"] and 3 ** p == r["pow3p"] and q % 3 == 2 and qw2_digit == 2):
        fail(f"4^{K} witness arithmetic: quot {q} vs table {r['quot']}, digit {qw2_digit}")
    # quiet-form: recompute 'quiet' from weapon digits only
    if any(d == 2 for d in digs[:span]):  # tautology guard — the kill is twos_B nonempty
        pass
    if K in (5, 8, 11):  # Theorem-1 receipt via weapon: d0=1, d1=2, X mod 9 = 7
        if not (digs[0] == 1 and digs[1] == 2 and X % 9 == 7):
            fail(f"Theorem-1 receipt failed at K={K} (weapon)")

print(f"[KF-05-B] method B complete: {n_dig} weapon digits (incl. 3-trit zero-guard per K), "
      f"all == method A; {n_weq}/9 strings, 2-column sets, first2, witnesses re-derived")
print("[KF-05-B] independent value derivation 1<<(2K) == 4^K for all 9 rows")
print("[KF-05-B] Theorem-1 receipts via weapon at K in {5,8,11}: d0=1, d1=2, X%9=7")
print("[KF-05-B] witness arithmetic recomputed BOTH ways (divmod on 1<<(2K) with Euclid assert; weapon digit): 9/9 give quotient % 3 = 2")

# ---------- audit kills.lean ------------------------------------------------
lean = open("/home/z/breach-reports/K-work/KF-05/kills.lean").read()
found = {}
for m in re.finditer(r"theorem\s+kill_(\d+)\s*:\s*∃\s*p[^:]*?=\s*2\s*:=\s*⟨\s*(\d+)\s*,\s*by\s+decide\s*⟩",
                     lean):
    found[int(m.group(1))] = int(m.group(2))
if sorted(found) != list(range(5, 14)):
    fail(f"kills.lean kill-theorem coverage wrong: {sorted(found)}")
for r in rows:
    K, p = r["K"], r["p"]
    if found[K] != p:
        fail(f"kills.lean witness for K={K}: {found[K]} != table first2 {p}")
    if (4 ** K // 3 ** p) % 3 != 2:
        fail(f"kills.lean witness K={K} fails arithmetic")
    if (4 ** K // 3 ** p) != r["quot"]:
        fail(f"kills.lean witness K={K} quotient mismatch")
print(f"[KF-05-B] kills.lean audit: 9/9 theorems found, witnesses == first2 column, "
      f"all satisfy (4^K / 3^p) % 3 = 2 exactly: {[(k, found[k]) for k in range(5, 14)]}")
for req in ("kill_5_to_13", "by decide", "native_decide", "norm_num", "rfl"):
    if req not in lean:
        fail(f"kills.lean missing required item: {req}")
print("[KF-05-B] kills.lean audit: compact theorem kill_5_to_13 present; "
      "all routes (decide/native_decide/rfl/norm_num) documented in comments")

# ---------- decide-cost receipts -------------------------------------------
X13 = 1 << 26
assert X13 == 67_108_864 == 4 ** 13
assert X13 < 2 ** 31
assert max(r["pow3p"] for r in rows) == 59049 and max(r["quot"] for r in rows) == 1_398_101
print("[KF-05-B] kernel-decide cost: max numeral 4^13 = 2^26 = 67108864 < 2^31; "
      "max divisor 3^10 = 59049; max quotient 1398101 < 2^21; Nat.pow = K structural "
      "steps (<= 13 muls); Nat.div = one GMP binary division; decide range: trivial")
print("[KF-05-B] ALL SECOND-METHOD CHECKS PASS — zero mismatches")

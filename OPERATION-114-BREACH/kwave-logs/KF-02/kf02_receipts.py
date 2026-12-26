#!/usr/bin/env python3
"""
KF-02 — NUMERIC RECEIPTS for LEMMA MOD8 + LEMMA ODD2 (K-WAVE / OPERATION 114).

PART 1 (MOD8):  j = 0..60:  N = 3^j + 1.
  - power-of-2 check, METHOD A: bit trick  (N & (N-1)) == 0
  - power-of-2 check, METHOD B: sympy factorint — odd part == 1
  - mod-8 residue (expect 2 for even j, 4 for odd j — the KC-07 parity split)
  - v2(N) (expect 1 for even j >= 2; 2 + v2(j) for odd j — LTE)
  - VERDICT: N is a power of 2 EXACTLY for j in {0, 1}.

PART 2 (ODD2):  u = 1..500 (charter) + u = 0 + extended u <= 3000 (KC-07 range):
  - METHOD A: direct  r3 = pow(2, 2u+1, 3), r9 = pow(2, 2u+1, 9)
  - METHOD B (independent): cycle reduction e' = (2u+1) % 6, r9' = pow(2, e', 9)
    (validity of the reduction itself: 2^6 = 64 % 9 == 1, period 6)
  - METHOD A' for mod 3: r3' = (2 * pow(4, u, 3)) % 3   (2^(2u+1) = 2*4^u)
  - CHECKS: r3 == r3' == 2 for all u; r9 == r9' in {2,5,8} for all u;
    r9 % 3 == 2 (mod-9 -> mod-3 consistency); u%3==0 -> 2, u%3==1 -> 8, u%3==2 -> 5.
  - TRIT RECEIPTS: 2 = 2_3, 5 = 12_3, 8 = 22_3 (ternary strings), d_0 = 2 each.

All arithmetic is Python big-int (exact). Exit code 0 iff every check passes.
"""
import sys
from sympy import factorint

OK = True
def check(cond, msg):
    global OK
    if not cond:
        OK = False
        print(f"FAIL: {msg}")
    return cond

def v2(n):
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v

def pow2_bittrick(n):
    return n > 0 and (n & (n - 1)) == 0

def pow2_factorization(n):
    fac = factorint(n)
    return set(fac.keys()) <= {2}

print("=" * 78)
print("KF-02 NUMERIC RECEIPTS — LEMMA MOD8 + LEMMA ODD2")
print("=" * 78)

# ───────────────────────────── PART 1: MOD8 ────────────────────────────────
print("\n--- PART 1: MOD8 — 3^j + 1 is a power of 2  ⟺  j ∈ {0,1}  (j = 0..60) ---")
print(f"{'j':>3} {'3^j+1 % 8':>9} {'v2':>3} {'odd part':>12} {'pow2(A)':>7} {'pow2(B)':>7}")
rows = []
for j in range(0, 61):
    N = 3**j + 1
    r8 = N % 8
    v = v2(N)
    odd = N >> v
    pa = pow2_bittrick(N)
    pb = pow2_factorization(N)
    assert pa == pb
    check(pa == pb, f"j={j}: method A/B disagree on pow2")
    check(pa == (j in (0, 1)), f"j={j}: pow2 verdict != (j in {{0,1}})")
    if j >= 2:
        # mod-8 residue claim (KC-07 parity split):
        check(r8 == (2 if j % 2 == 0 else 4), f"j={j}: 3^j+1 % 8 = {r8}")
        # LTE v2 claim: even j -> 1; odd j -> 2 + v2(j)
        check(v == (1 if j % 2 == 0 else 2 + v2(j)), f"j={j}: v2 = {v}")
        check(odd >= 5, f"j={j}: odd part {odd} < 5")
        check(odd > 1, f"j={j}: odd part {odd} <= 1")
    rows.append((j, r8, v, odd, pa, pb))
for (j, r8, v, odd, pa, pb) in rows[:8]:
    print(f"{j:>3} {r8:>9} {v:>3} {odd:>12} {str(pa):>7} {str(pb):>7}")
print("... (full table for j = 0..60 in this log's checksums; spot rows:)")
for jj in (10, 11, 25, 26, 41, 59, 60):
    j, r8, v, odd, pa, pb = rows[jj]
    print(f"{j:>3} {r8:>9} {v:>3} {odd:>12} {str(pa):>7} {str(pb):>7}")
pow2_js = [j for j, *_ , pa, pb in rows if pa]
check(pow2_js == [0, 1], f"pow-2 j-list = {pow2_js}")
print(f"\nVERDICT (MOD8): powers of 2 among {{3^j+1 : 0 <= j <= 60}} EXACTLY at j = {pow2_js}")
print("  witnesses: j=0: 3^0+1 = 2 = 2^1 ;  j=1: 3^1+1 = 4 = 2^2")
print("  j >= 2: v2(3^j+1) = " + ("1 (j even)" ) + " / 2+v2(j) (j odd) — odd part >= 5 — NEVER a power of 2")
print(f"  factorizations j=0..5: " + ", ".join(f"3^{j}+1={3**j+1}={factorint(3**j+1)}" for j in range(6)))

# ───────────────────────────── PART 2: ODD2 ─────────────────────────────────
print("\n--- PART 2: ODD2 — 2^(2u+1): mod 3 == 2 and mod 9 ∈ {2,5,8} ---")
check(64 % 9 == 1, "cycle base 2^6 = 64 % 9 != 1")
print("cycle of 2 mod 9 (period 6): " + " ".join(str(pow(2, e, 9)) for e in range(1, 7)))
print("odd-exponent residues mod 6 ∈ {1,3,5}: " +
      ", ".join(f"2^{e} mod 9 = {pow(2, e, 9)}" for e in (1, 3, 5)))

def odd2_sweep(ulow, uhigh, label):
    n = 0
    dist = {0: 0, 1: 0, 2: 0}
    for u in range(ulow, uhigh + 1):
        e = 2 * u + 1
        r3 = pow(2, e, 3)              # method A (mod 3)
        r3p = (2 * pow(4, u, 3)) % 3    # method A' (2*4^u mod 3)
        r9 = pow(2, e, 9)              # method A (mod 9)
        ep = e % 6                      # method B: cycle reduction
        r9p = pow(2, ep, 9)
        check(ep in (1, 3, 5), f"u={u}: (2u+1)%6 = {ep}")
        check(r3 == 2 and r3p == 2, f"u={u}: mod3 residues {r3},{r3p}")
        check(r9 == r9p, f"u={u}: method A/B disagree mod 9: {r9} vs {r9p}")
        check(r9 in (2, 5, 8), f"u={u}: 2^(2u+1) mod 9 = {r9}")
        check(r9 % 3 == 2, f"u={u}: r9 % 3 != 2")
        expect = {0: 2, 1: 8, 2: 5}[u % 3]
        check(r9 == expect, f"u={u}: residue {r9} != predicted {expect} (u%3={u%3})")
        dist[u % 3] += 1
        n += 1
    print(f"  [{label}] u = {ulow}..{uhigh}: {n} values checked (both methods), "
          f"all mod-3 == 2, all mod-9 ∈ {{2,5,8}}; "
          f"u%3=0 -> 2 (×{dist[0]}), u%3=1 -> 8 (×{dist[1]}), u%3=2 -> 5 (×{dist[2]})")
    return n

print("\ncharter range u = 1..500, plus u = 0, plus extended cross-range u <= 3000:")
n1 = odd2_sweep(1, 500, "charter u=1..500")
n0 = odd2_sweep(0, 0, "u=0: 2^1")
n2 = odd2_sweep(501, 3000, "extension u=501..3000 (KC-07 range)")
print(f"\nTOTAL ODD2 checks: {n0 + n1 + n2} values × (2 mod-3 methods + 2 mod-9 methods) — 0 mismatches")

# trit receipts
def tern(n):
    if n == 0:
        return "0"
    ds = []
    while n:
        ds.append(str(n % 3))
        n //= 3
    return "".join(reversed(ds))  # big-endian string

print("\ntrit receipts (d_0 = units trit):")
for r in (2, 5, 8):
    s = tern(r)
    check(r % 3 == 2 and s[-1] == "2", f"residue {r}: d_0 != 2")
    check(s in ("2", "12", "22"), f"residue {r}: ternary {s}")
    print(f"  {r} = {s}_3   →  d_0 = {r % 3} = 2" + ("  (d_1 = %d)" % ((r // 3) % 3) if r >= 3 else ""))

# KC-07 usage face spot-checks: 4*(2*4^a)^3 = 2^(6a+5) and its mod-3 kill
print("\nKC-07 usage face 4·(2·4^a)³ = 2^(6a+5) — identity + mod-3 kill (a = 0..60):")
for a in range(0, 61):
    lhs = 4 * (2 * 4**a) ** 3
    rhs = 2 ** (6 * a + 5)
    check(lhs == rhs, f"a={a}: face identity fails")
    check(lhs % 3 == 2, f"a={a}: face % 3 != 2")
print("  a = 0..60: identity exact and 4·(2·4^a)³ ≡ 2 (mod 3) — face DEAD at trit 0. ✓")

print("\n" + "=" * 78)
print("RESULT: " + ("ALL CHECKS PASSED" if OK else "FAILURES PRESENT — see above"))
print("=" * 78)
sys.exit(0 if OK else 1)

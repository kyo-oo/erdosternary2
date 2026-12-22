# P13 — PINS RECEIPT (Wave P quick seat: the socket-evidence close-out)

**Task.** Verify the SIX depth-1000 pins are the log-solutions ρ_1000(m), m ∈ {±1, ±5, ±7}; verify the firing rows at σ = 100/150/200.
**Engine.** `forge/p13_pins_check.py` → `forge/p13_output.txt` (exact big-int python, runtime 0.1 s; negative controls run separately, all pass).
**Pins source.** `GSTHypothesisKill.lean` on **origin/main @ faec38b** (blob `752aaa0`), byte-identical to the A06 working copy `/tmp/GSTHypothesisKill.lean` (sha256 `79f72402…`): literals `W1000`, `inv2W1000`, `pi1000Head{1,2,4,5,7,8}`; kernel receipts `W1000_receipt`, `inv2W1000_receipt`, `pi1000_receipts`.

## §1 — Six pins = log-solutions: **6/6 MATCH** (all checks green)

For every head a ∈ {1,2,4,5,7,8}, m = 2a−9 ∈ {−7,−5,−1,+1,+5,+7}:
- **π_a == ρ_1000(m)** — lock-tower inverse m·(2c_999)⁻¹ mod 3^1000 (cube-law lteCoeff tower, checked == direct (4^(3^s)−1)/3^(s+1) for s ≤ 8; c_999 == W1000 literal). ✓ 6/6
- **π_a == j_m** — the **u\*-stream solve j·u\* ≡ m/2 [MOD 3^1000]** per I05, with u\* = log(4)/3 computed to 1000 digits by the **independent 3-adic log series** Σ(−1)^(j+1)·3^(j−1)/j, which equals the lteCoeff-stabilized word (c_999 = c_1000 = c_1001 = c_1002 = c_1003 = W1000; low receipts u\* ≡ 7/16/664/664 mod 9/27/729/2187, matching A16/A13). ✓ 6/6
- Repo receipt 2·W1000·π_a + 9 ≡ 2a [MOD 3^1000] ✓ 6/6; K1000 = 9·inv2W1000, negK1000 = −9·inv2W1000 ✓.
- **Full ThinSolution lock at depth 1000**: 3^k ∣ 2π_a·c_(k−1) − m for every k = 1..1000 — 6000/6000. Hensel ρ_1000 ≡ ρ_k mod 3^k (k ≤ 12, +500). ✓
- Mirror π(9−a) + π(a) = 3^1000 (ρ(−m) = −ρ(m)) ✓ 6/6. Heads: π mod 3 = 2 for m ∈ {+1,+7,−5}; π mod 9 ∈ {4,7} for riders m ∈ {−1,−7}.
- **Negative controls**: π±1, π+3^500, π+3^999 all FAIL the lock; wrong j fails j·u\* ≡ m/2 — the checks are not vacuous.

## §2 — Firing rows at σ = 100/150/200: **18/18 law-exact** (first digit-2 row of 4^(3^σ·u))

Two independent engines per cell — (A) u-power 4^(3^σ·ρ(m)) mod 3^(row+4), (B) exact 3-adic exp series exp(3^(σ+1)·m/2) — **agree 18/18**.

| m | law | σ=100 | σ=150 | σ=200 |
|---|---|---:|---:|---:|
| +1, +7, −5 | σ+1 | 101 | 151 | 201 |
| +5 | σ+2 | 102 | 152 | 202 |
| −1, −7 | 3σ+2+σ%2 (σ even) | 302 | 452 | 602 |

Mechanism receipts: non-riders LTE one-line digit_(σ+1) = u·c_σ ≡ 2 (mod 3) — 9/9; m=+5 mod-27 u·c_σ ≡ 16 (m/2 ≡ 16, digit₁(16) = 2) — 3/3; riders edge digit 2 at the law row — 6/6. (m=−7 is on the uniform rider branch σ ≥ 3; σ = 0/1/2 exceptions {4,5,10} not in range here.)

## VERDICT
The six depth-1000 pins in `GSTHypothesisKill.lean` @ origin/main **are** the log-solutions ρ_1000(m) = m/(2·log 4/3) — confirmed three ways (lock tower, u\*-stream, kernel receipts) with the full k = 1..1000 pinning system; and the six firing-row laws hold exactly at σ = 100/150/200 on both engines. **Socket evidence closed out: GREEN.**

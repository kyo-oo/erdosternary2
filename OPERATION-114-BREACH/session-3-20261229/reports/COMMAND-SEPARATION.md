# COMMAND REPORT — SEPARATION OF ADMISSIBLE SCALES (Lean port of seat B01's Theorem S)

Seat: Command (GLM), Operation 114, session 3, 2026-12-29. Status: **PROVED and kernel-verified**
(Lean 4.33.0-rc2, prelude only, no imports).

File: `operation-114/lean-tree/separation.lean` (187 lines, 13 theorems). Compile: `lean separation.lean`
→ exit 0, 0 errors, 0 warnings; `separation.log` is the receipt. No `sorry`, `admit`, new axiom or
`native_decide`; `separation`, `separation_decomp`, `separation_count` depend on `propext, Quot.sound` only.

## What is proved (natural numbers only; no 3-adic content is needed)

`Adm K a s j` := `a + 3^s * j = K`, `s ≥ 1`, `j ≥ 1`, `4^a < 3^(s+1)`, `a = K % 3^s`, `3 ∤ j`
(seat B01's definition of an admissible scale).

1. `Adm.a_le_scale`, `Adm.a_lt_three_pow` — the anchor satisfies `a ≤ s < 3^s`.
2. `separation_decomp` (Theorem S (i)) — if `s < s'` are both admissible for `K` then
   `a' = a + 3^s * (j % 3^(s'−s))` and `j' = j / 3^(s'−s)`.
3. `separation_r` — the remainder `r = j % 3^(s'−s)` is positive and coprime to 3.
4. `separation_anchor` (Theorem S (ii)) — `3^s ≤ a'` and `4^(3^s) < 3^(s'+1)`.
5. **`separation`** (Theorem S (iii)) — `2s + 1 ≤ s'`: two admissible scales of one exponent are at least
   a factor two apart, so the linear window `[s+1, 2s+1]` of the smaller chart lies inside the anchor block
   `[0, s']` of the larger chart.
6. `separation_chain`, `separation_anchor_le_K`, `separation_count` (Theorem S (iv)) — for an increasing
   family `f` of admissible scales with the gaps of (iii): `2^n ≤ f n + 1`, `3^(f n) ≤ K`, hence
   `3^(2^n − 1) ≤ K`: a fixed exponent has at most `1 + log₂(log₃ K + 1)` admissible scales.

## Method

The proof of B01 §3.4 is reproduced with the logarithm eliminated: `4^(3^s) < 3^(s'+1)` gives
`3^(3^s) < 3^(s'+1)` (as `3 ≤ 4`), hence `3^s < s' + 1` by strict monotonicity of `n ↦ 3^n`, and
`2s + 1 ≤ 3^s` by induction. The decomposition (i) is the uniqueness of division with remainder:
both `a'` and `a + 3^s r` are below `3^s'`, so both equal `K % 3^s'`.

## Independent numeric check (Command, exact integers, straight from the definition)

All pairs of admissible scales of every `K ≤ 300000`: 12 528 pairs, 0 violations of `s' ≥ 2s + 1`,
minimum gap `s' − s = 2`, at most two admissible scales per exponent (consistent with B01 §4.3).

## What it does not do

It is a structural theorem about the charts used by Theorems I–II. It implies that the largest admissible
scale of an exponent carries all the information of the smaller ones on their windows; it does not decide
whether an integer exponent is quiet.

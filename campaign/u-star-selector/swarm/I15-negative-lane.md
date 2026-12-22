# I15 — THE ALL-INTEGER LANE (Z ∩ E): inverse receipts, the ν-mirror, and the reflection grammar

## THE IDEA
4 generates 1+3Z₃ at every scale (`pow4_generator_surj`; ord(4 mod 3^(p+1)) = 3^p), so the shadow predicate extends
from ℕ to all of Z for free: 4^(−m) is the *inverse receipt* of 4^m, and every digit of 4^(−m) is a plain Nat digit of a
POSITIVE power — digit3Inv m p := digit3 (4^(negExp m p)) p with negExp m p = 3^p − m%3^p. The 3-adic Cantor set
E = lim← survivorClasses(L) then has integer points of two tail types: eventually-0 tails (positives = THE WAR) and
eventually-2 tails (negatives = this lane). Hypothesis: **E ∩ Z = {0,1,4}**. Honest finding: the negative half is the
SAME war ν-reflected (ν: z ↦ −z maps the two candidate sets onto each other EXACTLY — the gate kills precisely one of
each ±m pair), and is NOT a bounded-depth kill (post-gate death depth δ grows 19→20→28→31 over m ≤ 10³→10⁶, mirroring
positive ρ⁺max = 33); but it surrenders four short window theorems (gate, anti-symmetry, shared-prefix, offset-1) that
the positive half inherits as a finite REFLECTION GRAMMAR on 4^m's own digits, and it hands the third-eye transducer T*
a second, warmer pumping duty (reject eventually-2 tails) on the SAME stabilized operator (Seam Law 6).

## WHY IT KILLS
1. **Nat definability (no Z₃ in Lean).** negExp_inverse_receipt: (4^(negExp m p) · 4^m) % 3^(p+1) = 1, a one-liner from
   the banked lteCoeff receipt 4^(3^p) = 1 + 3^(p+1)·λ_p, λ_p ≡ 1 mod 3. Bridge A transports: the class of −m mod 3^L
   is 3^L − (m mod 3^L), so `neg_class_survivor_transport` = Bridge A for negatives via `pow4_mod_window_class`.
2. **GATE (LTE kill, both signs).** For m = 3^a·t, 3∤t: 4^m ≡ 1 + t·λ_a·3^(a+1) (mod 3^(a+2)) binomially, so row a+1 of
   4^(±m) reads ±t·λ_a ≡ ±t (mod 3): t ≡ 2 kills the positive lane (digit 2 at row a+1 of 4^m), t ≡ 1 kills the negative
   lane (digit 2 at row a+1 of 4^(−m)). Hence every nonzero integer point of E has m/3^{v₃(m)} ≡ 1 (mod 3) — lowest
   nonzero ternary digit 1, signed — and cand₋ = ν(cand₊) exactly. Verified m < 3000 (all t≡1: ρ₋ = v₃(m)+1).
3. **ANTI-SYMMETRY (unit cancellation by inverse receipt).** If 4^m and 4^(−m) are both clean: writing 4^m = 1+3^j·y,
   the receipt (1+3^j·y)(1+3^j·y′) ≡ 1 (mod 3^{j+2}) forces y + y′ ≡ 0 (mod 3); both clean ⟹ y ≡ 0 (mod 3) (since
   −{0,1} ∩ {0,1} = {0}) ⟹ 4^m ≡ 1 (mod 3^{j+1}); induction on j ⟹ 4^m = 1 ⟹ m = 0. Six lines, pure window arithmetic
   on `digit3_shift`. E ∩ Z is asymmetric: no m ≥ 1 with both halves clean. (Numerics: only ρ⁺ = ∞ points 1, 4 exist
   below 10⁶ and both die negatively at ROW 1 via the gate.)
4. **OFFSET-1 REFLECTION (symmetry breaking).** 4^(m−3^L) = 4^m·(1+3^{L+1}λ_L)^(−1) ≡ 4^m − 3^{L+1} (mod 3^{L+2}), so
   digit_{L+1}(4^(−(3^L−m))) = digit_{L+1}(4^m) − 1 (mod 3), while rows 0..L are IDENTICAL (shared-prefix transport).
   Verified m ≤ 60, L ≤ 12. Consequences: ρ₋(3^L−1) = L+1 for ALL L (checked L ≤ 16) — the mirrors of shadow 1 die at
   offset exactly 1; mirrors of 4 die at L+1 except where 256 carries digit 1 (row 5), and that single digit-1 row
   spawns n = 77 with ρ₋ = 14 (δ = 13): **each digit-1 row of 4^m forces its scale-L mirror to survive row L+1 and die
   by a certificate reading 4^m's digits in (L, D_L]**. A shadow m ≥ 5 (with ~0.63·m ternary digit-1 rows) thus
   spawns the mirror family {3^L − m}_{L ≤ 1.26m}, each carrying m's full clean prefix — the negative classification
   (negative_lane_empty) converts this family into a FINITE explicit constraint grammar on the digit word of 4^m.
5. **CROWN.** all_integer_lane_classification: (∀m≥5 dirty positive) ∧ (negative_lane_empty) ⟺ intShadowed z ↔
   z ∈ {0,1,4}. The positive restriction is exactly `THE_REMAINING_CONTENT`'s premise; the negative half is free
   standing. T* route: one finite transducer, two pumping lemmas (eventually-2 = warm-up, eventually-0 = the war),
   both under Seam Law 6 stabilization — the all-integer lane is the natural habitat of the third-eye seed.

## NEW LEAN STATEMENTS (GSTAllIntegerLane.lean — statements only)
```lean
def negExp (m p : Nat) : Nat := if m % 3 ^ p = 0 then 0 else 3 ^ p - m % 3 ^ p
def digit3Inv (m p : Nat) : Nat := digit3 (4 ^ negExp m p) p
def NegShadowed (m : Nat) : Prop := ∀ p, digit3Inv m p ≠ 2
def intShadowed : Int → Prop
  | Int.ofNat m => EternallyShadowed m | Int.negSucc m => NegShadowed (m + 1)

theorem negExp_inverse_receipt (m p : Nat) (hm : 0 < m % 3 ^ p) :
    (4 ^ negExp m p * 4 ^ m) % 3 ^ (p + 1) = 1
theorem neg_class_survivor_transport (m L : Nat) (hm : 0 < m % 3 ^ L) :
    (∀ p < L + 1, digit3Inv m p ≠ 2) ↔ (3 ^ L - m % 3 ^ L) ∈ survivorClasses L
theorem inverse_receipt_triviality (m : Nat)                       -- ★ THE ANTI-SYMMETRY THEOREM
    (hpos : ∀ p, digit3 (4 ^ m) p ≠ 2) (hneg : NegShadowed m) : m = 0
theorem negative_lane_gate (a t : Nat) (ht : t % 3 = 1) :
    digit3Inv (3 ^ a * t) (a + 1) = 2
theorem lane_gates_antisymmetric (m : Nat) (hm : m ≠ 0) :
    (EternallyShadowed m → ∃ a t, m = 3 ^ a * t ∧ t % 3 = 1) ∧
    (NegShadowed m → ∃ a t, m = 3 ^ a * t ∧ t % 3 = 2)
theorem shadow_mirror_prefix (m L : Nat) (hLt : m < 3 ^ L) :
    ∀ p ≤ L, digit3Inv (3 ^ L - m) p = digit3 (4 ^ m) p
theorem offset_one_reflection (m L : Nat) (hLt : m < 3 ^ L) :
    digit3Inv (3 ^ L - m) (L + 1) = (digit3 (4 ^ m) (L + 1) + 2) % 3
theorem reflection_grammar (m : Nat) (hsh : EternallyShadowed m) (L : Nat) (hLt : m < 3 ^ L) :
    (digit3 (4 ^ m) (L + 1) = 0 → digit3Inv (3 ^ L - m) (L + 1) = 2) ∧
    (digit3 (4 ^ m) (L + 1) = 1 → ∀ p ≤ L + 1, digit3Inv (3 ^ L - m) p ≠ 2)
theorem negative_lane_empty : ∀ m ≥ 1, ∃ p, digit3Inv m p = 2        -- TARGET (eventually-2 rejection)
theorem all_integer_lane_classification
    (hpos : ∀ m ≥ 5, ∃ p, digit3 (4 ^ m) p = 2) (hneg : negative_lane_empty) :
    ∀ z : Int, intShadowed z ↔ z = 0 ∨ z = 1 ∨ z = 4
```

## BANKED LAWS USED
- `pow4_generator_surj` + lteCoeff receipt (GSTShadowGap.lean:119): order/lift of 4, λ_p ≡ 1 mod 3 → negExp_inverse_receipt, negative_lane_gate, offset_one_reflection.
- `pow4_mod_window_class` (GSTShadowGap.lean:105) + `digit3_mod_window` (:80): neg_class_survivor_transport, shadow_mirror_prefix (Bridge A both signs).
- `digit3_shift` (GSTShadowGap.lean:65): digit transfer in the anti-symmetry induction.
- `survivorClasses_complete`/`survivorClasses_clean` (GSTShadowSeparationAttack.lean:506/518): class membership oracle.
- `EternallyShadowed`, `eternally_shadowed_iff_no_digit_two`, `THE_REMAINING_CONTENT` (GSTShadowGapReceipt.lean:105/108/122): crown wiring.
- Seam Law 6 (SEAM_DISSECTION.md): s-independent zone algebra = the shared stabilized operator for both tail families.

## REFUTATION SELF-AUDIT (7 graves)
1. Fixed-width windows: NO — every claim is a per-scale window law feeding an unbounded induction (anti-symmetry is ∀j); the numerics themselves DECLARE tables insufficient (δ unbounded: 19@10³→31@10⁶).
2. Copied-roof cut from the guard alone: NO — no descent/cut is claimed; negative classification is honestly parked as a transducer duty.
3. Signed/centered exponents or quotients of quiet powers (64 = 2101₃): SURVIVES — the counterexample has a DIRTY denominator (16 = 121₃), while inverse_receipt_triviality requires BOTH sides clean (then u = 1, no counterexample possible); offset-1 flips only mirror pairs m − 3^L (4^2 is not of this form). The flip 0↦2 is the proof engine, never a quietness claim.
4. Bounded navigation lift tables: NO — no bounded table is claimed to close anything; this lane explicitly certifies its depths grow without bound.
5. Survivor families / telescopes ALONE: NO — the deliverable is exclusion theorems + a grammar; exits are assigned to T* pumping, stated as remaining content.
6. Assumed conclusion renamed: NO — negative_lane_empty is the TARGET; inheritance is a stated implication with explicit premises (hpos, hneg).
7. Dust/no-Cantorian wrappers: NO — pure digit-level Nat arithmetic; no dust conditionals anywhere.

## NUMERIC RECEIPTS (python 3-method cross-checked: pow-inverse ∥ extended-Euclid ∥ Hensel lift; negExp-rep method also agrees m ≤ 50)
- 1/4 ∈ Z₃: 7 = 21₃, digit 2 at row 1 (banked point confirmed). Table m=1..50 of ρ₋(m) = first digit-2 row of 4^(−m):
  1:1 2:2 3:2 4:1 5:3 **6:11** 7:1 8:3 9:3 10:1 11:2 12:2 13:1 14:4 15:4 16:1 17:4 18:5 19:1 20:2 21:2 22:1 23:4
  24:3 25:1 26:4 27:4 28:1 29:2 30:2 31:1 32:3 **33:8** 34:1 35:3 36:3 37:1 38:2 39:2 40:1 41:5 **42:9** 43:1 44:6
  45:6 46:1 47:2 48:2 49:1 50:6. Gate exact: every t≡1 gives ρ₋ = v₃(m)+1 (m < 3000). ρ₊(m): 1,4 clean; 2,3,5,6,7 dirty (≤ 8 exact ✓).
- Mirror law: ρ₋(3^L−1) = L+1 for L = 1..16; ρ₋(3^L−4) = L+1 for L ∈ {2,3,5..10}; L=4 exception (digit₅(256)=1) → ρ₋(77) = 14 (δ=13).
- No negative shadow: 0 survivors among m ≤ 10⁶ at window 36. Deep negative near-shadows: 6(11), 33(8), 42(9), 77(14), 57392(28), 706847(32).
- Depth parity with the positive war: max ρ⁺ (5 ≤ m ≤ 10⁶, window 36) = 33 (m = 794820); one positive 36-row survivor 124984 (t = 1 mod 3). Max δ: 19@10³, 20@10⁴, 28@10⁵, 31@10⁶ — the ν-mirror has the same climb profile.

## WHAT REMAINS
1. Minor: Lean proofs of the six short theorems — window arithmetic + `digit3_shift` induction + lteCoeff receipt; each ≤ ~40 lines, no new mathematics.
2. Minor: extend receipts (mirror table to L ≤ 30; δ-holder census as decidable scans; the 10⁶ sweep is 10 s of python).
3. THE remaining content (unchanged shape, honestly): T* as a finite object + TWO pumping lemmas — eventually-2 tail rejection (= negative_lane_empty, the ν-mirrored warm-up: candidate set cand₋ = ν(cand₊), same stabilized operator) and eventually-0 tail rejection above {0,1,4} (the war). The reflection grammar then restates the positive lemma as grammar-emptiness on 4^m's own digit word — the symmetry breaking the BRIEF asked this lane to find.

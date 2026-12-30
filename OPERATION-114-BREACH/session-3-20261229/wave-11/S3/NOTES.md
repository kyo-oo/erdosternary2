# S3 notes — exact ingredient statements copied from ErdosTernary2.lean (clone, 18527 lines)

Conventions: Nav s b := gstNavigationConstant s b.

## Definitions
- L255   `def c : Nat → Nat := fun j => match j with | 0 => 7 | 1 => 7 | j+2 => c (j+1) + 3^(j+2) * (c (j+1))^2 + 3^(2*(j+1)+1) * (c (j+1))^3`
- L371   `theorem lte_identity (j : Nat) (hj : 1 ≤ j) : 4^(3^j) = 1 + 3^(j+1) * c j`
- L424   `theorem c_mod9 (j : Nat) (hj : 1 ≤ j) : c j % 9 = 7`
- L435   `theorem c_mod3 (j : Nat) (hj : 1 ≤ j) : c j % 3 = 1`
- L3061  `theorem c_mod81_stable (k : Nat) (hk3 : 3 ≤ k) : c k % 81 = 16`
- L4759  `inductive GSTSpace where | gstPlus | altMinus | null` (deriving DecidableEq, Repr)
- L4766  `def gstCarry (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p`
- L4769  `def gstDigit (R p : Nat) : Nat := R / 3^p % 3`
- L4778  `def gstSpaceAt (R p : Nat) : GSTSpace := if gstCarry R p = 0 then .null else if gstCarry R p = 3 then .gstPlus else .altMinus`
- L4845  `@[simp] theorem gstSpaceAt_of_carry_zero (R p : Nat) (h : gstCarry R p = 0) : gstSpaceAt R p = .null`
- L4853  `theorem gstSpaceAt_of_carry_one_or_two (R p : Nat) (h : gstCarry R p = 1 ∨ gstCarry R p = 2) : gstSpaceAt R p = .altMinus`
- L4896  `theorem gstDigit_mul_three_shift (R j : Nat) : gstDigit (3 * R) (j + 1) = gstDigit R j`
- L4904  `theorem gstCarry_mul_three_shift (R j : Nat) : gstCarry (3 * R) (j + 1) = gstCarry R j`
- L4912  `theorem gstSpace_mul_three_shift (R j : Nat) : gstSpaceAt (3 * R) (j + 1) = gstSpaceAt R j`
- L5102  `def gstNavigationConstant (s b : Nat) : Nat := 4^(3^s * b) / 3^(s+1)`
- L5108  `def GSTNavigationWitness (R : Nat) : Prop := ∃ j, gstDigit R j = 2 ∧ (gstSpaceAt R j = .gstPlus ∨ gstSpaceAt R j = .null)`
- L5155  `theorem gstNavigationWitness_of_digit_carry_zero (R j : Nat) (hd : gstDigit R j = 2) (hC : gstCarry R j = 0) : GSTNavigationWitness R`
- L5146  `theorem gstNavigationWitness_mul_three (R : Nat) (h : GSTNavigationWitness R) : GSTNavigationWitness (3 * R)`
- L5203  `@[simp] theorem gstNavigationConstant_mod3 (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) : gstNavigationConstant s b % 3 = b % 3`
- L5209  `theorem gst_navigation_constant_b2_witness (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 = 2) : GSTNavigationWitness (gstNavigationConstant s b)`
- L5220  `theorem gst_navigation_decomposition (s b : Nat) (hs : 1 ≤ s) : 4^(3^s * b) = 1 + 3^(s+1) * gstNavigationConstant s b`
- L5815  `theorem gst_navigation_constant_mul3 (s m : Nat) (hs : 1 ≤ s) : gstNavigationConstant s (3*m) = 3 * gstNavigationConstant (s+1) m`
- L5839  `theorem gst_navigation_constant_mul3_witness (s m : Nat) (hs : 1 ≤ s) (h : GSTNavigationWitness (gstNavigationConstant (s + 1) m)) : GSTNavigationWitness (gstNavigationConstant s (3 * m))`
- L5845  `theorem gstNavigationConstant_one (s : Nat) (hs : 1 ≤ s) : gstNavigationConstant s 1 = c s`
- L5880  `theorem gst_navigation_constant_one_witness_all (s : Nat) (hs : 2 ≤ s) : GSTNavigationWitness (gstNavigationConstant s 1)`
- L8861  `def GSTCanonicalOriginEnergyS (Q : Nat → Nat → Nat) : Prop := ∀ t n, 1 ≤ t → 4^(3^t*n) = 1 + 3^(t+1) * Q t n`
- L8919  `theorem gst_canonical_prefix_recurrenceS (Q) (hQ : GSTCanonicalOriginEnergyS Q) (t a q m : Nat) (ht : 1 ≤ t) : Q t (a + 3^q*m) = Q t a + 3^q * 4^(3^t*a) * Q (t+q) m`
- L8973  `theorem gst_canonical_prefix_residueS (Q) (hQ : GSTCanonicalOriginEnergyS Q) (t n q : Nat) (ht : 1 ≤ t) : Q t n % 3^q = Q t (n % 3^q) % 3^q`
- L8991  `def gstCarryS (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p`   (definitional copy of gstCarry)
- L8993  `def gstDigitS (R p : Nat) : Nat := R / 3^p % 3`              (definitional copy of gstDigit)
- L10354 `theorem gst_navigation_constant_origin_energyS : GSTCanonicalOriginEnergyS gstNavigationConstant`
- L10360 `def gstCanonicalPrefixOffsetS (t : Nat) : Nat := c t / 3`
- L10363 `theorem gst_navigation_constant_unit_prefixS (t : Nat) (ht : 1 ≤ t) : gstNavigationConstant t 1 = 1 + 3 * gstCanonicalPrefixOffsetS t`
- L10373 `theorem gst_canonical_prefix_offset_mod3S (t : Nat) (ht : 1 ≤ t) : gstCanonicalPrefixOffsetS t % 3 = 2`
- L10694 `theorem gst_canonical_block_unit_mod9S (Q) (hQ : GSTCanonicalOriginEnergyS Q) (t : Nat) (ht : 2 ≤ t) : 4^(3^t) % 9 = 1`
- L10710 `theorem gst_canonical_block_unit_mod3S (Q) (hQ : GSTCanonicalOriginEnergyS Q) (t : Nat) (ht : 1 ≤ t) : 4^(3^t) % 3 = 1`
- L10789 `theorem gst_canonical_mod27_13_residueS (Q) (hQ : GSTCanonicalOriginEnergyS Q) (s b : Nat) (hs : 2 ≤ s) (hb13 : b % 27 = 13) (hQ1_27 : Q s 1 % 27 = 16) (hQnext1_9 : Q (s+1) 1 % 9 = 7) (hQnext2_3 : Q (s+2) 1 % 3 = 1) : Q s b % 27 = 19`
- L10805 `theorem gst_residue19_is_null_gate2S (R : Nat) (hR : R % 27 = 19) : gstDigitS R 2 = 2 ∧ gstCarryS R 2 = 0`
- L10838 `theorem gst_navigation_constant_four_mod27S (s : Nat) (hs : 2 ≤ s) : gstNavigationConstant s 4 % 27 = 10`
- L10855 `theorem gst_navigation_prefix_four_next_one_mod27S (s u : Nat) (hs : 2 ≤ s) (hu : 1 ≤ u) (hu1 : u % 3 = 1) : gstNavigationConstant s (4 + 9*u) % 27 = 19`
- L11017 `theorem gst_navigation_constant_mod3_allS (s m : Nat) (hs : 1 ≤ s) : gstNavigationConstant s m % 3 = m % 3`
- L3880  `theorem gst_duality (R : Nat) (hR_mod3 : R % 3 = 1) (hR_has : hasTernaryTwo R = true) (h_creation : ∃ p : Nat, 1 ≤ p ∧ R / 3^p % 3 = 2 ∧ ((4 * (R % 3^p)) / 3^p % 3 = 0 ∨ ((4 * (R % 3^p)) / 3^p % 3 = 1 ∧ R / 3^(p+1) % 3 = 2))) : hasTernaryTwo (4 * R) = true`
- L13005 `def gstCellMassV2S (C d : Nat) : Nat := C + 4*d`; L13007 `def gstCellOutputV2S (C d : Nat) : Nat := (C + 4*d) % 3`
- L13042 `theorem gst_cell_destroy_iff_massV2S (C d : Nat) (hC : C < 4) (hd : d < 3) : (d = 2 ∧ gstCellOutputV2S C d ≠ 2) ↔ (gstCellMassV2S C d = 9 ∨ gstCellMassV2S C d = 10)`

## Core Nat lemmas attested in the monolith (usage form copied)
- L5225 `Nat.pow_le_pow_of_le (by decide) (by omega) : 3^2 ≤ 3^(s+1)`; L5227 `lt_of_lt_of_le (by decide : 1 < 3^2) hden_ge`
- L5607 `rw [Nat.add_mul_div_left c0 X hkpos]`  -- signature (a c : Nat) {b} (h : 0 < b) : (a + b*c)/b = a/b + c
- L5201 `Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 4 < 3^2) hden_ge)`; L10488-10491 `Nat.mod_eq_zero_of_dvd` + `Nat.pow_dvd_pow 3 (by omega)` after `rw [show (81:Nat) = 3^4 by decide]`
- L5234 `rw [Nat.pow_mul, Nat.pow_mod, ...]`; L596 `Nat.add_mod, Nat.mul_mod_right`; L897 `Nat.pow_two`; `Nat.one_pow` L5236; `Nat.mul_left_comm` (2 uses)
- L10845 `Nat.mod_mod_of_dvd (gstNavigationConstant s 4) (by decide : 27 ∣ 243)`

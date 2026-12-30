-- TEST DEVICE ONLY (seat R3 harness).  Never part of the law file.
-- Verbatim copies of the definitions the law file's proofs unfold, taken from
-- erdos-clone/ErdosTernary2.lean (line numbers in comments), followed by `axiom`
-- stand-ins carrying the EXACT statements of the ingredient theorems.

-- L4757-L4763
inductive GSTSpace where
  | gstPlus
  | altMinus
  | null
  deriving DecidableEq, Repr

-- L255-L259
def c : Nat → Nat := fun j =>
  match j with
  | 0 => 7
  | 1 => 7
  | j+2 => c (j+1) + 3^(j+2) * (c (j+1))^2 + 3^(2*(j+1)+1) * (c (j+1))^3

-- L4766, L4769, L4778
def gstCarry (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p
def gstDigit (R p : Nat) : Nat := R / 3^p % 3
def gstSpaceAt (R p : Nat) : GSTSpace :=
  if gstCarry R p = 0 then .null
  else if gstCarry R p = 3 then .gstPlus
  else .altMinus

-- L5102, L5108
def gstNavigationConstant (s b : Nat) : Nat :=
  4^(3^s * b) / 3^(s+1)

def GSTNavigationWitness (R : Nat) : Prop :=
  ∃ j, gstDigit R j = 2 ∧
    (gstSpaceAt R j = .gstPlus ∨ gstSpaceAt R j = .null)

-- L8991, L8993, L8861
def gstCarryS (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p
def gstDigitS (R p : Nat) : Nat := R / 3^p % 3

def GSTCanonicalOriginEnergyS (Q : Nat → Nat → Nat) : Prop :=
  ∀ t n, 1 ≤ t →
    4^(3^t*n) = 1 + 3^(t+1) * Q t n

-- L10360
def gstCanonicalPrefixOffsetS (t : Nat) : Nat := c t / 3

-- Ingredient theorems as stand-ins (exact statements).
axiom gstSpaceAt_of_carry_zero (R p : Nat)
    (h : gstCarry R p = 0) : gstSpaceAt R p = .null
axiom gstSpaceAt_of_carry_three (R p : Nat)
    (h : gstCarry R p = 3) : gstSpaceAt R p = .gstPlus
axiom gstSpaceAt_of_carry_one_or_two (R p : Nat)
    (h : gstCarry R p = 1 ∨ gstCarry R p = 2) :
    gstSpaceAt R p = .altMinus
axiom gstNavigationWitness_of_digit_carry_zero (R j : Nat)
    (hd : gstDigit R j = 2) (hC : gstCarry R j = 0) :
    GSTNavigationWitness R
axiom lte_identity (j : Nat) (hj : 1 ≤ j) :
    4^(3^j) = 1 + 3^(j+1) * c j
axiom c_mod9 (j : Nat) (hj : 1 ≤ j) : c j % 9 = 7
axiom c_mod3 (j : Nat) (hj : 1 ≤ j) : c j % 3 = 1
axiom c_mod81_stable (k : Nat) (hk3 : 3 ≤ k) : c k % 81 = 16
axiom gstDigit_mul_three_shift (R j : Nat) :
    gstDigit (3 * R) (j + 1) = gstDigit R j
axiom gstSpace_mul_three_shift (R j : Nat) :
    gstSpaceAt (3 * R) (j + 1) = gstSpaceAt R j
axiom gst_navigation_constant_mul3 (s m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (3*m) = 3 * gstNavigationConstant (s+1) m
axiom gst_navigation_constant_mul3_witness (s m : Nat) (hs : 1 ≤ s)
    (h : GSTNavigationWitness (gstNavigationConstant (s + 1) m)) :
    GSTNavigationWitness (gstNavigationConstant s (3 * m))
axiom gstNavigationConstant_one (s : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s 1 = c s
axiom gst_navigation_constant_one_witness_all (s : Nat) (hs : 2 ≤ s) :
    GSTNavigationWitness (gstNavigationConstant s 1)
axiom gst_navigation_constant_unit_prefixS
    (t : Nat) (ht : 1 ≤ t) :
    gstNavigationConstant t 1 = 1 + 3 * gstCanonicalPrefixOffsetS t
axiom gst_canonical_prefix_offset_mod3S
    (t : Nat) (ht : 1 ≤ t) :
    gstCanonicalPrefixOffsetS t % 3 = 2
axiom gst_canonical_prefix_recurrenceS
    (Q : Nat → Nat → Nat)
    (hQ : GSTCanonicalOriginEnergyS Q)
    (t a q m : Nat) (ht : 1 ≤ t) :
    Q t (a + 3^q*m) =
      Q t a + 3^q * 4^(3^t*a) * Q (t+q) m
axiom gst_canonical_prefix_residueS
    (Q : Nat → Nat → Nat)
    (hQ : GSTCanonicalOriginEnergyS Q)
    (t n q : Nat) (ht : 1 ≤ t) :
    Q t n % 3^q = Q t (n % 3^q) % 3^q
axiom gst_navigation_constant_origin_energyS :
    GSTCanonicalOriginEnergyS gstNavigationConstant
axiom gst_canonical_block_unit_mod9S
    (Q : Nat → Nat → Nat)
    (hQ : GSTCanonicalOriginEnergyS Q)
    (t : Nat) (ht : 2 ≤ t) :
    4^(3^t) % 9 = 1
axiom gst_canonical_block_unit_mod3S
    (Q : Nat → Nat → Nat)
    (hQ : GSTCanonicalOriginEnergyS Q)
    (t : Nat) (ht : 1 ≤ t) :
    4^(3^t) % 3 = 1
axiom gst_canonical_mod27_13_residueS
    (Q : Nat → Nat → Nat)
    (hQ : GSTCanonicalOriginEnergyS Q)
    (s b : Nat) (hs : 2 ≤ s)
    (hb13 : b % 27 = 13)
    (hQ1_27 : Q s 1 % 27 = 16)
    (hQnext1_9 : Q (s+1) 1 % 9 = 7)
    (hQnext2_3 : Q (s+2) 1 % 3 = 1) :
    Q s b % 27 = 19
axiom gst_residue19_is_null_gate2S
    (R : Nat) (hR : R % 27 = 19) :
    gstDigitS R 2 = 2 ∧ gstCarryS R 2 = 0
axiom gst_navigation_constant_four_mod27S
    (s : Nat) (hs : 2 ≤ s) :
    gstNavigationConstant s 4 % 27 = 10
axiom gst_navigation_constant_mod3_allS
    (s m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s m % 3 = m % 3

-- `lt_of_lt_of_le` exists on the compile lane (through the monolith's Mathlib import; the lane
-- log shows no error at its three uses) but not in bare Lean 4.33 core, which has
-- `Nat.lt_of_lt_of_le` with this statement.  Stand-in for the lane name only.
axiom lt_of_lt_of_le {a b c : Nat} (h₁ : a < b) (h₂ : b ≤ c) : a < c

-- ==== law file body appended below (from its line 10, i.e. without `import`) ====

/-! ### 1. Cell arithmetic of the residues (omega on the definitions L4766 / L4769 / L4778) -/

/-- `R ≡ 63 (mod 81)`: position 3 is a digit two with carry one, i.e. an ALT- vertex. -/
theorem op114_s3_residue63_cells (R : Nat) (hR : R % 81 = 63) :
    gstDigit R 3 = 2 ∧ gstCarry R 3 = 1 ∧ gstSpaceAt R 3 = GSTSpace.altMinus := by
  have h27 : (3 : Nat) ^ 3 = 27 := by decide
  have hd : gstDigit R 3 = 2 := by
    show R / 3 ^ 3 % 3 = 2
    rw [h27]
    omega
  have hc : gstCarry R 3 = 1 := by
    show 4 * (R % 3 ^ 3) / 3 ^ 3 = 1
    rw [h27]
    omega
  exact ⟨hd, hc, gstSpaceAt_of_carry_one_or_two R 3 (Or.inl hc)⟩

/-- `R ≡ 18, 19 or 20 (mod 27)`: position 2 is a digit two with carry zero: a NULL Happy Gate. -/
theorem op114_s3_residue_null2_cells (R : Nat) (hR : R % 27 = 18 ∨ R % 27 = 19 ∨ R % 27 = 20) :
    gstDigit R 2 = 2 ∧ gstCarry R 2 = 0 ∧ GSTNavigationWitness R := by
  have h9 : (3 : Nat) ^ 2 = 9 := by decide
  have hd : gstDigit R 2 = 2 := by
    show R / 3 ^ 2 % 3 = 2
    rw [h9]
    omega
  have hc : gstCarry R 2 = 0 := by
    show 4 * (R % 3 ^ 2) / 3 ^ 2 = 0
    rw [h9]
    omega
  exact ⟨hd, hc, gstNavigationWitness_of_digit_carry_zero R 2 hd hc⟩

/-- `R ≡ 21 or 22 (mod 27)`: position 2 is a digit two with carry one: ALT-, no gate there. -/
theorem op114_s3_residue_carry1_cells (R : Nat) (hR : R % 27 = 21 ∨ R % 27 = 22) :
    gstDigit R 2 = 2 ∧ gstCarry R 2 = 1 ∧ gstSpaceAt R 2 = GSTSpace.altMinus := by
  have h9 : (3 : Nat) ^ 2 = 9 := by decide
  have hd : gstDigit R 2 = 2 := by
    show R / 3 ^ 2 % 3 = 2
    rw [h9]
    omega
  have hc : gstCarry R 2 = 1 := by
    show 4 * (R % 3 ^ 2) / 3 ^ 2 = 1
    rw [h9]
    omega
  exact ⟨hd, hc, gstSpaceAt_of_carry_one_or_two R 2 (Or.inl hc)⟩

/-- `R ≡ 23 (mod 27)` (= 212₃): a NULL gate at position 0; position 2 is a digit two with
carry two (ALT-). -/
theorem op114_s3_residue23_cells (R : Nat) (hR : R % 27 = 23) :
    gstDigit R 0 = 2 ∧ gstCarry R 0 = 0 ∧ GSTNavigationWitness R ∧
      gstDigit R 2 = 2 ∧ gstCarry R 2 = 2 := by
  have h1 : (3 : Nat) ^ 0 = 1 := by decide
  have h9 : (3 : Nat) ^ 2 = 9 := by decide
  have hd : gstDigit R 0 = 2 := by
    show R / 3 ^ 0 % 3 = 2
    rw [h1]
    omega
  have hc : gstCarry R 0 = 0 := by
    show 4 * (R % 3 ^ 0) / 3 ^ 0 = 0
    rw [h1]
    omega
  have hd2 : gstDigit R 2 = 2 := by
    show R / 3 ^ 2 % 3 = 2
    rw [h9]
    omega
  have hc2 : gstCarry R 2 = 2 := by
    show 4 * (R % 3 ^ 2) / 3 ^ 2 = 2
    rw [h9]
    omega
  exact ⟨hd, hc, gstNavigationWitness_of_digit_carry_zero R 0 hd hc, hd2, hc2⟩

/-- `R ≡ 24 (mod 27)` (= 220₃): a NULL gate at position 1; position 2 is a digit two with
carry two (ALT-). -/
theorem op114_s3_residue24_cells (R : Nat) (hR : R % 27 = 24) :
    gstDigit R 1 = 2 ∧ gstCarry R 1 = 0 ∧ GSTNavigationWitness R ∧
      gstDigit R 2 = 2 ∧ gstCarry R 2 = 2 := by
  have h3 : (3 : Nat) ^ 1 = 3 := by decide
  have h9 : (3 : Nat) ^ 2 = 9 := by decide
  have hd : gstDigit R 1 = 2 := by
    show R / 3 ^ 1 % 3 = 2
    rw [h3]
    omega
  have hc : gstCarry R 1 = 0 := by
    show 4 * (R % 3 ^ 1) / 3 ^ 1 = 0
    rw [h3]
    omega
  have hd2 : gstDigit R 2 = 2 := by
    show R / 3 ^ 2 % 3 = 2
    rw [h9]
    omega
  have hc2 : gstCarry R 2 = 2 := by
    show 4 * (R % 3 ^ 2) / 3 ^ 2 = 2
    rw [h9]
    omega
  exact ⟨hd, hc, gstNavigationWitness_of_digit_carry_zero R 1 hd hc, hd2, hc2⟩

/-- An ALT- vertex is neither GST+ nor NULL: it is not a Happy Gate vertex. -/
theorem op114_s3_altMinus_not_gate (R p : Nat) (h : gstSpaceAt R p = GSTSpace.altMinus) :
    ¬ (gstSpaceAt R p = GSTSpace.gstPlus ∨ gstSpaceAt R p = GSTSpace.null) := fun hgate =>
  hgate.elim (fun h1 => GSTSpace.noConfusion (h.symm.trans h1))
    (fun h2 => GSTSpace.noConfusion (h.symm.trans h2))

/-! ### 2. The residues 21 and 63: Navigation constants of the origins 3 and 9 (every level ≥ 1) -/

/-- Origin 3: `Nav s 3 ≡ 21 (mod 27)` for every `s ≥ 1` (21 = 210₃). -/
theorem op114_s3_navigation_constant_three_mod27 (s : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s 3 % 27 = 21 := by
  have h1 : gstNavigationConstant s 3 = 3 * gstNavigationConstant (s + 1) 1 :=
    gst_navigation_constant_mul3 s 1 hs
  have h2 : gstNavigationConstant (s + 1) 1 = 1 + 3 * gstCanonicalPrefixOffsetS (s + 1) :=
    gst_navigation_constant_unit_prefixS (s + 1) (by omega)
  have h3 : gstCanonicalPrefixOffsetS (s + 1) % 3 = 2 :=
    gst_canonical_prefix_offset_mod3S (s + 1) (by omega)
  rw [h1, h2]
  omega

/-- Origin 9: `Nav s 9 ≡ 144 (mod 243)` for every `s ≥ 1` (144 = 12100₃). -/
theorem op114_s3_navigation_constant_nine_mod243 (s : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s 9 % 243 = 144 := by
  have h1 : gstNavigationConstant s 9 = 3 * gstNavigationConstant (s + 1) 3 :=
    gst_navigation_constant_mul3 s 3 hs
  have h2 : gstNavigationConstant (s + 1) 3 = 3 * gstNavigationConstant (s + 2) 1 :=
    gst_navigation_constant_mul3 (s + 1) 1 (by omega)
  have h3 : gstNavigationConstant (s + 2) 1 = c (s + 2) := gstNavigationConstant_one (s + 2) (by omega)
  have h81 : c (s + 2) % 81 = 16 := c_mod81_stable (s + 2) (by omega)
  rw [h1, h2, h3]
  omega

/-- Origin 9: `Nav s 9 ≡ 63 (mod 81)` for every `s ≥ 1` (63 = 2100₃). -/
theorem op114_s3_navigation_constant_nine_mod81 (s : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s 9 % 81 = 63 := by
  have h := op114_s3_navigation_constant_nine_mod243 s hs
  omega

/-- Origin 9: the vertex at position 3 of `Nav s 9` is a digit two with carry one (ALT-). -/
theorem op114_s3_navigation_constant_nine_cells (s : Nat) (hs : 1 ≤ s) :
    gstDigit (gstNavigationConstant s 9) 3 = 2 ∧
    gstCarry (gstNavigationConstant s 9) 3 = 1 ∧
    gstSpaceAt (gstNavigationConstant s 9) 3 = GSTSpace.altMinus :=
  op114_s3_residue63_cells (gstNavigationConstant s 9) (op114_s3_navigation_constant_nine_mod81 s hs)

/-- Origin 9: the trit above the digit two is 1 (12100₃), so the digit two is isolated at position 3. -/
theorem op114_s3_navigation_constant_nine_digit4 (s : Nat) (hs : 1 ≤ s) :
    gstDigit (gstNavigationConstant s 9) 4 = 1 := by
  have h81 : (3 : Nat) ^ 4 = 81 := by decide
  have h := op114_s3_navigation_constant_nine_mod243 s hs
  show gstNavigationConstant s 9 / 3 ^ 4 % 3 = 1
  rw [h81]
  omega

/-- Origin 9: the vertex above the digit two (position 4) is GST+ with digit 1 (carry three),
so it is not a gate either: the digit two at position 3 is isolated between non-gate vertices. -/
theorem op114_s3_navigation_constant_nine_cell4 (s : Nat) (hs : 1 ≤ s) :
    gstDigit (gstNavigationConstant s 9) 4 = 1 ∧
    gstCarry (gstNavigationConstant s 9) 4 = 3 ∧
    gstSpaceAt (gstNavigationConstant s 9) 4 = GSTSpace.gstPlus := by
  have h81 : (3 : Nat) ^ 4 = 81 := by decide
  have h := op114_s3_navigation_constant_nine_mod243 s hs
  have hd : gstDigit (gstNavigationConstant s 9) 4 = 1 := by
    show gstNavigationConstant s 9 / 3 ^ 4 % 3 = 1
    rw [h81]
    omega
  have hc : gstCarry (gstNavigationConstant s 9) 4 = 3 := by
    show 4 * (gstNavigationConstant s 9 % 3 ^ 4) / 3 ^ 4 = 3
    rw [h81]
    omega
  exact ⟨hd, hc, gstSpaceAt_of_carry_three _ _ hc⟩

/-- Origin 9: position 3 is NOT a Happy Gate vertex (neither GST+ nor NULL). -/
theorem op114_s3_navigation_constant_nine_not_gate3 (s : Nat) (hs : 1 ≤ s) :
    ¬ (gstSpaceAt (gstNavigationConstant s 9) 3 = GSTSpace.gstPlus ∨
      gstSpaceAt (gstNavigationConstant s 9) 3 = GSTSpace.null) :=
  op114_s3_altMinus_not_gate _ _ (op114_s3_navigation_constant_nine_cells s hs).2.2

/-- Origin 9 does carry a Happy Gate somewhere else (L5839 twice from L5880), never at position 3. -/
theorem op114_s3_navigation_constant_nine_witness (s : Nat) (hs : 1 ≤ s) :
    GSTNavigationWitness (gstNavigationConstant s 9) :=
  gst_navigation_constant_mul3_witness s 3 hs
    (gst_navigation_constant_mul3_witness (s + 1) 1 (by omega)
      (gst_navigation_constant_one_witness_all (s + 2) (by omega)))

/-- Origin 9 is `3·(3·c_{s+2})`: every vertex of `Nav s 9` from position 2 upward is the vertex
of the unit constant `c (s+2)` two places lower (L5815 twice, L5845, L4896 / L4912). -/
theorem op114_s3_nine_shift (s j : Nat) (hs : 1 ≤ s) :
    gstDigit (gstNavigationConstant s 9) (j + 2) = gstDigit (c (s + 2)) j ∧
    gstSpaceAt (gstNavigationConstant s 9) (j + 2) = gstSpaceAt (c (s + 2)) j := by
  have h : gstNavigationConstant s 9 = 3 * (3 * c (s + 2)) := by
    have h1 : gstNavigationConstant s 9 = 3 * gstNavigationConstant (s + 1) 3 :=
      gst_navigation_constant_mul3 s 3 hs
    have h2 : gstNavigationConstant (s + 1) 3 = 3 * gstNavigationConstant (s + 2) 1 :=
      gst_navigation_constant_mul3 (s + 1) 1 (by omega)
    have h3 : gstNavigationConstant (s + 2) 1 = c (s + 2) := gstNavigationConstant_one (s + 2) (by omega)
    rw [h1, h2, h3]
  constructor
  · rw [h, show j + 2 = (j + 1) + 1 by omega, gstDigit_mul_three_shift, gstDigit_mul_three_shift]
  · rw [h, show j + 2 = (j + 1) + 1 by omega, gstSpace_mul_three_shift, gstSpace_mul_three_shift]

/-- The bare residue `63 = 2100₃` is not a Happy Gate: its only digit two (position 3) is ALT-. -/
theorem op114_s3_residue63_not_witness : ¬ GSTNavigationWitness 63 := by
  intro h
  obtain ⟨j, hd, hsp⟩ := h
  cases Nat.lt_or_ge j 4 with
  | inl hj =>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact op114_s3_altMinus_not_gate 63 3 (op114_s3_residue63_cells 63 (by decide)).2.2 hsp
  | inr hj =>
    have hlt : 63 < 3 ^ 4 := by decide
    have hd4 : gstDigit 63 (j - 4 + 4) = 0 := by
      show 63 / 3 ^ (j - 4 + 4) % 3 = 0
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt
        (Nat.pow_le_pow_of_le (by decide) (show 4 ≤ j - 4 + 4 by omega)))]
    rw [Nat.sub_add_cancel hj] at hd4
    rw [hd4] at hd
    exact absurd hd (by decide)

/-! ### 3. Tools: residues transported through the origin prefix (L8973) and the
products `3·X·Y` with `X ≡ 1` modulo 9 (resp. 3) -/

/-- The residue of `Nav s b` modulo 27 depends only on `b % 27` (L8973 at depth 3). -/
theorem op114_s3_class_mod27 (s b : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s b % 27 = gstNavigationConstant s (b % 27) % 27 := by
  have h := gst_canonical_prefix_residueS gstNavigationConstant
    gst_navigation_constant_origin_energyS s b 3 hs
  rw [show (3 : Nat) ^ 3 = 27 by decide] at h
  exact h

/-- Class transport: if `b ≡ r (mod 27)` then `Nav s b` has the residue of `Nav s r`. -/
theorem op114_s3_class_transport (s b r v : Nat) (hs : 1 ≤ s) (hb : b % 27 = r)
    (hr : gstNavigationConstant s r % 27 = v) : gstNavigationConstant s b % 27 = v := by
  rw [op114_s3_class_mod27 s b hs, hb]
  exact hr

/-- Auxiliary: `3·(1 + 9a)·Y ≡ 3·Y (mod 27)`. -/
theorem op114_s3_three_mul_mod27_aux (a Y : Nat) :
    (3 * (1 + 9 * a) * Y) % 27 = 3 * (Y % 9) := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc 3 9 a,
    show 3 * 9 * a = 27 * a from by omega, Nat.add_mul, Nat.mul_assoc,
    Nat.add_mod, Nat.mul_mod_right]
  omega

/-- If `X ≡ 1 (mod 9)` then `3·X·Y ≡ 3·Y (mod 27)`. -/
theorem op114_s3_three_mul_mod27 (X Y : Nat) (hX : X % 9 = 1) :
    (3 * X * Y) % 27 = 3 * (Y % 9) := by
  have hXs : X = 1 + 9 * (X / 9) := by
    have h := Nat.mod_add_div X 9
    omega
  calc (3 * X * Y) % 27 = (3 * (1 + 9 * (X / 9)) * Y) % 27 := by rw [← hXs]
    _ = 3 * (Y % 9) := op114_s3_three_mul_mod27_aux (X / 9) Y

/-- Auxiliary: `3·(1 + 3a)·Y ≡ 3·Y (mod 9)`. -/
theorem op114_s3_three_mul_mod9_aux (a Y : Nat) :
    (3 * (1 + 3 * a) * Y) % 9 = 3 * (Y % 3) := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc 3 3 a,
    show 3 * 3 * a = 9 * a from by omega, Nat.add_mul, Nat.mul_assoc,
    Nat.add_mod, Nat.mul_mod_right]
  omega

/-- If `X ≡ 1 (mod 3)` then `3·X·Y ≡ 3·Y (mod 9)`. -/
theorem op114_s3_three_mul_mod9 (X Y : Nat) (hX : X % 3 = 1) :
    (3 * X * Y) % 9 = 3 * (Y % 3) := by
  have hXs : X = 1 + 3 * (X / 3) := by
    have h := Nat.mod_add_div X 3
    omega
  calc (3 * X * Y) % 9 = (3 * (1 + 3 * (X / 3)) * Y) % 9 := by rw [← hXs]
    _ = 3 * (Y % 3) := op114_s3_three_mul_mod9_aux (X / 3) Y

/-- The block square `4^(3^s·2)` is one modulo 9 for `s ≥ 2` (L10694 with L685-style `Nat.pow_mod`). -/
theorem op114_s3_block_sq_mod9 (s : Nat) (hs : 2 ≤ s) : 4 ^ (3 ^ s * 2) % 9 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod,
    gst_canonical_block_unit_mod9S gstNavigationConstant gst_navigation_constant_origin_energyS s hs,
    Nat.one_pow]

/-! ### 4. The origin-2 constant and the residue-16 law for `c s` -/

/-- The origin-2 Navigation constant is `2·c_t + 3^(t+1)·c_t²` (L371 and the division of a
square), for every `t ≥ 1`. -/
theorem op114_s3_navigation_constant_two_formula (t : Nat) (ht : 1 ≤ t) :
    gstNavigationConstant t 2 = 2 * c t + 3 ^ (t + 1) * (c t * c t) := by
  have hden_ge : 3 ^ 2 ≤ 3 ^ (t + 1) := Nat.pow_le_pow_of_le (by decide) (by omega)
  have hden_gt : 1 < 3 ^ (t + 1) := lt_of_lt_of_le (by decide : 1 < 3 ^ 2) hden_ge
  have hpos : 0 < 3 ^ (t + 1) := lt_of_lt_of_le (by decide : 0 < 3 ^ 2) hden_ge
  have hl : 4 ^ 3 ^ t = 1 + 3 ^ (t + 1) * c t := lte_identity t ht
  have hAdiv : (1 + 3 ^ (t + 1) * c t) / 3 ^ (t + 1) = c t := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hden_gt]
    exact Nat.zero_add _
  have hsq : (1 + 3 ^ (t + 1) * c t) * (1 + 3 ^ (t + 1) * c t)
      = (1 + 3 ^ (t + 1) * c t) + 3 ^ (t + 1) * (c t * (1 + 3 ^ (t + 1) * c t)) := by
    rw [Nat.add_mul 1 (3 ^ (t + 1) * c t) (1 + 3 ^ (t + 1) * c t), Nat.one_mul, Nat.mul_assoc]
  show 4 ^ (3 ^ t * 2) / 3 ^ (t + 1) = 2 * c t + 3 ^ (t + 1) * (c t * c t)
  rw [Nat.pow_mul, hl, Nat.pow_two, hsq, Nat.add_mul_div_left _ _ hpos, hAdiv,
    Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (c t) (3 ^ (t + 1)) (c t),
    ← Nat.add_assoc, ← Nat.two_mul]

/-- `Nav t 2 ≡ 5 (mod 9)` for every `t ≥ 1`. -/
theorem op114_s3_navigation_constant_two_mod9 (t : Nat) (ht : 1 ≤ t) :
    gstNavigationConstant t 2 % 9 = 5 := by
  have hf := op114_s3_navigation_constant_two_formula t ht
  have hc9 : c t % 9 = 7 := c_mod9 t ht
  have hD : 3 ^ (t + 1) % 9 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [show (9 : Nat) = 3 ^ 2 by decide]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [hf, show 3 ^ (t + 1) = 9 * (3 ^ (t + 1) / 9) by omega, Nat.mul_assoc, Nat.add_mod,
    Nat.mul_mod_right]
  omega

/-- `c s ≡ 16 (mod 27)` for every `s ≥ 2`: read off the repository's residue-10 law for the
origin 4 (L10838) through the prefix recurrence (L8919) with `4^(3^s) ≡ 1 (mod 9)` (L10694)
and `c (s+1) ≡ 7 (mod 9)` (L424).  This discharges the first side condition of L10789 at
every level `s ≥ 2` (L3061 alone only reaches `s ≥ 3`). -/
theorem op114_s3_c_mod27 (s : Nat) (hs : 2 ≤ s) : c s % 27 = 16 := by
  have h : gstNavigationConstant s 4
      = gstNavigationConstant s 1 + 3 * 4 ^ (3 ^ s * 1) * gstNavigationConstant (s + 1) 1 :=
    gst_canonical_prefix_recurrenceS gstNavigationConstant
      gst_navigation_constant_origin_energyS s 1 1 1 (by omega)
  rw [Nat.mul_one] at h
  rw [gstNavigationConstant_one s (by omega), gstNavigationConstant_one (s + 1) (by omega)] at h
  have h4 : gstNavigationConstant s 4 % 27 = 10 := gst_navigation_constant_four_mod27S s hs
  have hX : 4 ^ 3 ^ s % 9 = 1 :=
    gst_canonical_block_unit_mod9S gstNavigationConstant
      gst_navigation_constant_origin_energyS s hs
  have hT := op114_s3_three_mul_mod27 (4 ^ 3 ^ s) (c (s + 1)) hX
  rw [c_mod9 (s + 1) (by omega)] at hT
  rw [h] at h4
  omega

/-- `Nav t 2 ≡ 5 (mod 27)` for every `t ≥ 2`. -/
theorem op114_s3_navigation_constant_two_mod27 (t : Nat) (ht : 2 ≤ t) :
    gstNavigationConstant t 2 % 27 = 5 := by
  have hf := op114_s3_navigation_constant_two_formula t (by omega)
  have hc27 : c t % 27 = 16 := op114_s3_c_mod27 t ht
  have hD : 3 ^ (t + 1) % 27 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [show (27 : Nat) = 3 ^ 3 by decide]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [hf, show 3 ^ (t + 1) = 27 * (3 ^ (t + 1) / 27) by omega, Nat.mul_assoc, Nat.add_mod,
    Nat.mul_mod_right]
  omega

/-! ### 5. The origin classes modulo 27 -/

/-- Class 3 (origin 3 itself, every level ≥ 1): residue 21. -/
theorem op114_s3_class3_mod27 (s b : Nat) (hs : 1 ≤ s) (hb : b % 27 = 3) :
    gstNavigationConstant s b % 27 = 21 :=
  op114_s3_class_transport s b 3 21 hs hb (op114_s3_navigation_constant_three_mod27 s hs)

/-- Class 8: `Nav s 8 ≡ 20 (mod 27)` for `s ≥ 2` (20 = 202₃), via L8919 with `8 = 2 + 3·2`. -/
theorem op114_s3_navigation_constant_eight_mod27 (s : Nat) (hs : 2 ≤ s) :
    gstNavigationConstant s 8 % 27 = 20 := by
  have hrec : gstNavigationConstant s 8
      = gstNavigationConstant s 2 + 3 * 4 ^ (3 ^ s * 2) * gstNavigationConstant (s + 1) 2 :=
    gst_canonical_prefix_recurrenceS gstNavigationConstant
      gst_navigation_constant_origin_energyS s 2 1 2 (by omega)
  have hX : 4 ^ (3 ^ s * 2) % 9 = 1 := op114_s3_block_sq_mod9 s hs
  have hY : gstNavigationConstant (s + 1) 2 % 9 = 5 :=
    op114_s3_navigation_constant_two_mod9 (s + 1) (by omega)
  have hT := op114_s3_three_mul_mod27 (4 ^ (3 ^ s * 2)) (gstNavigationConstant (s + 1) 2) hX
  rw [hY] at hT
  have h2 : gstNavigationConstant s 2 % 27 = 5 := op114_s3_navigation_constant_two_mod27 s hs
  rw [hrec]
  omega

/-- Class 13: `Nav s 13 ≡ 19 (mod 27)` for `s ≥ 2`, by L10789 with its three side conditions
discharged by L3061 (through the residue-10 law L10838), L424 and L435. -/
theorem op114_s3_navigation_constant_thirteen_mod27 (s : Nat) (hs : 2 ≤ s) :
    gstNavigationConstant s 13 % 27 = 19 :=
  gst_canonical_mod27_13_residueS gstNavigationConstant gst_navigation_constant_origin_energyS
    s 13 hs (by decide)
    (by rw [gstNavigationConstant_one s (by omega)]; exact op114_s3_c_mod27 s hs)
    (by rw [gstNavigationConstant_one (s + 1) (by omega)]; exact c_mod9 (s + 1) (by omega))
    (by rw [gstNavigationConstant_one (s + 2) (by omega)]; exact c_mod3 (s + 2) (by omega))

/-- Class 18: `Nav s 18 ≡ 18 (mod 27)` for `s ≥ 1` (18 = 200₃), via L5815 twice and L11017. -/
theorem op114_s3_navigation_constant_eighteen_mod27 (s : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s 18 % 27 = 18 := by
  have h1 : gstNavigationConstant s 18 = 3 * gstNavigationConstant (s + 1) 6 :=
    gst_navigation_constant_mul3 s 6 hs
  have h2 : gstNavigationConstant (s + 1) 6 = 3 * gstNavigationConstant (s + 2) 2 :=
    gst_navigation_constant_mul3 (s + 1) 2 (by omega)
  have h3 : gstNavigationConstant (s + 2) 2 % 3 = 2 % 3 :=
    gst_navigation_constant_mod3_allS (s + 2) 2 (by omega)
  rw [h1, h2]
  omega

/-- Class 15: `Nav s 15 ≡ 24 (mod 27)` for `s ≥ 1` (24 = 220₃), via L5815, L8919 and L10710. -/
theorem op114_s3_navigation_constant_fifteen_mod27 (s : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s 15 % 27 = 24 := by
  have h1 : gstNavigationConstant s 15 = 3 * gstNavigationConstant (s + 1) 5 :=
    gst_navigation_constant_mul3 s 5 hs
  have hrec : gstNavigationConstant (s + 1) 5
      = gstNavigationConstant (s + 1) 2 + 3 * 4 ^ (3 ^ (s + 1) * 2) * gstNavigationConstant (s + 2) 1 :=
    gst_canonical_prefix_recurrenceS gstNavigationConstant
      gst_navigation_constant_origin_energyS (s + 1) 2 1 1 (by omega)
  have hX : 4 ^ (3 ^ (s + 1) * 2) % 3 = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod,
      gst_canonical_block_unit_mod3S gstNavigationConstant
        gst_navigation_constant_origin_energyS (s + 1) (by omega),
      Nat.one_pow]
  have hY : gstNavigationConstant (s + 2) 1 % 3 = 1 := by
    rw [gstNavigationConstant_one (s + 2) (by omega)]
    exact c_mod3 (s + 2) (by omega)
  have hT := op114_s3_three_mul_mod9 (4 ^ (3 ^ (s + 1) * 2)) (gstNavigationConstant (s + 2) 1) hX
  rw [hY] at hT
  have h2 : gstNavigationConstant (s + 1) 2 % 9 = 5 :=
    op114_s3_navigation_constant_two_mod9 (s + 1) (by omega)
  rw [h1, hrec]
  omega

/-- Class 20: `Nav s 20 ≡ 23 (mod 27)` for `s ≥ 2` (23 = 212₃), via L8919 with `20 = 2 + 3·6`. -/
theorem op114_s3_navigation_constant_twenty_mod27 (s : Nat) (hs : 2 ≤ s) :
    gstNavigationConstant s 20 % 27 = 23 := by
  have hrec : gstNavigationConstant s 20
      = gstNavigationConstant s 2 + 3 * 4 ^ (3 ^ s * 2) * gstNavigationConstant (s + 1) 6 :=
    gst_canonical_prefix_recurrenceS gstNavigationConstant
      gst_navigation_constant_origin_energyS s 2 1 6 (by omega)
  have hX : 4 ^ (3 ^ s * 2) % 9 = 1 := op114_s3_block_sq_mod9 s hs
  have hY : gstNavigationConstant (s + 1) 6 % 9 = 6 := by
    have h1 : gstNavigationConstant (s + 1) 6 = 3 * gstNavigationConstant (s + 2) 2 :=
      gst_navigation_constant_mul3 (s + 1) 2 (by omega)
    have h3 : gstNavigationConstant (s + 2) 2 % 3 = 2 % 3 :=
      gst_navigation_constant_mod3_allS (s + 2) 2 (by omega)
    rw [h1]
    omega
  have hT := op114_s3_three_mul_mod27 (4 ^ (3 ^ s * 2)) (gstNavigationConstant (s + 1) 6) hX
  rw [hY] at hT
  have h2 : gstNavigationConstant s 2 % 27 = 5 := op114_s3_navigation_constant_two_mod27 s hs
  rw [hrec]
  omega

/-- Class 25: `Nav s 25 ≡ 22 (mod 27)` for `s ≥ 2` (22 = 211₃), via L8919 with `25 = 1 + 3·8`. -/
theorem op114_s3_navigation_constant_twentyfive_mod27 (s : Nat) (hs : 2 ≤ s) :
    gstNavigationConstant s 25 % 27 = 22 := by
  have hrec : gstNavigationConstant s 25
      = gstNavigationConstant s 1 + 3 * 4 ^ (3 ^ s * 1) * gstNavigationConstant (s + 1) 8 :=
    gst_canonical_prefix_recurrenceS gstNavigationConstant
      gst_navigation_constant_origin_energyS s 1 1 8 (by omega)
  rw [Nat.mul_one] at hrec
  have hX : 4 ^ 3 ^ s % 9 = 1 :=
    gst_canonical_block_unit_mod9S gstNavigationConstant
      gst_navigation_constant_origin_energyS s hs
  have h8 : gstNavigationConstant (s + 1) 8 % 27 = 20 :=
    op114_s3_navigation_constant_eight_mod27 (s + 1) (by omega)
  have hY : gstNavigationConstant (s + 1) 8 % 9 = 2 := by
    have h := Nat.mod_mod_of_dvd (gstNavigationConstant (s + 1) 8) (by decide : 9 ∣ 27)
    omega
  have hT := op114_s3_three_mul_mod27 (4 ^ 3 ^ s) (gstNavigationConstant (s + 1) 8) hX
  rw [hY] at hT
  have hc : gstNavigationConstant s 1 % 27 = 16 := by
    rw [gstNavigationConstant_one s (by omega)]
    exact op114_s3_c_mod27 s hs
  rw [hrec]
  omega

/-! ### 6. THE RESIDUE NAVIGATION LAW (new; not stated in the repository) -/

/-- **Residue Navigation Law.**  For every level `s ≥ 2`:
(A) 21 and 63 are the residues of the Navigation constants of the origins 3 and 9 (L5815,
L10363, L10373, L3061), and the origin-9 constant carries its digit two at position 3 with
carry one, an ALT- vertex that is neither GST+ nor NULL;
(B) the origin class `b % 27` reads off the low vertices of `Nav s b`: classes 3 and 25 have a
digit two with carry one at position 2 (ALT-, no gate there); classes 8, 13 and 18 have a NULL
gate at position 2 (digit two, carry zero); class 15 has a NULL gate at position 1 and a
carry-two digit two at position 2; class 20 has a NULL gate at position 0 and a carry-two
digit two at position 2. -/
theorem op114_s3_residue_navigation_law (s : Nat) (hs : 2 ≤ s) :
    (gstNavigationConstant s 3 % 27 = 21 ∧ gstNavigationConstant s 9 % 81 = 63 ∧
      gstDigit (gstNavigationConstant s 9) 3 = 2 ∧ gstCarry (gstNavigationConstant s 9) 3 = 1 ∧
      gstSpaceAt (gstNavigationConstant s 9) 3 = GSTSpace.altMinus) ∧
    (∀ b, b % 27 = 3 → gstNavigationConstant s b % 27 = 21 ∧
      gstDigit (gstNavigationConstant s b) 2 = 2 ∧ gstCarry (gstNavigationConstant s b) 2 = 1 ∧
      gstSpaceAt (gstNavigationConstant s b) 2 = GSTSpace.altMinus) ∧
    (∀ b, b % 27 = 25 → gstNavigationConstant s b % 27 = 22 ∧
      gstDigit (gstNavigationConstant s b) 2 = 2 ∧ gstCarry (gstNavigationConstant s b) 2 = 1 ∧
      gstSpaceAt (gstNavigationConstant s b) 2 = GSTSpace.altMinus) ∧
    (∀ b, b % 27 = 8 → gstNavigationConstant s b % 27 = 20 ∧
      gstDigit (gstNavigationConstant s b) 2 = 2 ∧ gstCarry (gstNavigationConstant s b) 2 = 0 ∧
      GSTNavigationWitness (gstNavigationConstant s b)) ∧
    (∀ b, b % 27 = 13 → gstNavigationConstant s b % 27 = 19 ∧
      gstDigit (gstNavigationConstant s b) 2 = 2 ∧ gstCarry (gstNavigationConstant s b) 2 = 0 ∧
      GSTNavigationWitness (gstNavigationConstant s b)) ∧
    (∀ b, b % 27 = 18 → gstNavigationConstant s b % 27 = 18 ∧
      gstDigit (gstNavigationConstant s b) 2 = 2 ∧ gstCarry (gstNavigationConstant s b) 2 = 0 ∧
      GSTNavigationWitness (gstNavigationConstant s b)) ∧
    (∀ b, b % 27 = 15 → gstNavigationConstant s b % 27 = 24 ∧
      gstDigit (gstNavigationConstant s b) 1 = 2 ∧ gstCarry (gstNavigationConstant s b) 1 = 0 ∧
      GSTNavigationWitness (gstNavigationConstant s b) ∧
      gstDigit (gstNavigationConstant s b) 2 = 2 ∧ gstCarry (gstNavigationConstant s b) 2 = 2) ∧
    (∀ b, b % 27 = 20 → gstNavigationConstant s b % 27 = 23 ∧
      gstDigit (gstNavigationConstant s b) 0 = 2 ∧ gstCarry (gstNavigationConstant s b) 0 = 0 ∧
      GSTNavigationWitness (gstNavigationConstant s b) ∧
      gstDigit (gstNavigationConstant s b) 2 = 2 ∧ gstCarry (gstNavigationConstant s b) 2 = 2) := by
  have hcells := op114_s3_navigation_constant_nine_cells s (by omega)
  refine ⟨⟨op114_s3_navigation_constant_three_mod27 s (by omega),
    op114_s3_navigation_constant_nine_mod81 s (by omega), hcells.1, hcells.2.1, hcells.2.2⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    have hr : gstNavigationConstant s b % 27 = 21 :=
      op114_s3_class_transport s b 3 21 (by omega) hb (op114_s3_navigation_constant_three_mod27 s (by omega))
    have hc := op114_s3_residue_carry1_cells (gstNavigationConstant s b) (Or.inl hr)
    exact ⟨hr, hc.1, hc.2.1, hc.2.2⟩
  · intro b hb
    have hr : gstNavigationConstant s b % 27 = 22 :=
      op114_s3_class_transport s b 25 22 (by omega) hb (op114_s3_navigation_constant_twentyfive_mod27 s hs)
    have hc := op114_s3_residue_carry1_cells (gstNavigationConstant s b) (Or.inr hr)
    exact ⟨hr, hc.1, hc.2.1, hc.2.2⟩
  · intro b hb
    have hr : gstNavigationConstant s b % 27 = 20 :=
      op114_s3_class_transport s b 8 20 (by omega) hb (op114_s3_navigation_constant_eight_mod27 s hs)
    have hc := op114_s3_residue_null2_cells (gstNavigationConstant s b) (Or.inr (Or.inr hr))
    exact ⟨hr, hc.1, hc.2.1, hc.2.2⟩
  · intro b hb
    have hr : gstNavigationConstant s b % 27 = 19 :=
      op114_s3_class_transport s b 13 19 (by omega) hb (op114_s3_navigation_constant_thirteen_mod27 s hs)
    have hg := gst_residue19_is_null_gate2S (gstNavigationConstant s b) hr
    exact ⟨hr, hg.1, hg.2, gstNavigationWitness_of_digit_carry_zero _ 2 hg.1 hg.2⟩
  · intro b hb
    have hr : gstNavigationConstant s b % 27 = 18 :=
      op114_s3_class_transport s b 18 18 (by omega) hb
        (op114_s3_navigation_constant_eighteen_mod27 s (by omega))
    have hc := op114_s3_residue_null2_cells (gstNavigationConstant s b) (Or.inl hr)
    exact ⟨hr, hc.1, hc.2.1, hc.2.2⟩
  · intro b hb
    have hr : gstNavigationConstant s b % 27 = 24 :=
      op114_s3_class_transport s b 15 24 (by omega) hb
        (op114_s3_navigation_constant_fifteen_mod27 s (by omega))
    have hc := op114_s3_residue24_cells (gstNavigationConstant s b) hr
    exact ⟨hr, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
  · intro b hb
    have hr : gstNavigationConstant s b % 27 = 23 :=
      op114_s3_class_transport s b 20 23 (by omega) hb (op114_s3_navigation_constant_twenty_mod27 s hs)
    have hc := op114_s3_residue23_cells (gstNavigationConstant s b) hr
    exact ⟨hr, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

#print axioms op114_s3_residue63_cells
#print axioms op114_s3_residue_null2_cells
#print axioms op114_s3_residue_carry1_cells
#print axioms op114_s3_residue23_cells
#print axioms op114_s3_residue24_cells
#print axioms op114_s3_altMinus_not_gate
#print axioms op114_s3_navigation_constant_three_mod27
#print axioms op114_s3_navigation_constant_nine_mod243
#print axioms op114_s3_navigation_constant_nine_mod81
#print axioms op114_s3_navigation_constant_nine_cells
#print axioms op114_s3_navigation_constant_nine_digit4
#print axioms op114_s3_navigation_constant_nine_cell4
#print axioms op114_s3_navigation_constant_nine_not_gate3
#print axioms op114_s3_navigation_constant_nine_witness
#print axioms op114_s3_nine_shift
#print axioms op114_s3_residue63_not_witness
#print axioms op114_s3_class_mod27
#print axioms op114_s3_class_transport
#print axioms op114_s3_three_mul_mod27_aux
#print axioms op114_s3_three_mul_mod27
#print axioms op114_s3_three_mul_mod9_aux
#print axioms op114_s3_three_mul_mod9
#print axioms op114_s3_block_sq_mod9
#print axioms op114_s3_navigation_constant_two_formula
#print axioms op114_s3_navigation_constant_two_mod9
#print axioms op114_s3_c_mod27
#print axioms op114_s3_navigation_constant_two_mod27
#print axioms op114_s3_class3_mod27
#print axioms op114_s3_navigation_constant_eight_mod27
#print axioms op114_s3_navigation_constant_thirteen_mod27
#print axioms op114_s3_navigation_constant_eighteen_mod27
#print axioms op114_s3_navigation_constant_fifteen_mod27
#print axioms op114_s3_navigation_constant_twenty_mod27
#print axioms op114_s3_navigation_constant_twentyfive_mod27
#print axioms op114_s3_residue_navigation_law

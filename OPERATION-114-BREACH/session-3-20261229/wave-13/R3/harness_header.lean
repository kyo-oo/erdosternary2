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

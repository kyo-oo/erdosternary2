/-
  KG-06 — DEFINITION-EQUIVALENCE RECEIPTS (quiet, the two spellings)
  The campaign's mathematical definition: quiet X := every ternary digit of X
  is in {0,1}. Two Lean spellings appear in the corpus:
    (i)  KF-04/certificate.lean, KF-05/kills.lean :  ∀ p, d p X ≠ 2
    (ii) KF-03/descent.lean, KF-06/lean/bridgeb.lean : ∀ p, d p X ≤ 1
  These are provably equivalent (digits are (X/3^p) % 3 < 3), so BOTH are the
  mathematical quiet exactly. Receipt below: the equivalence, machine-checked;
  plus the tail-vanishing fact that makes the infinitary ∀ harmless (for fixed
  X, all digits beyond the span are 0).
  Lean 4.37.1 core, zero imports. Compile: lean kg06_defs_equiv.lean
-/

namespace KG06D

/-- Campaign digit function. -/
def d (p x : Nat) : Nat := (x / 3 ^ p) % 3

/-- KF-04/KF-05 spelling. -/
def quiet_ne (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-- KF-03/KF-06 spelling (the literal "all digits ≤ 1"). -/
def quiet_le (x : Nat) : Prop := ∀ p, d p x ≤ 1

/-- A digit is < 3 by construction (Nat.mod_lt). -/
theorem d_lt (p x : Nat) : d p x < 3 := Nat.mod_lt _ (by omega)

/-- THE TWO SPELLINGS ARE THE SAME PREDICATE. -/
theorem quiet_ne_iff_quiet_le (x : Nat) : quiet_ne x ↔ quiet_le x := by
  constructor
  · intro h p
    have h3 : d p x < 3 := d_lt p x
    have h2 : d p x ≠ 2 := h p
    omega
  · intro h p
    have h3 : d p x < 3 := d_lt p x
    have h1 : d p x ≤ 1 := h p
    omega

/-- Tail vanishing: for 3^p > x the digit is 0 (so the infinitary ∀ over all
    p only ever tests real digits plus zeros — the def is faithful). -/
theorem d_tail_zero (x : Nat) (p : Nat) (hp : x < 3 ^ p) : d p x = 0 := by
  unfold d
  have : x / 3 ^ p = 0 := Nat.div_eq_of_lt hp
  rw [this]   -- goal `0 % 3 = 0` closes by the rewrite's automatic rfl

end KG06D

#print axioms KG06D.d_lt
#print axioms KG06D.quiet_ne_iff_quiet_le
#print axioms KG06D.d_tail_zero

-- Operation 114, seat N4 (wave 20): NUMEROLOGY OF THE SPACE AS A FORCING LAW -- the first-block and two-block gate
-- tables of the residual Omega parent orbit, kernel-decided, with Boss's numerology restated beside them.
-- Boss.  Repository mathematics only: the monolith `ErdosTernary2.lean` (gstOmega L6870, GSTOmegaGatePolynomial L6939,
-- GSTOmegaBadPrefix L7161, gst_omega_parent_projection L6925, c L255), R6OdometerLocalityLaw (the first-block law L1
-- `op114_r6_first_block_shifted` and the locality law L2 `op114_r6_local_digit` / `op114_r6_local_carry`), and the
-- lane's own numerology laws: MY13 (mod-35 phase quotient), MY11 (universal origin modulus theorem), S3 (mod-27
-- cylinder).  Boss's documents: GST_V2_DISCOVERY_INDEX (DC:50-55 the mod-35 phase quotient, DC:63-64 the universal origin
-- modulus theorem, DC:97-100 the nested quotient tower, DC:128-139 the general 6K mixed-radix family, DC:138-152 the
-- mod-27 cylinder), MISTAKE_LEDGER L232 (Boss's 6^k alignment: "where both spaces align at the point").
-- VOCABULARY.  World chart (s,k): parent = gstNavigationConstant s (1 + 3^k m) (the Navigation Constant of the residual
-- origin), child = gstNavigationConstant (s+k) m.  The Omega orbit gstOmega s k m j reads the parent's GST graph at
-- position k + j: the cell (digit, carry) of one row; a HAPPY GATE / Happy cell is digit two with carry zero (NULL) or
-- three (GST+) -- SURVIVE, the zero of the gate polynomial; digit two with carry one or two is ALT- (DESTROY).  A class
-- is FORCED OUT of the bad set when some index of a block is a Happy Gate (the parent receives a Navigation witness,
-- `gst_omega_gate_zero_closes_parent` L6973).  FIRST BLOCK = indices 0..s: the linear odometer c s * (1 + 3^k m) in m
-- (R6 L1), a table over the classes m mod 3^(s+1).  SECOND BLOCK = indices s+1..2s+1: the echo block
-- (X = z + T + 3^(s+1) c s T, L7304), decided here through the window bridge (small powers only).
-- What this file does NOT prove: residual termination (ErdosTernary2.lean L7058) and the target; the surviving classes
-- of the tables are exactly what the echo argument must still handle.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals; every exponent the kernel
-- sees is <= 256 (first block: no power of four at all; windows: 4^(3^t) with t <= 5, 3^99 at the uniform threshold).
-- Pre-check: core Lean 4.33.0-rc2 through the byte-exact harness operation-114/wave-20/N4/ (HarnessN4.lean: verbatim
-- definition copies, verbatim-statement stand-ins of every applied lemma; mk_harness.py, run_precheck.sh).
-- LABELS: every theorem carries a LABEL line (RESTATEMENT of <repository theorem> or NEW <what it combines>).
import ErdosTernary2
import R6OdometerLocalityLaw
import S3ResidueNavigationLaw
import MY11CardinalChainLaw
import MY13OrientationTrapLaw
import MY16AlignmentLaw


/-! ## §0 The cell vocabulary of the forcing tables -/

/-- A HAPPY CELL of a number `N` at position `p`: ternary digit two with carry zero (NULL) or three (GST+) when `N`
is multiplied by four — the cell form of `gst_omega_gate_polynomial_zero_iff` (L6943).  The pair is the 36-state
aligned cell `(carry, block)` of the ×4 chart read at one position. -/
def op114_n4_happy (N p : Nat) : Prop :=
  gstDigit N p = 2 ∧ (gstCarry N p = 0 ∨ gstCarry N p = 3)

instance (N p : Nat) : Decidable (op114_n4_happy N p) := by
  unfold op114_n4_happy
  infer_instance

/-- The first-block odometer of chart `(s,k)` on the class representative `r`: `c s * (1 + 3^k * r)`, the number whose
digit/carry pairs at positions `k..k+s` are the parent pairs of the Ω∞ orbit at indices `0..s` (R6
`op114_r6_first_block_shifted`). -/
def op114_n4_odom (s k r : Nat) : Nat := c s * (1 + 3^k * r)

/-- Boolean gate flag of the first block: is index `j` (parent position `k + j`) a Happy Gate for the class `r`? -/
def op114_n4_firstGateB (s k r j : Nat) : Bool :=
  decide (op114_n4_happy (op114_n4_odom s k r) (k + j))

/-- THE FIRST-BLOCK GATE BRIDGE.  For every `m` and every index `j ≤ s`: the Ω∞ gate of `gstOmega s k m j` vanishes
exactly when the class representative `m % 3^(s+1)` has a Happy cell at parent position `k + j`.  Ingredients: R6
`op114_r6_first_block_gate_zero_iff` (L1), R6 `op114_r6_local_digit` / `op114_r6_local_carry` (L2), R6
`op114_r6_residue_mod`.  LABEL: NEW. -/
theorem op114_n4_gate_iff_firstGateB (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔ op114_n4_firstGateB s k (m % 3^(s+1)) j = true := by
  rw [op114_n4_firstGateB, decide_eq_true_iff]
  simp only [op114_n4_odom]
  have hres : m % 3^(j+1) = (m % 3^(s+1)) % 3^(j+1) := op114_r6_residue_mod m (s+1) (j+1) (by omega)
  obtain ⟨hd, hC⟩ := op114_r6_first_block_shifted s k m j hs hj
  obtain ⟨hd', hC'⟩ := op114_r6_first_block_shifted s k (m % 3^(s+1)) j hs hj
  rw [op114_r6_local_digit s k m (m % 3^(s+1)) j hs hres] at hd
  rw [op114_r6_local_carry s k m (m % 3^(s+1)) j hs hres] at hC
  have e1 : gstDigit (c s * (1 + 3^k * (m % 3^(s+1)))) (k + j) = gstDigit (c s * (1 + 3^k * m)) (k + j) := by
    rw [← hd', hd]
  have e2 : gstCarry (c s * (1 + 3^k * (m % 3^(s+1)))) (k + j) = gstCarry (c s * (1 + 3^k * m)) (k + j) := by
    rw [← hC', hC]
  rw [op114_r6_first_block_gate_zero_iff s k m j hs hj, ← e1, ← e2]
  exact Iff.rfl

/-- SURVIVORS ARE BAD.  If every class of `S` has no Happy Gate at any index `0..s` (a kernel-decided table), then
every `m` of a class of `S` has a bad first block.  LABEL: NEW. -/
theorem op114_n4_badPrefix_of_survivors (s k m : Nat) (hs : 1 ≤ s) (S : List Nat)
    (hm : m % 3^(s+1) ∈ S)
    (hS : S.all (fun r => (List.range (s+1)).all (fun j => op114_n4_firstGateB s k r j = false)) = true) :
    GSTOmegaBadPrefix s k m (s+1) := by
  rw [op114_r6_badPrefix_iff]
  intro j hj h0
  have hjle : j ≤ s := by omega
  have hgate := (op114_n4_gate_iff_firstGateB s k m j hs hjle).1 h0
  have hall := (List.all_eq_true).1 hS (m % 3^(s+1)) hm
  have hfalse := (List.all_eq_true).1 hall j (List.mem_range.2 (by omega : j < s+1))
  rw [hgate] at hfalse
  exact Bool.noConfusion hfalse

/-- FORCED CLASSES HAVE A GATE.  If every class of `F` has a Happy Gate at some index `0..s`, then every `m` of a class
of `F` is forced out of the bad set by the first block.  LABEL: NEW. -/
theorem op114_n4_gate_of_forced (s k m : Nat) (hs : 1 ≤ s) (F : List Nat)
    (hm : m % 3^(s+1) ∈ F)
    (hF : F.all (fun r => (List.range (s+1)).any (fun j => op114_n4_firstGateB s k r j)) = true) :
    ∃ j, j ≤ s ∧ GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := by
  have hall := (List.all_eq_true).1 hF (m % 3^(s+1)) hm
  obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.1 hall
  have hjle : j ≤ s := by
    have h := List.mem_range.1 hjmem
    omega
  exact ⟨j, hjle, (op114_n4_gate_iff_firstGateB s k m j hs hjle).2 hj⟩



/-! ## §0b Decided tables as pointwise facts, and the dichotomies -/

/-- A decided survivor table is a pointwise fact.  LABEL: NEW. -/
theorem op114_n4_survivors_iff (s k : Nat) (S : List Nat) :
    S.all (fun r => (List.range (s+1)).all (fun j => op114_n4_firstGateB s k r j = false)) = true ↔
      ∀ r ∈ S, ∀ j, j ≤ s → op114_n4_firstGateB s k r j = false := by
  constructor
  · intro h r hr j hj
    exact of_decide_eq_true ((List.all_eq_true).1 ((List.all_eq_true).1 h r hr) j (List.mem_range.2 (by omega)))
  · intro h
    refine (List.all_eq_true).2 (fun r hr => (List.all_eq_true).2 (fun j hj => decide_eq_true_iff.2 (h r hr j (show j ≤ s by have hx := List.mem_range.1 hj; omega))))

/-- A decided forced table is a pointwise fact.  LABEL: NEW. -/
theorem op114_n4_forced_iff (s k : Nat) (F : List Nat) :
    F.all (fun r => (List.range (s+1)).any (fun j => op114_n4_firstGateB s k r j)) = true ↔
      ∀ r ∈ F, ∃ j, j ≤ s ∧ op114_n4_firstGateB s k r j = true := by
  constructor
  · intro h r hr
    obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.1 ((List.all_eq_true).1 h r hr)
    have hjle : j ≤ s := by
      have hx := List.mem_range.1 hjmem
      omega
    exact ⟨j, hjle, hj⟩
  · intro h
    refine (List.all_eq_true).2 (fun r hr => List.any_eq_true.2 ?_)
    obtain ⟨j, hjle, hj⟩ := h r hr
    have hj1 : j < s + 1 := by omega
    exact ⟨j, List.mem_range.2 hj1, hj⟩

/-- A decided partition is a pointwise fact.  LABEL: NEW. -/
theorem op114_n4_partition_iff (s : Nat) (S F : List Nat) :
    (List.range (3^(s+1))).all (fun r => S.contains r || F.contains r) = true ↔
      ∀ r, r < 3^(s+1) → r ∈ S ∨ r ∈ F := by
  constructor
  · intro h r hr
    rcases Bool.or_eq_true_iff.1 ((List.all_eq_true).1 h r (List.mem_range.2 hr)) with h1 | h2
    · exact Or.inl (List.contains_iff_mem.1 h1)
    · exact Or.inr (List.contains_iff_mem.1 h2)
  · intro h
    refine (List.all_eq_true).2 (fun r hr => ?_)
    rcases h r (List.mem_range.1 hr) with h1 | h2
    · rw [List.contains_iff_mem.2 h1]
      exact Bool.true_or _
    · rw [List.contains_iff_mem.2 h2]
      exact Bool.or_true _

/-- THE FIRST-BLOCK DICHOTOMY (pointwise tables).  LABEL: NEW. -/
theorem op114_n4_first_block_dichotomy_pt (s k m : Nat) (hs : 1 ≤ s) (S F : List Nat)
    (hS : ∀ r ∈ S, ∀ j, j ≤ s → op114_n4_firstGateB s k r j = false)
    (hF : ∀ r ∈ F, ∃ j, j ≤ s ∧ op114_n4_firstGateB s k r j = true)
    (hpart : ∀ r, r < 3^(s+1) → r ∈ S ∨ r ∈ F) :
    GSTOmegaBadPrefix s k m (s+1) ↔ m % 3^(s+1) ∈ S := by
  have hmodlt : m % 3^(s+1) < 3^(s+1) := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  constructor
  · intro hbad
    rcases hpart (m % 3^(s+1)) hmodlt with h1 | h2
    · exact h1
    · obtain ⟨j, hjle, hj⟩ := hF _ h2
      have h0 : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 :=
        (op114_n4_gate_iff_firstGateB s k m j hs hjle).2 hj
      exact absurd h0 ((op114_r6_badPrefix_iff s k m (s+1)).1 hbad j (by omega))
  · intro hm
    rw [op114_r6_badPrefix_iff]
    intro j hj h0
    have hjle : j ≤ s := by omega
    have hgate := (op114_n4_gate_iff_firstGateB s k m j hs hjle).1 h0
    rw [hS (m % 3^(s+1)) hm j hjle] at hgate
    exact Bool.noConfusion hgate

/-- THE FIRST-BLOCK DICHOTOMY (decided tables).  LABEL: NEW. -/
theorem op114_n4_first_block_dichotomy (s k m : Nat) (hs : 1 ≤ s) (S F : List Nat)
    (hS : S.all (fun r => (List.range (s+1)).all (fun j => op114_n4_firstGateB s k r j = false)) = true)
    (hF : F.all (fun r => (List.range (s+1)).any (fun j => op114_n4_firstGateB s k r j)) = true)
    (hpart : (List.range (3^(s+1))).all (fun r => S.contains r || F.contains r) = true) :
    GSTOmegaBadPrefix s k m (s+1) ↔ m % 3^(s+1) ∈ S :=
  op114_n4_first_block_dichotomy_pt s k m hs S F ((op114_n4_survivors_iff s k S).1 hS)
    ((op114_n4_forced_iff s k F).1 hF) ((op114_n4_partition_iff s S F).1 hpart)

/-- THE FIRST-BLOCK GATE DICHOTOMY (decided tables, disjoint): the first block of `m` contains a Happy Gate exactly
when the class of `m` is in `F`.  LABEL: NEW. -/
theorem op114_n4_first_gate_dichotomy (s k m : Nat) (hs : 1 ≤ s) (S F : List Nat)
    (hS : S.all (fun r => (List.range (s+1)).all (fun j => op114_n4_firstGateB s k r j = false)) = true)
    (hF : F.all (fun r => (List.range (s+1)).any (fun j => op114_n4_firstGateB s k r j)) = true)
    (hpart : (List.range (3^(s+1))).all (fun r => S.contains r || F.contains r) = true)
    (hdisj : S.all (fun r => F.contains r = false) = true) :
    (∃ j, j ≤ s ∧ GSTOmegaGatePolynomial (gstOmega s k m j) = 0) ↔ m % 3^(s+1) ∈ F := by
  have hmodlt : m % 3^(s+1) < 3^(s+1) := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  constructor
  · rintro ⟨j, hjle, h0⟩
    rcases ((op114_n4_partition_iff s S F).1 hpart) (m % 3^(s+1)) hmodlt with h1 | h2
    · exact absurd ((op114_r6_badPrefix_iff s k m (s+1)).1
        (op114_n4_badPrefix_of_survivors s k m hs S h1 hS) j (by omega))
        (fun h => h h0)
    · exact h2

  · intro hm
    exact op114_n4_gate_of_forced s k m hs F hm hF

/-! ## §1 The window bridge: the parent pair at ANY index from small powers -/

/-- Window of the child: `gstNavigationConstant t r % 3^N` computed from the small power `4^(3^t) % 3^(t+1+N)`
raised to the `r`-th power — no power of four above `4^(3^t)` is ever built. -/
def op114_n4_winT (t r N : Nat) : Nat :=
  ((4 ^ 3 ^ t % 3 ^ (t + 1 + N)) ^ r % 3 ^ (t + 1 + N) - 1) / 3 ^ (t + 1)

/-- The child window is the child's residue: `Q(t, r) % 3^N = winT t r N`.  Ingredients: `gst_orthogonal_origin_fingerprint`
(L5275: the power's residue encodes `Q % 3^N`), `Nat.pow_mul` / `Nat.pow_mod` (the lane's exponent split).
LABEL: NEW. -/
theorem op114_n4_winT_eq (t r N : Nat) (ht : 1 ≤ t) :
    gstNavigationConstant t r % 3 ^ N = op114_n4_winT t r N := by
  have hfp := gst_orthogonal_origin_fingerprint t r N ht
  have hq : gstNavigationConstant t r % 3 ^ N < 3 ^ N :=
    Nat.mod_lt (gstNavigationConstant t r) (Nat.pow_pos (by decide : 0 < 3))
  have hM : 3 ^ (t + 1 + N) = 3 ^ (t + 1) * 3 ^ N := Nat.pow_add 3 (t + 1) N
  have hlt : 1 + 3 ^ (t + 1) * (gstNavigationConstant t r % 3 ^ N) < 3 ^ (t + 1 + N) := by
    rw [hM]
    have h := Nat.mul_le_mul (Nat.le_refl (3 ^ (t + 1)))
      (show gstNavigationConstant t r % 3 ^ N + 1 ≤ 3 ^ N by omega)
    calc 1 + 3 ^ (t + 1) * (gstNavigationConstant t r % 3 ^ N)
        < 3 ^ (t + 1) * (gstNavigationConstant t r % 3 ^ N + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          have hpos : 0 < 3 ^ (t + 1) := Nat.pow_pos (by decide)
          omega
      _ ≤ 3 ^ (t + 1) * 3 ^ N := h
  rw [Nat.mod_eq_of_lt hlt] at hfp
  have hpow : 4 ^ (3 ^ t * r) % 3 ^ (t + 1 + N) =
      (4 ^ 3 ^ t % 3 ^ (t + 1 + N)) ^ r % 3 ^ (t + 1 + N) := by
    rw [Nat.pow_mul, Nat.pow_mod (4 ^ 3 ^ t) r (3 ^ (t + 1 + N))]
  rw [hpow] at hfp
  have hsub : (4 ^ 3 ^ t % 3 ^ (t + 1 + N)) ^ r % 3 ^ (t + 1 + N) - 1 =
      3 ^ (t + 1) * (gstNavigationConstant t r % 3 ^ N) := by
    rw [hfp]
    exact Nat.add_sub_cancel_left _ _
  rw [op114_n4_winT, hsub, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 3))]

/-- Window of the affine product `X = c s / 3^k + 4^(3^s) * Q(s+k, r)` modulo `3^N`. -/
def op114_n4_winX (s k r N : Nat) : Nat :=
  (c s / 3 ^ k % 3 ^ N + (4 ^ 3 ^ s % 3 ^ N * op114_n4_winT (s + k) r N) % 3 ^ N) % 3 ^ N

/-- The affine window is the residue of `X`.  LABEL: NEW. -/
theorem op114_n4_winX_eq (s k r N : Nat) (hs : 1 ≤ s) :
    (c s / 3 ^ k + 4 ^ 3 ^ s * gstNavigationConstant (s + k) r) % 3 ^ N = op114_n4_winX s k r N := by
  have h1 : (c s / 3 ^ k + 4 ^ 3 ^ s * gstNavigationConstant (s + k) r) % 3 ^ N =
      (c s / 3 ^ k % 3 ^ N + (4 ^ 3 ^ s % 3 ^ N * (gstNavigationConstant (s + k) r % 3 ^ N)) % 3 ^ N) % 3 ^ N := by
    rw [Nat.add_mod, Nat.mul_mod]
  rw [h1, op114_n4_winT_eq (s + k) r N (by omega), op114_n4_winX]

/-- THE WINDOW BRIDGE.  At every index `j` — the second and later blocks included — the parent pair of the orbit of the
class representative `r` is read from the window `winX s k r (j+1)`: the digit is the `j`-th ternary digit of the
window and the carry is the bridge-seeded affine carry.  Ingredients: `digit_identity` L3958, `gstAffineMulCarry`
L6777, §1 windows.  LABEL: NEW. -/
theorem op114_n4_pair_window (s k r j : Nat) (hs : 1 ≤ s) :
    (gstOmega s k r j).parentDigit = op114_n4_winX s k r (j + 1) / 3 ^ j % 3 ∧
      (gstOmega s k r j).parentCarry =
        ((4 * (c s % 3 ^ k)) / 3 ^ k + 4 * (op114_n4_winX s k r (j + 1) % 3 ^ j)) / 3 ^ j := by
  have hd : (gstOmega s k r j).parentDigit =
      gstDigit (c s / 3 ^ k + 4 ^ 3 ^ s * gstNavigationConstant (s + k) r) j := rfl
  have hC : (gstOmega s k r j).parentCarry =
      gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k)
        (c s / 3 ^ k + 4 ^ 3 ^ s * gstNavigationConstant (s + k) r) j := rfl
  have hdvd : 3 ^ j ∣ 3 ^ (j + 1) := ⟨3, (Nat.pow_succ 3 j).symm⟩
  have hx : (c s / 3 ^ k + 4 ^ 3 ^ s * gstNavigationConstant (s + k) r) % 3 ^ j =
      op114_n4_winX s k r (j + 1) % 3 ^ j := by
    rw [← Nat.mod_mod_of_dvd _ hdvd, op114_n4_winX_eq s k r (j + 1) hs]
  have hd2 : gstDigit (c s / 3 ^ k + 4 ^ 3 ^ s * gstNavigationConstant (s + k) r) j =
      (c s / 3 ^ k + 4 ^ 3 ^ s * gstNavigationConstant (s + k) r) % 3 ^ (j + 1) / 3 ^ j % 3 :=
    digit_identity _ j
  rw [hd, hC, hd2, op114_n4_winX_eq s k r (j + 1) hs]
  constructor
  · rfl
  · show ((4 * (c s % 3 ^ k)) / 3 ^ k +
      4 * ((c s / 3 ^ k + 4 ^ 3 ^ s * gstNavigationConstant (s + k) r) % 3 ^ j)) / 3 ^ j = _
    rw [hx]

/-- The Happy-cell predicate read on the window. -/
def op114_n4_winHappy (s k r j : Nat) : Prop :=
  op114_n4_winX s k r (j + 1) / 3 ^ j % 3 = 2 ∧
    (((4 * (c s % 3 ^ k)) / 3 ^ k + 4 * (op114_n4_winX s k r (j + 1) % 3 ^ j)) / 3 ^ j = 0 ∨
      ((4 * (c s % 3 ^ k)) / 3 ^ k + 4 * (op114_n4_winX s k r (j + 1) % 3 ^ j)) / 3 ^ j = 3)

instance (s k r j : Nat) : Decidable (op114_n4_winHappy s k r j) := by
  unfold op114_n4_winHappy
  infer_instance

/-- Boolean gate flag on the window. -/
def op114_n4_winGateB (s k r j : Nat) : Bool := decide (op114_n4_winHappy s k r j)

/-- THE WINDOW GATE BRIDGE.  At every index `j` the Ω∞ gate of `gstOmega s k m j` vanishes exactly when the window of
the class representative `m % 3^(j+1)` is a Happy cell.  Ingredients: R6 locality (L2), the window bridge,
`gst_omega_gate_polynomial_zero_iff` L6943.  LABEL: NEW. -/
theorem op114_n4_gate_iff_winGateB (s k m j : Nat) (hs : 1 ≤ s) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔ op114_n4_winGateB s k (m % 3 ^ (j + 1)) j = true := by
  have hloc : m % 3 ^ (j + 1) = (m % 3 ^ (j + 1)) % 3 ^ (j + 1) := (Nat.mod_mod m _).symm
  obtain ⟨hd, hC⟩ := op114_n4_pair_window s k (m % 3 ^ (j + 1)) j hs
  rw [gst_omega_gate_polynomial_zero_iff, op114_n4_winGateB, decide_eq_true_iff,
    op114_r6_local_digit s k m (m % 3 ^ (j + 1)) j hs hloc,
    op114_r6_local_carry s k m (m % 3 ^ (j + 1)) j hs hloc, hd, hC]
  exact Iff.rfl


/-! ## §1b The window dichotomy: `L` indices of the orbit are a table over the classes mod `3^L` -/

/-- LABEL: NEW. -/
theorem op114_n4_win_survivors_iff (s k L : Nat) (S : List Nat) :
    S.all (fun r => (List.range L).all (fun j => op114_n4_winGateB s k (r % 3^(j+1)) j = false)) = true ↔
      ∀ r ∈ S, ∀ j, j < L → op114_n4_winGateB s k (r % 3^(j+1)) j = false := by
  constructor
  · intro h r hr j hj
    exact of_decide_eq_true ((List.all_eq_true).1 ((List.all_eq_true).1 h r hr) j (List.mem_range.2 hj))
  · intro h
    exact (List.all_eq_true).2 (fun r hr => (List.all_eq_true).2 (fun j hj => decide_eq_true_iff.2 (h r hr j (List.mem_range.1 hj))))

/-- LABEL: NEW. -/
theorem op114_n4_win_forced_iff (s k L : Nat) (F : List Nat) :
    F.all (fun r => (List.range L).any (fun j => op114_n4_winGateB s k (r % 3^(j+1)) j)) = true ↔
      ∀ r ∈ F, ∃ j, j < L ∧ op114_n4_winGateB s k (r % 3^(j+1)) j = true := by
  constructor
  · intro h r hr
    obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.1 ((List.all_eq_true).1 h r hr)
    exact ⟨j, List.mem_range.1 hjmem, hj⟩
  · intro h
    refine (List.all_eq_true).2 (fun r hr => List.any_eq_true.2 ?_)
    obtain ⟨j, hjL, hj⟩ := h r hr
    exact ⟨j, List.mem_range.2 hjL, hj⟩

/-- LABEL: NEW. -/
theorem op114_n4_win_partition_iff (L : Nat) (S F : List Nat) :
    (List.range (3^L)).all (fun r => S.contains r || F.contains r) = true ↔
      ∀ r, r < 3^L → r ∈ S ∨ r ∈ F := by
  constructor
  · intro h r hr
    rcases Bool.or_eq_true_iff.1 ((List.all_eq_true).1 h r (List.mem_range.2 hr)) with h1 | h2
    · exact Or.inl (List.contains_iff_mem.1 h1)
    · exact Or.inr (List.contains_iff_mem.1 h2)
  · intro h
    refine (List.all_eq_true).2 (fun r hr => ?_)
    rcases h r (List.mem_range.1 hr) with h1 | h2
    · rw [List.contains_iff_mem.2 h1]
      exact Bool.true_or _
    · rw [List.contains_iff_mem.2 h2]
      exact Bool.or_true _

/-- THE WINDOW DICHOTOMY (pointwise).  `L` indices of the orbit of `m` are all bad exactly when the class
`m % 3^L` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_window_dichotomy_pt (s k m L : Nat) (hs : 1 ≤ s) (S F : List Nat)
    (hS : ∀ r ∈ S, ∀ j, j < L → op114_n4_winGateB s k (r % 3^(j+1)) j = false)
    (hF : ∀ r ∈ F, ∃ j, j < L ∧ op114_n4_winGateB s k (r % 3^(j+1)) j = true)
    (hpart : ∀ r, r < 3^L → r ∈ S ∨ r ∈ F) :
    GSTOmegaBadPrefix s k m L ↔ m % 3^L ∈ S := by
  have hmodlt : m % 3^L < 3^L := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  have hrep : ∀ j, j < L → m % 3^(j+1) = (m % 3^L) % 3^(j+1) :=
    fun j hj => op114_r6_residue_mod m L (j+1) (Nat.succ_le_of_lt hj)
  constructor
  · intro hbad
    rcases hpart (m % 3^L) hmodlt with h1 | h2
    · exact h1
    · obtain ⟨j, hjL, hj⟩ := hF _ h2
      have h0 : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := by
        rw [op114_n4_gate_iff_winGateB s k m j hs, hrep j hjL]
        exact hj
      exact absurd h0 ((op114_r6_badPrefix_iff s k m L).1 hbad j hjL)
  · intro hm
    rw [op114_r6_badPrefix_iff]
    intro j hj h0
    have hgate := (op114_n4_gate_iff_winGateB s k m j hs).1 h0
    rw [hrep j hj, hS (m % 3^L) hm j hj] at hgate
    exact Bool.noConfusion hgate

/-- THE WINDOW DICHOTOMY (decided tables).  LABEL: NEW. -/
theorem op114_n4_window_dichotomy (s k m L : Nat) (hs : 1 ≤ s) (S F : List Nat)
    (hS : S.all (fun r => (List.range L).all (fun j => op114_n4_winGateB s k (r % 3^(j+1)) j = false)) = true)
    (hF : F.all (fun r => (List.range L).any (fun j => op114_n4_winGateB s k (r % 3^(j+1)) j)) = true)
    (hpart : (List.range (3^L)).all (fun r => S.contains r || F.contains r) = true) :
    GSTOmegaBadPrefix s k m L ↔ m % 3^L ∈ S :=
  op114_n4_window_dichotomy_pt s k m L hs S F ((op114_n4_win_survivors_iff s k L S).1 hS)
    ((op114_n4_win_forced_iff s k L F).1 hF) ((op114_n4_win_partition_iff L S F).1 hpart)

/-- THE WINDOW GATE DICHOTOMY (decided tables): some index below `L` is a Happy Gate exactly when the class of `m`
is in `F`.  LABEL: NEW. -/
theorem op114_n4_window_gate_dichotomy (s k m L : Nat) (hs : 1 ≤ s) (S F : List Nat)
    (hS : S.all (fun r => (List.range L).all (fun j => op114_n4_winGateB s k (r % 3^(j+1)) j = false)) = true)
    (hF : F.all (fun r => (List.range L).any (fun j => op114_n4_winGateB s k (r % 3^(j+1)) j)) = true)
    (hpart : (List.range (3^L)).all (fun r => S.contains r || F.contains r) = true) :
    (∃ j, j < L ∧ GSTOmegaGatePolynomial (gstOmega s k m j) = 0) ↔ m % 3^L ∈ F := by
  have hmodlt : m % 3^L < 3^L := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  constructor
  · rintro ⟨j, hjL, h0⟩
    have hj1 : j + 1 ≤ L := by omega
    rcases ((op114_n4_win_partition_iff L S F).1 hpart) (m % 3^L) hmodlt with h1 | h2
    · have hgate := (op114_n4_gate_iff_winGateB s k m j hs).1 h0
      have hrep : m % 3 ^ (j + 1) = (m % 3^L) % 3 ^ (j + 1) := op114_r6_residue_mod m L (j+1) (Nat.succ_le_of_lt hjL)
      rw [hrep, (op114_n4_win_survivors_iff s k L S).1 hS _ h1 j hjL] at hgate
      exact absurd hgate (fun h => Bool.noConfusion h)
    · exact h2
  · intro hm
    obtain ⟨j, hjL, hj⟩ := (op114_n4_win_forced_iff s k L F).1 hF _ hm
    refine ⟨j, hjL, ?_⟩
    have hrep : m % 3 ^ (j + 1) = (m % 3 ^ L) % 3 ^ (j + 1) := op114_r6_residue_mod m L (j+1) (Nat.succ_le_of_lt hjL)
    rw [op114_n4_gate_iff_winGateB s k m j hs, hrep]
    exact hj


/-! ## §4 Uniform charts, Boss's numerology restated, and the 6^k alignment verdict -/

/-- UNIFORM CHARTS.  Once `4 * c s < 3^k` the bridge seed vanishes (`z = 0`, `δ = 0`) and the first block is the
plain digit/carry pair of the linear odometer `m * c s`.  Ingredients: R6 `op114_r6_first_block_digit` /
`op114_r6_first_block_carry`.  LABEL: NEW. -/
theorem op114_n4_uniform_pair (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hk : 4 * c s < 3 ^ k) :
    (gstOmega s k m j).parentDigit = gstDigit (m * c s) j ∧
      (gstOmega s k m j).parentCarry = gstCarry (m * c s) j := by
  have hclt : c s < 3 ^ k := by omega
  rw [op114_r6_first_block_digit s k m j hs hj, op114_r6_first_block_carry s k m j hs hj,
    Nat.div_eq_of_lt hclt, Nat.mod_eq_of_lt hclt, Nat.div_eq_of_lt hk, Nat.zero_add]
  constructor
  · rfl
  · simp only [gstAffineMulCarry, gstCarry, Nat.zero_add]

/-- The first-block gate flag of every uniform chart `k` is the flag of the chart at the threshold.  LABEL: NEW. -/
theorem op114_n4_firstGateB_uniform (s k k' r j : Nat) (hs : 1 ≤ s) (hj : j ≤ s)
    (hk : 4 * c s < 3 ^ k) (hk' : 4 * c s < 3 ^ k') :
    op114_n4_firstGateB s k r j = op114_n4_firstGateB s k' r j := by
  have h1 : GSTOmegaGatePolynomial (gstOmega s k r j) = 0 ↔ op114_n4_happy (op114_n4_odom s k r) (k + j) :=
    (op114_r6_first_block_gate_zero_iff s k r j hs hj).trans Iff.rfl
  have h1' : GSTOmegaGatePolynomial (gstOmega s k' r j) = 0 ↔ op114_n4_happy (op114_n4_odom s k' r) (k' + j) :=
    (op114_r6_first_block_gate_zero_iff s k' r j hs hj).trans Iff.rfl
  have hu : GSTOmegaGatePolynomial (gstOmega s k r j) = 0 ↔ op114_n4_happy (r * c s) j := by
    rw [gst_omega_gate_polynomial_zero_iff]
    obtain ⟨hd, hC⟩ := op114_n4_uniform_pair s k r j hs hj hk
    rw [hd, hC]
    exact Iff.rfl
  have hu' : GSTOmegaGatePolynomial (gstOmega s k' r j) = 0 ↔ op114_n4_happy (r * c s) j := by
    rw [gst_omega_gate_polynomial_zero_iff]
    obtain ⟨hd, hC⟩ := op114_n4_uniform_pair s k' r j hs hj hk'
    rw [hd, hC]
    exact Iff.rfl
  exact decide_eq_decide.2 ((h1.symm.trans hu).trans (hu'.symm.trans h1'))

/-- BRIDGE SIGNATURE of the cascade c-tower: `c s ≡ 7 (mod 9)` (7 = 21₃) for every `s ≥ 1`.
LABEL: RESTATEMENT of `c_mod9` (ErdosTernary2.lean L424). -/
theorem op114_n4_c_mod9 (s : Nat) (hs : 1 ≤ s) : c s % 9 = 7 := c_mod9 s hs

/-- Stable c-tower residues at depth 3 and 4 (the first-block odometers of the charts `s = 3`, `s = 4`).
LABEL: RESTATEMENT of `c_mod81_stable` (L3061) and `c_mod243_stable` (L3086). -/
theorem op114_n4_c_mod81 (s : Nat) (hs : 3 ≤ s) : c s % 81 = 16 := c_mod81_stable s hs

/-- LABEL: RESTATEMENT of `c_mod243_stable` (L3086). -/
theorem op114_n4_c_mod243 (s : Nat) (hs : 4 ≤ s) : c s % 243 = 178 := c_mod243_stable s hs

/-- MOD-35 PHASE QUOTIENT (Boss, DC:50-55): the multiplier `A_s = 4^(3^s)` of the affine product is `29 ≡ −6 (mod 35)`
for every `s ≥ 1`.  LABEL: RESTATEMENT of MY13 `my13_A_mod35`. -/
theorem op114_n4_A_mod35 (s : Nat) (hs : 1 ≤ s) : 4 ^ 3 ^ s % 35 = 29 := my13_A_mod35 s hs

/-- The c-tower cycle modulo 35: `c_s mod 35 ∈ {7, 14, 28, 21}`, period four.  LABEL: RESTATEMENT of MY13
`my13_c_residues`, `my13_c_period`. -/
theorem op114_n4_c_cycle (s : Nat) (hs : 1 ≤ s) :
    c s % 35 = 7 ∨ c s % 35 = 14 ∨ c s % 35 = 28 ∨ c s % 35 = 21 := my13_c_residues s hs

/-- LABEL: RESTATEMENT of MY13 `my13_c_period`. -/
theorem op114_n4_c_period (s : Nat) (hs : 1 ≤ s) : c (s + 4) % 35 = c s % 35 := my13_c_period s hs

/-- Parent residue `H ≡ 23 (mod 35)` for the odd (prefix-one) child.  LABEL: RESTATEMENT of MY13 `my13_H_odd`. -/
theorem op114_n4_H_23 (s r : Nat) (hs : 1 ≤ s) : my13H s (2 * r + 1) % 35 = 23 := my13_H_odd s r hs

/-- Complete mod-35 classification: `Q_s(b) ≡ 0 (mod 35)` for even `b`, `Q_s(b) ≡ c_s (mod 35)` for odd `b`.
LABEL: RESTATEMENT of MY13 `my13_nav_classification`. -/
theorem op114_n4_nav_classification (s : Nat) (hs : 1 ≤ s) (b : Nat) :
    gstNavigationConstant s (2 * b) % 35 = 0 ∧
      gstNavigationConstant s (2 * b + 1) % 35 = c s % 35 := my13_nav_classification s hs b

/-- UNIVERSAL ORIGIN MODULUS THEOREM (Boss, DC:63-64): `Q_t(b) mod Q_t(m) = Q_t(b mod m)` for every `m`.
LABEL: RESTATEMENT of MY11 `op114_my11_origin_modulus_all` (ET `gst_canonical_origin_modulusS`). -/
theorem op114_n4_origin_modulus (s b m : Nat) :
    gstNavigationConstant s b % gstNavigationConstant s m =
      gstNavigationConstant s (b % m) % gstNavigationConstant s m :=
  op114_my11_origin_modulus_all s b m

/-- The same law at the alignment point `m = 6^k` (DC: the canonical finite-origin coordinates `Q_t(b) mod Q_t(6^k)`).
LABEL: RESTATEMENT of MY11 `op114_my11_origin_modulus_all` at `m = 6^k`. -/
theorem op114_n4_origin_modulus_6k (s b k : Nat) :
    gstNavigationConstant s b % gstNavigationConstant s (6 ^ k) =
      gstNavigationConstant s (b % 6 ^ k) % gstNavigationConstant s (6 ^ k) :=
  op114_my11_origin_modulus_all s b (6 ^ k)

/-- MOD-27 CYLINDER (Boss, DC:138-152): `b ≡ 13 (mod 27)` ⇒ `Q_s(b) ≡ 19 (mod 27)` for `s ≥ 2`.
LABEL: RESTATEMENT of S3 `op114_s3_navigation_constant_thirteen_mod27`. -/
theorem op114_n4_cylinder (s : Nat) (hs : 2 ≤ s) : gstNavigationConstant s 13 % 27 = 19 :=
  op114_s3_navigation_constant_thirteen_mod27 s hs

/-- THE CYLINDER CLASS IS IN THE FORCING TABLES.  For every `s ≥ 2` the chart `(s,1)` classes `m ≡ 4 (mod 9)`
(the child origin with `1 + 3m ≡ 13 (mod 27)`) have a NULL Happy Gate at Ω∞ index 1 — parent position two.
LABEL: NEW (S3 cylinder + `op114_s3_class_mod27` + `gst_omega_parent_projection` L6925). -/
theorem op114_n4_cylinder_forces (s m : Nat) (hs : 2 ≤ s) (hm : m % 9 = 4) :
    (gstOmega s 1 m 1).parentDigit = 2 ∧ (gstOmega s 1 m 1).parentCarry = 0 := by
  have hmd : m % 9 + 9 * (m / 9) = m := Nat.mod_add_div m 9
  have h3 : 1 + 3 * m = 1 + 3 * (m % 9) + 27 * (m / 9) := by
    calc 1 + 3 * m = 1 + 3 * (m % 9 + 9 * (m / 9)) := by rw [hmd]
      _ = 1 + (3 * (m % 9) + 3 * (9 * (m / 9))) := by rw [Nat.mul_add]
      _ = 1 + (3 * (m % 9) + 3 * 9 * (m / 9)) := by rw [← Nat.mul_assoc]
      _ = 1 + 3 * (m % 9) + 27 * (m / 9) := by rw [Nat.add_assoc]
  have hb : (1 + 3 ^ 1 * m) % 27 = 13 := by
    rw [Nat.pow_one, h3, Nat.add_mul_mod_self_left, Nat.add_mod, hm]
    try decide
  obtain ⟨hd, hC⟩ := gst_omega_parent_projection s 1 m 1 (by omega)
  have h27 : gstNavigationConstant s (1 + 3 ^ 1 * m) % 27 = 19 := by
    rw [op114_s3_class_mod27 s _ (by omega), hb]
    exact op114_s3_navigation_constant_thirteen_mod27 s hs
  have hdvd : (9 : Nat) ∣ 27 := ⟨3, by decide⟩
  rw [← hd, ← hC]
  constructor
  · show gstNavigationConstant s (1 + 3 ^ 1 * m) / 9 % 3 = 2
    try rw [show (9 : Nat) = 3 ^ 2 by decide]
    rw [digit_identity _ 2, h27]
    try rfl
  · show (4 * (gstNavigationConstant s (1 + 3 ^ 1 * m) % 9)) / 9 = 0
    rw [← Nat.mod_mod_of_dvd _ hdvd, h27]
    try rfl

/-- THE CYLINDER CLASS IS FORCED OUT.  LABEL: NEW (`op114_n4_cylinder_forces` + L6943). -/
theorem op114_n4_cylinder_gate (s m : Nat) (hs : 2 ≤ s) (hm : m % 9 = 4) :
    GSTOmegaGatePolynomial (gstOmega s 1 m 1) = 0 := by
  obtain ⟨h1, h2⟩ := op114_n4_cylinder_forces s m hs hm
  exact (gst_omega_gate_polynomial_zero_iff _).2 ⟨h1, Or.inl h2⟩

/-- PHASE INVISIBILITY.  Every mod-35 phase meets every first-block class: for every `m` and `φ < 35` there is `m'`
with `m' ≡ m (mod 3^(s+1))` and `m' ≡ φ (mod 35)` (`3 · 12 = 36 ≡ 1 (mod 35)`).  With the first-block dichotomy
(the verdict is a function of `m % 3^(s+1)`) this says Boss's mod-35 phase never enters the block forcing.
LABEL: NEW. -/
theorem op114_n4_phase_invisible (s m φ : Nat) (hφ : φ < 35) :
    ∃ m', m' % 3^(s+1) = m % 3^(s+1) ∧ m' % 35 = φ := by
  have h36 : (3^(s+1) * 12^(s+1)) % 35 = 1 := by
    rw [← mul_pow_local 3 12 (s+1), Nat.pow_mod, show (36 : Nat) % 35 = 1 from by decide, Nat.one_pow, Nat.mod_eq_of_lt (by decide : (1:Nat) < 35)]
  have hlt : m % 35 < 35 := Nat.mod_lt m (by decide)
  refine ⟨m + 3^(s+1) * (12^(s+1) * ((φ + 35 - m % 35) % 35)), ?_, ?_⟩
  · exact Nat.add_mul_mod_self_left m _ _
  · have h1 : 3^(s+1) * (12^(s+1) * ((φ + 35 - m % 35) % 35)) =
        3^(s+1) * 12^(s+1) * ((φ + 35 - m % 35) % 35) := by ac_rfl
    rw [Nat.add_mod, h1, Nat.mul_mod, h36, Nat.one_mul, Nat.mod_mod]
    omega

/-- THE 6^k ALIGNMENT, positive half.  For `k ≥ s + 1` the first-block verdict is a function of the mixed-radix
coordinate `m mod 6^k` — but only through its 3-world coordinate `m mod 3^(s+1)` (R6 locality).
LABEL: NEW (R6 `op114_r6_badPrefix_congr` + `mul_pow_local`). -/
theorem op114_n4_verdict_mod_6k (s k m m' : Nat) (hs : 1 ≤ s) (hk : s + 1 ≤ k)
    (h : m % 6 ^ k = m' % 6 ^ k) :
    GSTOmegaBadPrefix s k m (s+1) ↔ GSTOmegaBadPrefix s k m' (s+1) := by
  refine op114_r6_badPrefix_congr s k m m' (s+1) hs ?_
  obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 3 (show s + 1 ≤ k by omega)
  have hdvd : 3^(s+1) ∣ 6 ^ k := by
    refine ⟨2 ^ k * d, ?_⟩
    calc 6 ^ k = (2 * 3) ^ k := rfl
      _ = 2 ^ k * 3 ^ k := mul_pow_local 2 3 k
      _ = 2 ^ k * (3^(s+1) * d) := by rw [hd]
      _ = 3^(s+1) * (2 ^ k * d) := by ac_rfl
  rw [← Nat.mod_mod_of_dvd m hdvd, h, Nat.mod_mod_of_dvd m' hdvd]

/-! ## §2 THE FORCING TABLES (kernel-decided): first block of every world chart, two blocks of the world `s = 1` -/

/-- FIRST-BLOCK SURVIVOR CLASSES `op114_n4_S1 s k`: the classes `m mod 3^(s+1)` (all of them, the 3-divisible ones
included) whose parent orbit is bad at every index `0..s` of the chart `(s,k)`; computed by the window model and
certified below by the kernel (`op114_n4_S1_all_*`, `op114_n4_partition_*`).  `op114_n4_F1 s k` is the complementary
list of FORCED-OUT classes (a Happy Gate somewhere in the first block).  LABEL: NEW (data; theorems below). -/
def op114_n4_S1 : Nat → Nat → List Nat
  | 1, 1 => [0, 1, 2, 3, 4, 5, 8]
  | 1, 2 => [0, 1, 3, 4, 6, 7]
  | 1, 3 => [0, 1, 2, 3, 4, 7, 8]
  | 1, 4 => [0, 1, 3, 4, 7]
  | 2, 1 => [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 23, 24, 26]
  | 2, 2 => [2, 6, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26]
  | 2, 3 => [2, 3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25]
  | 2, 4 => [1, 2, 4, 5, 7, 8, 10, 13, 17, 20, 22, 23, 25, 26]
  | 3, 1 => [0, 1, 2, 5, 6, 7, 9, 10, 14, 15, 17, 19, 20, 24, 25, 26, 29, 34, 36, 41, 44, 45, 46, 50, 51, 53, 54, 55, 56, 59, 60, 61, 63, 64, 68, 69, 71, 72, 73, 74, 77, 78, 79, 80]
  | 3, 2 => [0, 2, 5, 12, 15, 17, 20, 21, 24, 26, 27, 29, 30, 32, 35, 39, 42, 44, 45, 47, 48, 50, 51, 53, 54, 56, 57, 59, 62, 66, 69, 71, 72, 74, 77, 78]
  | 3, 3 => [0, 4, 5, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 31, 32, 34, 36, 37, 41, 42, 43, 46, 51, 53, 58, 61, 62, 63, 67, 68, 70, 71, 72, 73, 76, 77, 78, 80]
  | 3, 4 => [3, 6, 8, 9, 12, 14, 17, 21, 24, 26, 27, 30, 32, 33, 35, 36, 39, 41, 44, 48, 51, 53, 54, 59, 60, 63, 68, 75, 78, 80]
  | 3, 5 => [1, 2, 3, 7, 8, 10, 11, 12, 13, 16, 17, 18, 20, 21, 25, 26, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 47, 48, 52, 53, 55, 57, 58, 62, 63, 64, 67, 72, 74, 79]
  | 3, 6 => [1, 4, 6, 7, 12, 13, 16, 21, 28, 31, 33, 37, 40, 42, 43, 46, 48, 51, 55, 58, 60, 61, 64, 66, 67, 69, 70, 73, 75, 78]
  | 3, 7 => [2, 4, 7, 11, 14, 16, 17, 20, 22, 23, 25, 26, 29, 31, 34, 38, 41, 43, 44, 49, 50, 53, 58, 65, 68, 70, 74, 77, 79, 80]
  | 2, 10 => [0, 1, 3, 4, 7, 9, 12, 16, 19, 21, 22, 25]
  | 3, 32 => [0, 1, 3, 4, 7, 9, 12, 16, 19, 21, 22, 27, 28, 31, 36, 43, 46, 48, 52, 55, 57, 58, 61, 63, 66, 70, 73, 75, 76, 79]
  | _, _ => []

def op114_n4_F1 : Nat → Nat → List Nat
  | 1, 1 => [6, 7]
  | 1, 2 => [2, 5, 8]
  | 1, 3 => [5, 6]
  | 1, 4 => [2, 5, 6, 8]
  | 2, 1 => [3, 4, 12, 13, 17, 20, 21, 22, 25]
  | 2, 2 => [0, 1, 3, 4, 5, 7, 8, 10, 13, 16, 19, 22, 25]
  | 2, 3 => [0, 1, 4, 9, 10, 18, 19, 23, 26]
  | 2, 4 => [0, 3, 6, 9, 11, 12, 14, 15, 16, 18, 19, 21, 24]
  | 3, 1 => [3, 4, 8, 11, 12, 13, 16, 18, 21, 22, 23, 27, 28, 30, 31, 32, 33, 35, 37, 38, 39, 40, 42, 43, 47, 48, 49, 52, 57, 58, 62, 65, 66, 67, 70, 75, 76]
  | 3, 2 => [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 22, 23, 25, 28, 31, 33, 34, 36, 37, 38, 40, 41, 43, 46, 49, 52, 55, 58, 60, 61, 63, 64, 65, 67, 68, 70, 73, 75, 76, 79, 80]
  | 3, 3 => [1, 2, 3, 6, 11, 12, 20, 21, 25, 28, 29, 30, 33, 35, 38, 39, 40, 44, 45, 47, 48, 49, 50, 52, 54, 55, 56, 57, 59, 60, 64, 65, 66, 69, 74, 75, 79]
  | 3, 4 => [0, 1, 2, 4, 5, 7, 10, 11, 13, 15, 16, 18, 19, 20, 22, 23, 25, 28, 29, 31, 34, 37, 38, 40, 42, 43, 45, 46, 47, 49, 50, 52, 55, 56, 57, 58, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 79]
  | 3, 5 => [0, 4, 5, 6, 9, 14, 15, 19, 22, 23, 24, 27, 32, 33, 41, 42, 46, 49, 50, 51, 54, 56, 59, 60, 61, 65, 66, 68, 69, 70, 71, 73, 75, 76, 77, 78, 80]
  | 3, 6 => [0, 2, 3, 5, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 32, 34, 35, 36, 38, 39, 41, 44, 45, 47, 49, 50, 52, 53, 54, 56, 57, 59, 62, 63, 65, 68, 71, 72, 74, 76, 77, 79, 80]
  | 3, 7 => [0, 1, 3, 5, 6, 8, 9, 10, 12, 13, 15, 18, 19, 21, 24, 27, 28, 30, 32, 33, 35, 36, 37, 39, 40, 42, 45, 46, 47, 48, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 66, 67, 69, 71, 72, 73, 75, 76, 78]
  | 2, 10 => [2, 5, 6, 8, 10, 11, 13, 14, 15, 17, 18, 20, 23, 24, 26]
  | 3, 32 => [2, 5, 6, 8, 10, 11, 13, 14, 15, 17, 18, 20, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 44, 45, 47, 49, 50, 51, 53, 54, 56, 59, 60, 62, 64, 65, 67, 68, 69, 71, 72, 74, 77, 78, 80]
  | _, _ => []

/-- TWO-BLOCK SURVIVOR CLASSES `op114_n4_S2 k` of the world `s = 1`: classes `m mod 81` bad at every index `0..3`
(first block 0..1 and echo block 2..3).  LABEL: NEW (data; theorems below). -/
def op114_n4_S2 : Nat → List Nat
  | 1 => [0, 1, 4, 8, 9, 10, 11, 13, 17, 18, 20, 21, 22, 23, 26, 27, 30, 31, 35, 36, 37, 38, 39, 40, 41, 47, 48, 49, 50, 55, 57, 62, 63, 64, 65, 66, 68, 71, 72, 74, 75, 76, 77, 80]
  | 2 => [0, 6, 7, 9, 10, 13, 16, 19, 21, 22, 24, 25, 27, 30, 33, 34, 36, 37, 39, 43, 46, 48, 49, 51, 52, 57, 60, 61, 63, 64, 66, 67, 73, 75, 76, 78]
  | 3 => [0, 2, 7, 8, 9, 10, 11, 13, 16, 19, 20, 21, 22, 25, 27, 29, 30, 34, 35, 36, 37, 38, 39, 43, 44, 46, 47, 48, 49, 52, 53, 57, 61, 62, 63, 64, 66, 67, 71, 73, 74, 75, 76, 80]
  | 4 => [0, 7, 9, 10, 13, 16, 19, 21, 22, 25, 27, 30, 34, 36, 37, 39, 43, 46, 48, 49, 52, 57, 61, 63, 64, 66, 67, 73, 75, 76]
  | _ => []

def op114_n4_F2 : Nat → List Nat
  | 1 => [2, 3, 5, 6, 7, 12, 14, 15, 16, 19, 24, 25, 28, 29, 32, 33, 34, 42, 43, 44, 45, 46, 51, 52, 53, 54, 56, 58, 59, 60, 61, 67, 69, 70, 73, 78, 79]
  | 2 => [1, 2, 3, 4, 5, 8, 11, 12, 14, 15, 17, 18, 20, 23, 26, 28, 29, 31, 32, 35, 38, 40, 41, 42, 44, 45, 47, 50, 53, 54, 55, 56, 58, 59, 62, 65, 68, 69, 70, 71, 72, 74, 77, 79, 80]
  | 3 => [1, 3, 4, 5, 6, 12, 14, 15, 17, 18, 23, 24, 26, 28, 31, 32, 33, 40, 41, 42, 45, 50, 51, 54, 55, 56, 58, 59, 60, 65, 68, 69, 70, 72, 77, 78, 79]
  | 4 => [1, 2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 17, 18, 20, 23, 24, 26, 28, 29, 31, 32, 33, 35, 38, 40, 41, 42, 44, 45, 47, 50, 51, 53, 54, 55, 56, 58, 59, 60, 62, 65, 68, 69, 70, 71, 72, 74, 77, 78, 79, 80]
  | _ => []

/-- Chart (1,1): the survivor table is kernel-decided (closed numerals `c 1`, `3^1`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_1_1 : (op114_n4_S1 1 1).all (fun r => (List.range 2).all (fun j => op114_n4_firstGateB 1 1 r j = false)) = true := by
  decide
/-- Chart (1,1): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_1_1 : (op114_n4_F1 1 1).all (fun r => (List.range 2).any (fun j => op114_n4_firstGateB 1 1 r j)) = true := by
  decide
/-- Chart (1,1): survivor and forced lists cover all 9 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_1_1 : (List.range 9).all (fun r => (op114_n4_S1 1 1).contains r || (op114_n4_F1 1 1).contains r) = true := by
  decide
theorem op114_n4_disjoint_1_1 : (op114_n4_S1 1 1).all (fun r => (op114_n4_F1 1 1).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (1,1): for every class `r < 9` the Happy-Gate flags of the indices `0..1`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_1_1 : (List.range 9).map (fun r => (List.range 2).map (fun j => op114_n4_firstGateB 1 1 r j)) =
    [[false, false], [false, false], [false, false], [false, false], [false, false], [false, false], [false, true], [false, true], [false, false]] := by
  decide
/-- THE COMPLETE FIRST-BLOCK CELL TABLE of chart (1,1): (digit, carry) of every class at every index.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_cell_table_1_1 : (List.range 9).map (fun r => (List.range 2).map (fun j => (gstDigit (op114_n4_odom 1 1 r) (1 + j), gstCarry (op114_n4_odom 1 1 r) (1 + j)))) =
    [[(2, 1), (0, 3)], [(0, 1), (0, 0)], [(1, 1), (2, 1)], [(2, 1), (1, 3)], [(0, 1), (1, 0)], [(1, 1), (0, 1)], [(2, 1), (2, 3)], [(0, 1), (2, 0)], [(1, 1), (1, 1)]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (1,1): for every `m`, the first block is bad iff the class `m mod 3^2 = m mod 9` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_1_1 (m : Nat) : GSTOmegaBadPrefix 1 1 m 2 ↔ m % 9 ∈ op114_n4_S1 1 1 :=
  op114_n4_first_block_dichotomy 1 1 m (by decide) _ _ op114_n4_S1_all_1_1 op114_n4_F1_any_1_1 op114_n4_partition_1_1
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_1_1 (m : Nat) : (∃ j, j ≤ 1 ∧ GSTOmegaGatePolynomial (gstOmega 1 1 m j) = 0) ↔ m % 9 ∈ op114_n4_F1 1 1 :=
  op114_n4_first_gate_dichotomy 1 1 m (by decide) _ _ op114_n4_S1_all_1_1 op114_n4_F1_any_1_1 op114_n4_partition_1_1 op114_n4_disjoint_1_1

/-- Chart (1,2): the survivor table is kernel-decided (closed numerals `c 1`, `3^2`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_1_2 : (op114_n4_S1 1 2).all (fun r => (List.range 2).all (fun j => op114_n4_firstGateB 1 2 r j = false)) = true := by
  decide
/-- Chart (1,2): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_1_2 : (op114_n4_F1 1 2).all (fun r => (List.range 2).any (fun j => op114_n4_firstGateB 1 2 r j)) = true := by
  decide
/-- Chart (1,2): survivor and forced lists cover all 9 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_1_2 : (List.range 9).all (fun r => (op114_n4_S1 1 2).contains r || (op114_n4_F1 1 2).contains r) = true := by
  decide
theorem op114_n4_disjoint_1_2 : (op114_n4_S1 1 2).all (fun r => (op114_n4_F1 1 2).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (1,2): for every class `r < 9` the Happy-Gate flags of the indices `0..1`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_1_2 : (List.range 9).map (fun r => (List.range 2).map (fun j => op114_n4_firstGateB 1 2 r j)) =
    [[false, false], [false, false], [true, false], [false, false], [false, false], [true, true], [false, false], [false, false], [true, false]] := by
  decide
/-- THE COMPLETE FIRST-BLOCK CELL TABLE of chart (1,2): (digit, carry) of every class at every index.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_cell_table_1_2 : (List.range 9).map (fun r => (List.range 2).map (fun j => (gstDigit (op114_n4_odom 1 2 r) (2 + j), gstCarry (op114_n4_odom 1 2 r) (2 + j)))) =
    [[(0, 3), (0, 1)], [(1, 3), (2, 2)], [(2, 3), (1, 3)], [(0, 3), (1, 1)], [(1, 3), (0, 2)], [(2, 3), (2, 3)], [(0, 3), (2, 1)], [(1, 3), (1, 2)], [(2, 3), (0, 3)]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (1,2): for every `m`, the first block is bad iff the class `m mod 3^2 = m mod 9` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_1_2 (m : Nat) : GSTOmegaBadPrefix 1 2 m 2 ↔ m % 9 ∈ op114_n4_S1 1 2 :=
  op114_n4_first_block_dichotomy 1 2 m (by decide) _ _ op114_n4_S1_all_1_2 op114_n4_F1_any_1_2 op114_n4_partition_1_2
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_1_2 (m : Nat) : (∃ j, j ≤ 1 ∧ GSTOmegaGatePolynomial (gstOmega 1 2 m j) = 0) ↔ m % 9 ∈ op114_n4_F1 1 2 :=
  op114_n4_first_gate_dichotomy 1 2 m (by decide) _ _ op114_n4_S1_all_1_2 op114_n4_F1_any_1_2 op114_n4_partition_1_2 op114_n4_disjoint_1_2

/-- Chart (1,3): the survivor table is kernel-decided (closed numerals `c 1`, `3^3`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_1_3 : (op114_n4_S1 1 3).all (fun r => (List.range 2).all (fun j => op114_n4_firstGateB 1 3 r j = false)) = true := by
  decide
/-- Chart (1,3): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_1_3 : (op114_n4_F1 1 3).all (fun r => (List.range 2).any (fun j => op114_n4_firstGateB 1 3 r j)) = true := by
  decide
/-- Chart (1,3): survivor and forced lists cover all 9 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_1_3 : (List.range 9).all (fun r => (op114_n4_S1 1 3).contains r || (op114_n4_F1 1 3).contains r) = true := by
  decide
theorem op114_n4_disjoint_1_3 : (op114_n4_S1 1 3).all (fun r => (op114_n4_F1 1 3).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (1,3): for every class `r < 9` the Happy-Gate flags of the indices `0..1`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_1_3 : (List.range 9).map (fun r => (List.range 2).map (fun j => op114_n4_firstGateB 1 3 r j)) =
    [[false, false], [false, false], [false, false], [false, false], [false, false], [false, true], [false, true], [false, false], [false, false]] := by
  decide
/-- THE COMPLETE FIRST-BLOCK CELL TABLE of chart (1,3): (digit, carry) of every class at every index.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_cell_table_1_3 : (List.range 9).map (fun r => (List.range 2).map (fun j => (gstDigit (op114_n4_odom 1 3 r) (3 + j), gstCarry (op114_n4_odom 1 3 r) (3 + j)))) =
    [[(0, 1), (0, 0)], [(1, 1), (2, 1)], [(2, 1), (1, 3)], [(0, 1), (1, 0)], [(1, 1), (0, 1)], [(2, 1), (2, 3)], [(0, 1), (2, 0)], [(1, 1), (1, 1)], [(2, 1), (0, 3)]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (1,3): for every `m`, the first block is bad iff the class `m mod 3^2 = m mod 9` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_1_3 (m : Nat) : GSTOmegaBadPrefix 1 3 m 2 ↔ m % 9 ∈ op114_n4_S1 1 3 :=
  op114_n4_first_block_dichotomy 1 3 m (by decide) _ _ op114_n4_S1_all_1_3 op114_n4_F1_any_1_3 op114_n4_partition_1_3
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_1_3 (m : Nat) : (∃ j, j ≤ 1 ∧ GSTOmegaGatePolynomial (gstOmega 1 3 m j) = 0) ↔ m % 9 ∈ op114_n4_F1 1 3 :=
  op114_n4_first_gate_dichotomy 1 3 m (by decide) _ _ op114_n4_S1_all_1_3 op114_n4_F1_any_1_3 op114_n4_partition_1_3 op114_n4_disjoint_1_3

/-- Chart (1,4): the survivor table is kernel-decided (closed numerals `c 1`, `3^4`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_1_4 : (op114_n4_S1 1 4).all (fun r => (List.range 2).all (fun j => op114_n4_firstGateB 1 4 r j = false)) = true := by
  decide
/-- Chart (1,4): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_1_4 : (op114_n4_F1 1 4).all (fun r => (List.range 2).any (fun j => op114_n4_firstGateB 1 4 r j)) = true := by
  decide
/-- Chart (1,4): survivor and forced lists cover all 9 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_1_4 : (List.range 9).all (fun r => (op114_n4_S1 1 4).contains r || (op114_n4_F1 1 4).contains r) = true := by
  decide
theorem op114_n4_disjoint_1_4 : (op114_n4_S1 1 4).all (fun r => (op114_n4_F1 1 4).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (1,4): for every class `r < 9` the Happy-Gate flags of the indices `0..1`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_1_4 : (List.range 9).map (fun r => (List.range 2).map (fun j => op114_n4_firstGateB 1 4 r j)) =
    [[false, false], [false, false], [true, false], [false, false], [false, false], [true, false], [false, true], [false, false], [true, false]] := by
  decide
/-- THE COMPLETE FIRST-BLOCK CELL TABLE of chart (1,4): (digit, carry) of every class at every index.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_cell_table_1_4 : (List.range 9).map (fun r => (List.range 2).map (fun j => (gstDigit (op114_n4_odom 1 4 r) (4 + j), gstCarry (op114_n4_odom 1 4 r) (4 + j)))) =
    [[(0, 0), (0, 0)], [(1, 0), (2, 1)], [(2, 0), (1, 2)], [(0, 0), (1, 0)], [(1, 0), (0, 1)], [(2, 0), (2, 2)], [(0, 0), (2, 0)], [(1, 0), (1, 1)], [(2, 0), (0, 2)]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (1,4): for every `m`, the first block is bad iff the class `m mod 3^2 = m mod 9` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_1_4 (m : Nat) : GSTOmegaBadPrefix 1 4 m 2 ↔ m % 9 ∈ op114_n4_S1 1 4 :=
  op114_n4_first_block_dichotomy 1 4 m (by decide) _ _ op114_n4_S1_all_1_4 op114_n4_F1_any_1_4 op114_n4_partition_1_4
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_1_4 (m : Nat) : (∃ j, j ≤ 1 ∧ GSTOmegaGatePolynomial (gstOmega 1 4 m j) = 0) ↔ m % 9 ∈ op114_n4_F1 1 4 :=
  op114_n4_first_gate_dichotomy 1 4 m (by decide) _ _ op114_n4_S1_all_1_4 op114_n4_F1_any_1_4 op114_n4_partition_1_4 op114_n4_disjoint_1_4

/-- Chart (2,1): the survivor table is kernel-decided (closed numerals `c 2`, `3^1`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_2_1 : (op114_n4_S1 2 1).all (fun r => (List.range 3).all (fun j => op114_n4_firstGateB 2 1 r j = false)) = true := by
  decide
/-- Chart (2,1): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_2_1 : (op114_n4_F1 2 1).all (fun r => (List.range 3).any (fun j => op114_n4_firstGateB 2 1 r j)) = true := by
  decide
/-- Chart (2,1): survivor and forced lists cover all 27 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_2_1 : (List.range 27).all (fun r => (op114_n4_S1 2 1).contains r || (op114_n4_F1 2 1).contains r) = true := by
  decide
theorem op114_n4_disjoint_2_1 : (op114_n4_S1 2 1).all (fun r => (op114_n4_F1 2 1).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (2,1): for every class `r < 27` the Happy-Gate flags of the indices `0..2`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_2_1 : (List.range 27).map (fun r => (List.range 3).map (fun j => op114_n4_firstGateB 2 1 r j)) =
    [[false, false, false], [false, false, false], [false, false, false], [false, true, false], [false, true, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, true, true], [false, true, false], [false, false, false], [false, false, false], [false, false, false], [false, false, true], [false, false, false], [false, false, false], [false, false, true], [false, true, false], [false, true, false], [false, false, false], [false, false, false], [false, false, true], [false, false, false]] := by
  decide
/-- THE COMPLETE FIRST-BLOCK CELL TABLE of chart (2,1): (digit, carry) of every class at every index.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_cell_table_2_1 : (List.range 27).map (fun r => (List.range 3).map (fun j => (gstDigit (op114_n4_odom 2 1 r) (1 + j), gstCarry (op114_n4_odom 2 1 r) (1 + j)))) =
    [[(2, 1), (1, 3), (2, 2)], [(0, 1), (1, 0), (1, 1)], [(1, 1), (0, 1), (0, 0)], [(2, 1), (2, 3), (1, 3)], [(0, 1), (2, 0), (0, 2)], [(1, 1), (1, 1), (2, 1)], [(2, 1), (0, 3), (1, 1)], [(0, 1), (0, 0), (0, 0)], [(1, 1), (2, 1), (1, 3)], [(2, 1), (1, 3), (0, 2)], [(0, 1), (1, 0), (2, 1)], [(1, 1), (0, 1), (1, 0)], [(2, 1), (2, 3), (2, 3)], [(0, 1), (2, 0), (1, 2)], [(1, 1), (1, 1), (0, 1)], [(2, 1), (0, 3), (2, 1)], [(0, 1), (0, 0), (1, 0)], [(1, 1), (2, 1), (2, 3)], [(2, 1), (1, 3), (1, 2)], [(0, 1), (1, 0), (0, 1)], [(1, 1), (0, 1), (2, 0)], [(2, 1), (2, 3), (0, 3)], [(0, 1), (2, 0), (2, 2)], [(1, 1), (1, 1), (1, 1)], [(2, 1), (0, 3), (0, 1)], [(0, 1), (0, 0), (2, 0)], [(1, 1), (2, 1), (0, 3)]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (2,1): for every `m`, the first block is bad iff the class `m mod 3^3 = m mod 27` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_2_1 (m : Nat) : GSTOmegaBadPrefix 2 1 m 3 ↔ m % 27 ∈ op114_n4_S1 2 1 :=
  op114_n4_first_block_dichotomy 2 1 m (by decide) _ _ op114_n4_S1_all_2_1 op114_n4_F1_any_2_1 op114_n4_partition_2_1
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_2_1 (m : Nat) : (∃ j, j ≤ 2 ∧ GSTOmegaGatePolynomial (gstOmega 2 1 m j) = 0) ↔ m % 27 ∈ op114_n4_F1 2 1 :=
  op114_n4_first_gate_dichotomy 2 1 m (by decide) _ _ op114_n4_S1_all_2_1 op114_n4_F1_any_2_1 op114_n4_partition_2_1 op114_n4_disjoint_2_1

/-- Chart (2,2): the survivor table is kernel-decided (closed numerals `c 2`, `3^2`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_2_2 : (op114_n4_S1 2 2).all (fun r => (List.range 3).all (fun j => op114_n4_firstGateB 2 2 r j = false)) = true := by
  decide
/-- Chart (2,2): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_2_2 : (op114_n4_F1 2 2).all (fun r => (List.range 3).any (fun j => op114_n4_firstGateB 2 2 r j)) = true := by
  decide
/-- Chart (2,2): survivor and forced lists cover all 27 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_2_2 : (List.range 27).all (fun r => (op114_n4_S1 2 2).contains r || (op114_n4_F1 2 2).contains r) = true := by
  decide
theorem op114_n4_disjoint_2_2 : (op114_n4_S1 2 2).all (fun r => (op114_n4_F1 2 2).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (2,2): for every class `r < 27` the Happy-Gate flags of the indices `0..2`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_2_2 : (List.range 27).map (fun r => (List.range 3).map (fun j => op114_n4_firstGateB 2 2 r j)) =
    [[false, false, true], [true, false, false], [false, false, false], [false, false, true], [true, true, false], [false, false, true], [false, false, false], [true, false, false], [false, false, true], [false, false, false], [true, false, false], [false, false, false], [false, false, false], [true, true, false], [false, false, false], [false, false, false], [true, false, false], [false, false, false], [false, false, false], [true, false, false], [false, false, false], [false, false, false], [true, true, true], [false, false, false], [false, false, false], [true, false, false], [false, false, false]] := by
  decide
/-- THE COMPLETE FIRST-BLOCK CELL TABLE of chart (2,2): (digit, carry) of every class at every index.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_cell_table_2_2 : (List.range 27).map (fun r => (List.range 3).map (fun j => (gstDigit (op114_n4_odom 2 2 r) (2 + j), gstCarry (op114_n4_odom 2 2 r) (2 + j)))) =
    [[(1, 3), (2, 2), (2, 3)], [(2, 3), (1, 3), (1, 2)], [(0, 3), (1, 1), (0, 1)], [(1, 3), (0, 2), (2, 0)], [(2, 3), (2, 3), (0, 3)], [(0, 3), (2, 1), (2, 3)], [(1, 3), (1, 2), (1, 2)], [(2, 3), (0, 3), (0, 1)], [(0, 3), (0, 1), (2, 0)], [(1, 3), (2, 2), (0, 3)], [(2, 3), (1, 3), (2, 2)], [(0, 3), (1, 1), (1, 1)], [(1, 3), (0, 2), (0, 0)], [(2, 3), (2, 3), (1, 3)], [(0, 3), (2, 1), (0, 3)], [(1, 3), (1, 2), (2, 2)], [(2, 3), (0, 3), (1, 1)], [(0, 3), (0, 1), (0, 0)], [(1, 3), (2, 2), (1, 3)], [(2, 3), (1, 3), (0, 2)], [(0, 3), (1, 1), (2, 1)], [(1, 3), (0, 2), (1, 0)], [(2, 3), (2, 3), (2, 3)], [(0, 3), (2, 1), (1, 3)], [(1, 3), (1, 2), (0, 2)], [(2, 3), (0, 3), (2, 1)], [(0, 3), (0, 1), (1, 0)]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (2,2): for every `m`, the first block is bad iff the class `m mod 3^3 = m mod 27` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_2_2 (m : Nat) : GSTOmegaBadPrefix 2 2 m 3 ↔ m % 27 ∈ op114_n4_S1 2 2 :=
  op114_n4_first_block_dichotomy 2 2 m (by decide) _ _ op114_n4_S1_all_2_2 op114_n4_F1_any_2_2 op114_n4_partition_2_2
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_2_2 (m : Nat) : (∃ j, j ≤ 2 ∧ GSTOmegaGatePolynomial (gstOmega 2 2 m j) = 0) ↔ m % 27 ∈ op114_n4_F1 2 2 :=
  op114_n4_first_gate_dichotomy 2 2 m (by decide) _ _ op114_n4_S1_all_2_2 op114_n4_F1_any_2_2 op114_n4_partition_2_2 op114_n4_disjoint_2_2

/-- Chart (2,3): the survivor table is kernel-decided (closed numerals `c 2`, `3^3`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_2_3 : (op114_n4_S1 2 3).all (fun r => (List.range 3).all (fun j => op114_n4_firstGateB 2 3 r j = false)) = true := by
  decide
/-- Chart (2,3): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_2_3 : (op114_n4_F1 2 3).all (fun r => (List.range 3).any (fun j => op114_n4_firstGateB 2 3 r j)) = true := by
  decide
/-- Chart (2,3): survivor and forced lists cover all 27 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_2_3 : (List.range 27).all (fun r => (op114_n4_S1 2 3).contains r || (op114_n4_F1 2 3).contains r) = true := by
  decide
theorem op114_n4_disjoint_2_3 : (op114_n4_S1 2 3).all (fun r => (op114_n4_F1 2 3).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (2,3): for every class `r < 27` the Happy-Gate flags of the indices `0..2`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_2_3 : (List.range 27).map (fun r => (List.range 3).map (fun j => op114_n4_firstGateB 2 3 r j)) =
    [[false, true, false], [false, true, false], [false, false, false], [false, false, false], [false, false, true], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, true, false], [false, true, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, true, true], [false, true, false], [false, false, false], [false, false, false], [false, false, false], [false, false, true], [false, false, false], [false, false, false], [false, false, true]] := by
  decide
/-- THE COMPLETE FIRST-BLOCK CELL TABLE of chart (2,3): (digit, carry) of every class at every index.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_cell_table_2_3 : (List.range 27).map (fun r => (List.range 3).map (fun j => (gstDigit (op114_n4_odom 2 3 r) (3 + j), gstCarry (op114_n4_odom 2 3 r) (3 + j)))) =
    [[(2, 2), (2, 3), (0, 3)], [(0, 2), (2, 0), (2, 2)], [(1, 2), (1, 2), (1, 2)], [(2, 2), (0, 3), (0, 1)], [(0, 2), (0, 0), (2, 0)], [(1, 2), (2, 2), (0, 3)], [(2, 2), (1, 3), (2, 2)], [(0, 2), (1, 0), (1, 1)], [(1, 2), (0, 2), (0, 0)], [(2, 2), (2, 3), (1, 3)], [(0, 2), (2, 0), (0, 2)], [(1, 2), (1, 2), (2, 2)], [(2, 2), (0, 3), (1, 1)], [(0, 2), (0, 0), (0, 0)], [(1, 2), (2, 2), (1, 3)], [(2, 2), (1, 3), (0, 2)], [(0, 2), (1, 0), (2, 1)], [(1, 2), (0, 2), (1, 0)], [(2, 2), (2, 3), (2, 3)], [(0, 2), (2, 0), (1, 2)], [(1, 2), (1, 2), (0, 2)], [(2, 2), (0, 3), (2, 1)], [(0, 2), (0, 0), (1, 0)], [(1, 2), (2, 2), (2, 3)], [(2, 2), (1, 3), (1, 2)], [(0, 2), (1, 0), (0, 1)], [(1, 2), (0, 2), (2, 0)]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (2,3): for every `m`, the first block is bad iff the class `m mod 3^3 = m mod 27` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_2_3 (m : Nat) : GSTOmegaBadPrefix 2 3 m 3 ↔ m % 27 ∈ op114_n4_S1 2 3 :=
  op114_n4_first_block_dichotomy 2 3 m (by decide) _ _ op114_n4_S1_all_2_3 op114_n4_F1_any_2_3 op114_n4_partition_2_3
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_2_3 (m : Nat) : (∃ j, j ≤ 2 ∧ GSTOmegaGatePolynomial (gstOmega 2 3 m j) = 0) ↔ m % 27 ∈ op114_n4_F1 2 3 :=
  op114_n4_first_gate_dichotomy 2 3 m (by decide) _ _ op114_n4_S1_all_2_3 op114_n4_F1_any_2_3 op114_n4_partition_2_3 op114_n4_disjoint_2_3

/-- Chart (2,4): the survivor table is kernel-decided (closed numerals `c 2`, `3^4`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_2_4 : (op114_n4_S1 2 4).all (fun r => (List.range 3).all (fun j => op114_n4_firstGateB 2 4 r j = false)) = true := by
  decide
/-- Chart (2,4): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_2_4 : (op114_n4_F1 2 4).all (fun r => (List.range 3).any (fun j => op114_n4_firstGateB 2 4 r j)) = true := by
  decide
/-- Chart (2,4): survivor and forced lists cover all 27 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_2_4 : (List.range 27).all (fun r => (op114_n4_S1 2 4).contains r || (op114_n4_F1 2 4).contains r) = true := by
  decide
theorem op114_n4_disjoint_2_4 : (op114_n4_S1 2 4).all (fun r => (op114_n4_F1 2 4).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (2,4): for every class `r < 27` the Happy-Gate flags of the indices `0..2`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_2_4 : (List.range 27).map (fun r => (List.range 3).map (fun j => op114_n4_firstGateB 2 4 r j)) =
    [[true, false, false], [false, false, false], [false, false, false], [true, false, false], [false, false, false], [false, false, false], [true, true, true], [false, false, false], [false, false, false], [true, false, false], [false, false, false], [false, false, true], [true, false, false], [false, false, false], [false, false, true], [true, true, false], [false, false, true], [false, false, false], [true, false, false], [false, false, true], [false, false, false], [true, false, false], [false, false, false], [false, false, false], [true, true, false], [false, false, false], [false, false, false]] := by
  decide
/-- THE COMPLETE FIRST-BLOCK CELL TABLE of chart (2,4): (digit, carry) of every class at every index.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_cell_table_2_4 : (List.range 27).map (fun r => (List.range 3).map (fun j => (gstDigit (op114_n4_odom 2 4 r) (4 + j), gstCarry (op114_n4_odom 2 4 r) (4 + j)))) =
    [[(2, 3), (0, 3), (1, 1)], [(0, 3), (0, 1), (0, 0)], [(1, 3), (2, 2), (1, 3)], [(2, 3), (1, 3), (0, 2)], [(0, 3), (1, 1), (2, 1)], [(1, 3), (0, 2), (1, 0)], [(2, 3), (2, 3), (2, 3)], [(0, 3), (2, 1), (1, 3)], [(1, 3), (1, 2), (0, 2)], [(2, 3), (0, 3), (2, 1)], [(0, 3), (0, 1), (1, 0)], [(1, 3), (2, 2), (2, 3)], [(2, 3), (1, 3), (1, 2)], [(0, 3), (1, 1), (0, 1)], [(1, 3), (0, 2), (2, 0)], [(2, 3), (2, 3), (0, 3)], [(0, 3), (2, 1), (2, 3)], [(1, 3), (1, 2), (1, 2)], [(2, 3), (0, 3), (0, 1)], [(0, 3), (0, 1), (2, 0)], [(1, 3), (2, 2), (0, 3)], [(2, 3), (1, 3), (2, 2)], [(0, 3), (1, 1), (1, 1)], [(1, 3), (0, 2), (0, 0)], [(2, 3), (2, 3), (1, 3)], [(0, 3), (2, 1), (0, 3)], [(1, 3), (1, 2), (2, 2)]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (2,4): for every `m`, the first block is bad iff the class `m mod 3^3 = m mod 27` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_2_4 (m : Nat) : GSTOmegaBadPrefix 2 4 m 3 ↔ m % 27 ∈ op114_n4_S1 2 4 :=
  op114_n4_first_block_dichotomy 2 4 m (by decide) _ _ op114_n4_S1_all_2_4 op114_n4_F1_any_2_4 op114_n4_partition_2_4
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_2_4 (m : Nat) : (∃ j, j ≤ 2 ∧ GSTOmegaGatePolynomial (gstOmega 2 4 m j) = 0) ↔ m % 27 ∈ op114_n4_F1 2 4 :=
  op114_n4_first_gate_dichotomy 2 4 m (by decide) _ _ op114_n4_S1_all_2_4 op114_n4_F1_any_2_4 op114_n4_partition_2_4 op114_n4_disjoint_2_4

/-- Chart (3,1): the survivor table is kernel-decided (closed numerals `c 3`, `3^1`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_3_1 : (op114_n4_S1 3 1).all (fun r => (List.range 4).all (fun j => op114_n4_firstGateB 3 1 r j = false)) = true := by
  decide
/-- Chart (3,1): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_3_1 : (op114_n4_F1 3 1).all (fun r => (List.range 4).any (fun j => op114_n4_firstGateB 3 1 r j)) = true := by
  decide
/-- Chart (3,1): survivor and forced lists cover all 81 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_3_1 : (List.range 81).all (fun r => (op114_n4_S1 3 1).contains r || (op114_n4_F1 3 1).contains r) = true := by
  decide
theorem op114_n4_disjoint_3_1 : (op114_n4_S1 3 1).all (fun r => (op114_n4_F1 3 1).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (3,1): for every class `r < 81` the Happy-Gate flags of the indices `0..3`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_3_1 : (List.range 81).map (fun r => (List.range 4).map (fun j => op114_n4_firstGateB 3 1 r j)) =
    [[false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, true, true], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, true, true], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, true, false, false], [false, true, false, true], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, true], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, true], [false, false, false, true], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, false, true], [false, false, false, false], [false, true, true, false], [false, true, false, false], [false, false, false, true], [false, false, false, true], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, true], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, true], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, true, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (3,1): for every `m`, the first block is bad iff the class `m mod 3^4 = m mod 81` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_3_1 (m : Nat) : GSTOmegaBadPrefix 3 1 m 4 ↔ m % 81 ∈ op114_n4_S1 3 1 :=
  op114_n4_first_block_dichotomy 3 1 m (by decide) _ _ op114_n4_S1_all_3_1 op114_n4_F1_any_3_1 op114_n4_partition_3_1
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_3_1 (m : Nat) : (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 1 m j) = 0) ↔ m % 81 ∈ op114_n4_F1 3 1 :=
  op114_n4_first_gate_dichotomy 3 1 m (by decide) _ _ op114_n4_S1_all_3_1 op114_n4_F1_any_3_1 op114_n4_partition_3_1 op114_n4_disjoint_3_1

/-- Chart (3,2): the survivor table is kernel-decided (closed numerals `c 3`, `3^2`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_3_2 : (op114_n4_S1 3 2).all (fun r => (List.range 4).all (fun j => op114_n4_firstGateB 3 2 r j = false)) = true := by
  decide
/-- Chart (3,2): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_3_2 : (op114_n4_F1 3 2).all (fun r => (List.range 4).any (fun j => op114_n4_firstGateB 3 2 r j)) = true := by
  decide
/-- Chart (3,2): survivor and forced lists cover all 81 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_3_2 : (List.range 81).all (fun r => (op114_n4_S1 3 2).contains r || (op114_n4_F1 3 2).contains r) = true := by
  decide
theorem op114_n4_disjoint_3_2 : (op114_n4_S1 3 2).all (fun r => (op114_n4_F1 3 2).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (3,2): for every class `r < 81` the Happy-Gate flags of the indices `0..3`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_3_2 : (List.range 81).map (fun r => (List.range 4).map (fun j => op114_n4_firstGateB 3 2 r j)) =
    [[false, false, false, false], [true, true, true, false], [false, false, false, false], [false, false, false, true], [true, false, false, true], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, false, false, true], [false, false, true, false], [true, true, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, true], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, true], [true, true, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, true], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, true, true, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, false, false, false], [false, false, true, false], [true, true, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, true, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, true, true, true], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, true, true], [true, false, false, false], [false, false, false, false], [false, false, true, false], [true, true, false, false], [false, false, true, true], [false, false, false, false], [true, false, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, true], [false, false, false, false], [false, false, false, false], [true, true, false, false], [false, false, false, false], [false, false, false, true], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, true], [false, false, false, true]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (3,2): for every `m`, the first block is bad iff the class `m mod 3^4 = m mod 81` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_3_2 (m : Nat) : GSTOmegaBadPrefix 3 2 m 4 ↔ m % 81 ∈ op114_n4_S1 3 2 :=
  op114_n4_first_block_dichotomy 3 2 m (by decide) _ _ op114_n4_S1_all_3_2 op114_n4_F1_any_3_2 op114_n4_partition_3_2
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_3_2 (m : Nat) : (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 2 m j) = 0) ↔ m % 81 ∈ op114_n4_F1 3 2 :=
  op114_n4_first_gate_dichotomy 3 2 m (by decide) _ _ op114_n4_S1_all_3_2 op114_n4_F1_any_3_2 op114_n4_partition_3_2 op114_n4_disjoint_3_2

/-- Chart (3,3): the survivor table is kernel-decided (closed numerals `c 3`, `3^3`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_3_3 : (op114_n4_S1 3 3).all (fun r => (List.range 4).all (fun j => op114_n4_firstGateB 3 3 r j = false)) = true := by
  decide
/-- Chart (3,3): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_3_3 : (op114_n4_F1 3 3).all (fun r => (List.range 4).any (fun j => op114_n4_firstGateB 3 3 r j)) = true := by
  decide
/-- Chart (3,3): survivor and forced lists cover all 81 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_3_3 : (List.range 81).all (fun r => (op114_n4_S1 3 3).contains r || (op114_n4_F1 3 3).contains r) = true := by
  decide
theorem op114_n4_disjoint_3_3 : (op114_n4_S1 3 3).all (fun r => (op114_n4_F1 3 3).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (3,3): for every class `r < 81` the Happy-Gate flags of the indices `0..3`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_3_3 : (List.range 81).map (fun r => (List.range 4).map (fun j => op114_n4_firstGateB 3 3 r j)) =
    [[false, false, false, false], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, true, true], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, true, true], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, true, false, false], [false, true, false, true], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, true], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, true], [false, false, false, true], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, false, true], [false, false, false, false], [false, true, true, false], [false, true, false, false], [false, false, false, true], [false, false, false, true], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, true], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, true], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, true, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (3,3): for every `m`, the first block is bad iff the class `m mod 3^4 = m mod 81` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_3_3 (m : Nat) : GSTOmegaBadPrefix 3 3 m 4 ↔ m % 81 ∈ op114_n4_S1 3 3 :=
  op114_n4_first_block_dichotomy 3 3 m (by decide) _ _ op114_n4_S1_all_3_3 op114_n4_F1_any_3_3 op114_n4_partition_3_3
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_3_3 (m : Nat) : (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 3 m j) = 0) ↔ m % 81 ∈ op114_n4_F1 3 3 :=
  op114_n4_first_gate_dichotomy 3 3 m (by decide) _ _ op114_n4_S1_all_3_3 op114_n4_F1_any_3_3 op114_n4_partition_3_3 op114_n4_disjoint_3_3

/-- Chart (3,4): the survivor table is kernel-decided (closed numerals `c 3`, `3^4`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_3_4 : (op114_n4_S1 3 4).all (fun r => (List.range 4).all (fun j => op114_n4_firstGateB 3 4 r j = false)) = true := by
  decide
/-- Chart (3,4): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_3_4 : (op114_n4_F1 3 4).all (fun r => (List.range 4).any (fun j => op114_n4_firstGateB 3 4 r j)) = true := by
  decide
/-- Chart (3,4): survivor and forced lists cover all 81 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_3_4 : (List.range 81).all (fun r => (op114_n4_S1 3 4).contains r || (op114_n4_F1 3 4).contains r) = true := by
  decide
theorem op114_n4_disjoint_3_4 : (op114_n4_S1 3 4).all (fun r => (op114_n4_F1 3 4).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (3,4): for every class `r < 81` the Happy-Gate flags of the indices `0..3`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_3_4 : (List.range 81).map (fun r => (List.range 4).map (fun j => op114_n4_firstGateB 3 4 r j)) =
    [[false, false, false, true], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, true], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, true, false], [false, true, false, false], [false, false, false, false], [true, false, true, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, true, true], [false, true, false, false], [false, false, false, false], [true, false, true, false], [false, false, false, false], [false, false, true, true], [true, false, false, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, true, false, true], [false, false, false, false], [true, false, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, true], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, true, false, true], [false, false, false, true], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, true], [false, false, false, true], [false, false, false, false], [true, false, true, false], [false, true, false, false], [false, false, false, true], [true, false, true, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, false, false, true], [false, false, true, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, true], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (3,4): for every `m`, the first block is bad iff the class `m mod 3^4 = m mod 81` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_3_4 (m : Nat) : GSTOmegaBadPrefix 3 4 m 4 ↔ m % 81 ∈ op114_n4_S1 3 4 :=
  op114_n4_first_block_dichotomy 3 4 m (by decide) _ _ op114_n4_S1_all_3_4 op114_n4_F1_any_3_4 op114_n4_partition_3_4
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_3_4 (m : Nat) : (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 4 m j) = 0) ↔ m % 81 ∈ op114_n4_F1 3 4 :=
  op114_n4_first_gate_dichotomy 3 4 m (by decide) _ _ op114_n4_S1_all_3_4 op114_n4_F1_any_3_4 op114_n4_partition_3_4 op114_n4_disjoint_3_4

/-- Chart (3,5): the survivor table is kernel-decided (closed numerals `c 3`, `3^5`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_3_5 : (op114_n4_S1 3 5).all (fun r => (List.range 4).all (fun j => op114_n4_firstGateB 3 5 r j = false)) = true := by
  decide
/-- Chart (3,5): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_3_5 : (op114_n4_F1 3 5).all (fun r => (List.range 4).any (fun j => op114_n4_firstGateB 3 5 r j)) = true := by
  decide
/-- Chart (3,5): survivor and forced lists cover all 81 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_3_5 : (List.range 81).all (fun r => (op114_n4_S1 3 5).contains r || (op114_n4_F1 3 5).contains r) = true := by
  decide
theorem op114_n4_disjoint_3_5 : (op114_n4_S1 3 5).all (fun r => (op114_n4_F1 3 5).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (3,5): for every class `r < 81` the Happy-Gate flags of the indices `0..3`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_3_5 : (List.range 81).map (fun r => (List.range 4).map (fun j => op114_n4_firstGateB 3 5 r j)) =
    [[false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, true, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, true, true], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, true, true], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, true, false, false], [false, true, false, true], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, true], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, true], [false, false, false, true], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, false, true], [false, false, false, false], [false, true, true, false], [false, true, false, false], [false, false, false, true], [false, false, false, true], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, true], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, true]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (3,5): for every `m`, the first block is bad iff the class `m mod 3^4 = m mod 81` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_3_5 (m : Nat) : GSTOmegaBadPrefix 3 5 m 4 ↔ m % 81 ∈ op114_n4_S1 3 5 :=
  op114_n4_first_block_dichotomy 3 5 m (by decide) _ _ op114_n4_S1_all_3_5 op114_n4_F1_any_3_5 op114_n4_partition_3_5
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_3_5 (m : Nat) : (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 5 m j) = 0) ↔ m % 81 ∈ op114_n4_F1 3 5 :=
  op114_n4_first_gate_dichotomy 3 5 m (by decide) _ _ op114_n4_S1_all_3_5 op114_n4_F1_any_3_5 op114_n4_partition_3_5 op114_n4_disjoint_3_5

/-- Chart (3,6): the survivor table is kernel-decided (closed numerals `c 3`, `3^6`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_3_6 : (op114_n4_S1 3 6).all (fun r => (List.range 4).all (fun j => op114_n4_firstGateB 3 6 r j = false)) = true := by
  decide
/-- Chart (3,6): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_3_6 : (op114_n4_F1 3 6).all (fun r => (List.range 4).any (fun j => op114_n4_firstGateB 3 6 r j)) = true := by
  decide
/-- Chart (3,6): survivor and forced lists cover all 81 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_3_6 : (List.range 81).all (fun r => (op114_n4_S1 3 6).contains r || (op114_n4_F1 3 6).contains r) = true := by
  decide
theorem op114_n4_disjoint_3_6 : (op114_n4_S1 3 6).all (fun r => (op114_n4_F1 3 6).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (3,6): for every class `r < 81` the Happy-Gate flags of the indices `0..3`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_3_6 : (List.range 81).map (fun r => (List.range 4).map (fun j => op114_n4_firstGateB 3 6 r j)) =
    [[false, true, false, true], [false, false, false, false], [true, false, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, true], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, true, false, true], [false, false, false, true], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, true], [false, false, false, true], [false, false, false, false], [true, false, true, false], [false, true, false, false], [false, false, false, true], [true, false, true, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, false, false, true], [false, false, true, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, true], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, true], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, true], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, true, false], [false, true, false, false], [false, false, false, false], [true, false, true, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, true, true], [false, true, false, false], [false, false, false, false], [true, false, true, false], [false, false, false, false], [false, false, true, true], [true, false, false, false], [false, false, false, false], [false, false, true, false], [true, false, false, false]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (3,6): for every `m`, the first block is bad iff the class `m mod 3^4 = m mod 81` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_3_6 (m : Nat) : GSTOmegaBadPrefix 3 6 m 4 ↔ m % 81 ∈ op114_n4_S1 3 6 :=
  op114_n4_first_block_dichotomy 3 6 m (by decide) _ _ op114_n4_S1_all_3_6 op114_n4_F1_any_3_6 op114_n4_partition_3_6
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_3_6 (m : Nat) : (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 6 m j) = 0) ↔ m % 81 ∈ op114_n4_F1 3 6 :=
  op114_n4_first_gate_dichotomy 3 6 m (by decide) _ _ op114_n4_S1_all_3_6 op114_n4_F1_any_3_6 op114_n4_partition_3_6 op114_n4_disjoint_3_6

/-- Chart (3,7): the survivor table is kernel-decided (closed numerals `c 3`, `3^7`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_3_7 : (op114_n4_S1 3 7).all (fun r => (List.range 4).all (fun j => op114_n4_firstGateB 3 7 r j = false)) = true := by
  decide
/-- Chart (3,7): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_3_7 : (op114_n4_F1 3 7).all (fun r => (List.range 4).any (fun j => op114_n4_firstGateB 3 7 r j)) = true := by
  decide
/-- Chart (3,7): survivor and forced lists cover all 81 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_3_7 : (List.range 81).all (fun r => (op114_n4_S1 3 7).contains r || (op114_n4_F1 3 7).contains r) = true := by
  decide
theorem op114_n4_disjoint_3_7 : (op114_n4_S1 3 7).all (fun r => (op114_n4_F1 3 7).contains r = false) = true := by
  decide
/-- THE COMPLETE FIRST-BLOCK GATE TABLE of chart (3,7): for every class `r < 81` the Happy-Gate flags of the indices `0..3`.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_gate_table_3_7 : (List.range 81).map (fun r => (List.range 4).map (fun j => op114_n4_firstGateB 3 7 r j)) =
    [[true, false, true, false], [false, true, false, false], [false, false, false, false], [true, false, true, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, true, true], [false, true, false, false], [false, false, false, false], [true, false, true, false], [false, false, false, false], [false, false, true, true], [true, false, false, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, true, false, true], [false, false, false, false], [true, false, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, true], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, true, false, true], [false, false, false, true], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, true], [false, false, false, true], [false, false, false, false], [true, false, true, false], [false, true, false, false], [false, false, false, true], [true, false, true, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, false, false, true], [false, false, true, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, true], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, true], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, true], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (3,7): for every `m`, the first block is bad iff the class `m mod 3^4 = m mod 81` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_3_7 (m : Nat) : GSTOmegaBadPrefix 3 7 m 4 ↔ m % 81 ∈ op114_n4_S1 3 7 :=
  op114_n4_first_block_dichotomy 3 7 m (by decide) _ _ op114_n4_S1_all_3_7 op114_n4_F1_any_3_7 op114_n4_partition_3_7
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_3_7 (m : Nat) : (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 7 m j) = 0) ↔ m % 81 ∈ op114_n4_F1 3 7 :=
  op114_n4_first_gate_dichotomy 3 7 m (by decide) _ _ op114_n4_S1_all_3_7 op114_n4_F1_any_3_7 op114_n4_partition_3_7 op114_n4_disjoint_3_7

/-- Chart (2,10): the survivor table is kernel-decided (closed numerals `c 2`, `3^10`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_2_10 : (op114_n4_S1 2 10).all (fun r => (List.range 3).all (fun j => op114_n4_firstGateB 2 10 r j = false)) = true := by
  decide
/-- Chart (2,10): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_2_10 : (op114_n4_F1 2 10).all (fun r => (List.range 3).any (fun j => op114_n4_firstGateB 2 10 r j)) = true := by
  decide
/-- Chart (2,10): survivor and forced lists cover all 27 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_2_10 : (List.range 27).all (fun r => (op114_n4_S1 2 10).contains r || (op114_n4_F1 2 10).contains r) = true := by
  decide
theorem op114_n4_disjoint_2_10 : (op114_n4_S1 2 10).all (fun r => (op114_n4_F1 2 10).contains r = false) = true := by
  decide
-- (The 27-class gate table of chart (2,10) is carried by the survivor / forced / partition / disjoint facts above.)
/-- THE COMPLETE FIRST-BLOCK CELL TABLE of chart (2,10): (digit, carry) of every class at every index.  LABEL: NEW (kernel-decided). -/
theorem op114_n4_cell_table_2_10 : (List.range 27).map (fun r => (List.range 3).map (fun j => (gstDigit (op114_n4_odom 2 10 r) (10 + j), gstCarry (op114_n4_odom 2 10 r) (10 + j)))) =
    [[(0, 0), (0, 0), (0, 0)], [(1, 0), (2, 1), (1, 3)], [(2, 0), (1, 2), (0, 2)], [(0, 0), (1, 0), (2, 1)], [(1, 0), (0, 1), (1, 0)], [(2, 0), (2, 2), (2, 3)], [(0, 0), (2, 0), (1, 2)], [(1, 0), (1, 1), (0, 1)], [(2, 0), (0, 2), (2, 0)], [(0, 0), (0, 0), (1, 0)], [(1, 0), (2, 1), (2, 3)], [(2, 0), (1, 2), (1, 2)], [(0, 0), (1, 0), (0, 1)], [(1, 0), (0, 1), (2, 0)], [(2, 0), (2, 2), (0, 3)], [(0, 0), (2, 0), (2, 2)], [(1, 0), (1, 1), (1, 1)], [(2, 0), (0, 2), (0, 0)], [(0, 0), (0, 0), (2, 0)], [(1, 0), (2, 1), (0, 3)], [(2, 0), (1, 2), (2, 2)], [(0, 0), (1, 0), (1, 1)], [(1, 0), (0, 1), (0, 0)], [(2, 0), (2, 2), (1, 3)], [(0, 0), (2, 0), (0, 2)], [(1, 0), (1, 1), (2, 1)], [(2, 0), (0, 2), (1, 0)]] := by
  decide
/-- FIRST-BLOCK DICHOTOMY of chart (2,10): for every `m`, the first block is bad iff the class `m mod 3^3 = m mod 27` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_2_10 (m : Nat) : GSTOmegaBadPrefix 2 10 m 3 ↔ m % 27 ∈ op114_n4_S1 2 10 :=
  op114_n4_first_block_dichotomy 2 10 m (by decide) _ _ op114_n4_S1_all_2_10 op114_n4_F1_any_2_10 op114_n4_partition_2_10
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_2_10 (m : Nat) : (∃ j, j ≤ 2 ∧ GSTOmegaGatePolynomial (gstOmega 2 10 m j) = 0) ↔ m % 27 ∈ op114_n4_F1 2 10 :=
  op114_n4_first_gate_dichotomy 2 10 m (by decide) _ _ op114_n4_S1_all_2_10 op114_n4_F1_any_2_10 op114_n4_partition_2_10 op114_n4_disjoint_2_10

/-- Chart (3,32): the survivor table is kernel-decided (closed numerals `c 3`, `3^32`; no power of four).  LABEL: NEW. -/
theorem op114_n4_S1_all_3_32 : (op114_n4_S1 3 32).all (fun r => (List.range 4).all (fun j => op114_n4_firstGateB 3 32 r j = false)) = true := by
  decide
/-- Chart (3,32): every forced class has a Happy Gate in the first block.  LABEL: NEW. -/
theorem op114_n4_F1_any_3_32 : (op114_n4_F1 3 32).all (fun r => (List.range 4).any (fun j => op114_n4_firstGateB 3 32 r j)) = true := by
  decide
/-- Chart (3,32): survivor and forced lists cover all 81 classes and are disjoint.  LABEL: NEW. -/
theorem op114_n4_partition_3_32 : (List.range 81).all (fun r => (op114_n4_S1 3 32).contains r || (op114_n4_F1 3 32).contains r) = true := by
  decide
theorem op114_n4_disjoint_3_32 : (op114_n4_S1 3 32).all (fun r => (op114_n4_F1 3 32).contains r = false) = true := by
  decide
-- (The 81-class gate table of chart (3,32) is carried by the survivor / forced / partition / disjoint facts above.)
/-- FIRST-BLOCK DICHOTOMY of chart (3,32): for every `m`, the first block is bad iff the class `m mod 3^4 = m mod 81` is a survivor class.  LABEL: NEW. -/
theorem op114_n4_first_block_3_32 (m : Nat) : GSTOmegaBadPrefix 3 32 m 4 ↔ m % 81 ∈ op114_n4_S1 3 32 :=
  op114_n4_first_block_dichotomy 3 32 m (by decide) _ _ op114_n4_S1_all_3_32 op114_n4_F1_any_3_32 op114_n4_partition_3_32
/-- The complementary gate statement: the first block of `m` has a Happy Gate iff the class of `m` is forced out.  LABEL: NEW. -/
theorem op114_n4_first_gate_3_32 (m : Nat) : (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 32 m j) = 0) ↔ m % 81 ∈ op114_n4_F1 3 32 :=
  op114_n4_first_gate_dichotomy 3 32 m (by decide) _ _ op114_n4_S1_all_3_32 op114_n4_F1_any_3_32 op114_n4_partition_3_32 op114_n4_disjoint_3_32

/-- UNIFORM CHART of the world `s = 1`: for every `k` with `4 * c 1 < 3^k` (k ≥ 4) the first-block table is the table of the threshold chart (1,4).  LABEL: NEW. -/
theorem op114_n4_uniform_first_block1 (k m : Nat) (hk : 4 * c 1 < 3 ^ k) :
    GSTOmegaBadPrefix 1 k m 2 ↔ m % 9 ∈ op114_n4_S1 1 4 := by
  refine op114_n4_first_block_dichotomy_pt 1 k m (by decide) (op114_n4_S1 1 4) (op114_n4_F1 1 4) ?_ ?_ ?_
  · intro r hr j hj
    have h := ((op114_n4_survivors_iff 1 4 (op114_n4_S1 1 4)).1 op114_n4_S1_all_1_4) r hr j hj
    rw [op114_n4_firstGateB_uniform 1 k 4 r j (by decide) hj hk (by decide)]
    exact h
  · intro r hr
    obtain ⟨j, hjle, hj⟩ := ((op114_n4_forced_iff 1 4 (op114_n4_F1 1 4)).1 op114_n4_F1_any_1_4) r hr
    refine ⟨j, hjle, ?_⟩
    rw [op114_n4_firstGateB_uniform 1 k 4 r j (by decide) hjle hk (by decide)]
    exact hj
  · intro r hr
    have h9 : (3 : Nat) ^ (1 + 1) = 9 := by decide
    rw [h9] at hr
    exact ((op114_n4_partition_iff 1 (op114_n4_S1 1 4) (op114_n4_F1 1 4)).1 op114_n4_partition_1_4) r hr

/-- UNIFORM CHART of the world `s = 2`: for every `k` with `4 * c 2 < 3^k` (k ≥ 10) the first-block table is the table of the threshold chart (2,10).  LABEL: NEW. -/
theorem op114_n4_uniform_first_block2 (k m : Nat) (hk : 4 * c 2 < 3 ^ k) :
    GSTOmegaBadPrefix 2 k m 3 ↔ m % 27 ∈ op114_n4_S1 2 10 := by
  refine op114_n4_first_block_dichotomy_pt 2 k m (by decide) (op114_n4_S1 2 10) (op114_n4_F1 2 10) ?_ ?_ ?_
  · intro r hr j hj
    have h := ((op114_n4_survivors_iff 2 10 (op114_n4_S1 2 10)).1 op114_n4_S1_all_2_10) r hr j hj
    rw [op114_n4_firstGateB_uniform 2 k 10 r j (by decide) hj hk (by decide)]
    exact h
  · intro r hr
    obtain ⟨j, hjle, hj⟩ := ((op114_n4_forced_iff 2 10 (op114_n4_F1 2 10)).1 op114_n4_F1_any_2_10) r hr
    refine ⟨j, hjle, ?_⟩
    rw [op114_n4_firstGateB_uniform 2 k 10 r j (by decide) hjle hk (by decide)]
    exact hj
  · intro r hr
    have h9 : (3 : Nat) ^ (2 + 1) = 27 := by decide
    rw [h9] at hr
    exact ((op114_n4_partition_iff 2 (op114_n4_S1 2 10) (op114_n4_F1 2 10)).1 op114_n4_partition_2_10) r hr

/-- UNIFORM CHART of the world `s = 3`: for every `k` with `4 * c 3 < 3^k` (k ≥ 32) the first-block table is the table of the threshold chart (3,32).  LABEL: NEW. -/
theorem op114_n4_uniform_first_block3 (k m : Nat) (hk : 4 * c 3 < 3 ^ k) :
    GSTOmegaBadPrefix 3 k m 4 ↔ m % 81 ∈ op114_n4_S1 3 32 := by
  refine op114_n4_first_block_dichotomy_pt 3 k m (by decide) (op114_n4_S1 3 32) (op114_n4_F1 3 32) ?_ ?_ ?_
  · intro r hr j hj
    have h := ((op114_n4_survivors_iff 3 32 (op114_n4_S1 3 32)).1 op114_n4_S1_all_3_32) r hr j hj
    rw [op114_n4_firstGateB_uniform 3 k 32 r j (by decide) hj hk (by decide)]
    exact h
  · intro r hr
    obtain ⟨j, hjle, hj⟩ := ((op114_n4_forced_iff 3 32 (op114_n4_F1 3 32)).1 op114_n4_F1_any_3_32) r hr
    refine ⟨j, hjle, ?_⟩
    rw [op114_n4_firstGateB_uniform 3 k 32 r j (by decide) hjle hk (by decide)]
    exact hj
  · intro r hr
    have h9 : (3 : Nat) ^ (3 + 1) = 81 := by decide
    rw [h9] at hr
    exact ((op114_n4_partition_iff 3 (op114_n4_S1 3 32) (op114_n4_F1 3 32)).1 op114_n4_partition_3_32) r hr

/-! ### The world `s = 1`: both blocks decided on the window (powers of four at most `4^(3^5)`, exponents ≤ 256) -/

/-- World `s = 1`, chart `k = 1`: the two-block survivor table over the classes mod 81.  LABEL: NEW. -/
theorem op114_n4_S2_all_1 : (op114_n4_S2 1).all (fun r => (List.range 4).all (fun j => op114_n4_winGateB 1 1 (r % 3^(j+1)) j = false)) = true := by
  decide
theorem op114_n4_F2_any_1 : (op114_n4_F2 1).all (fun r => (List.range 4).any (fun j => op114_n4_winGateB 1 1 (r % 3^(j+1)) j)) = true := by
  decide
theorem op114_n4_partition2_1 : (List.range 81).all (fun r => (op114_n4_S2 1).contains r || (op114_n4_F2 1).contains r) = true := by
  decide
/-- THE COMPLETE FOUR-INDEX GATE TABLE of chart (1,1): every class `r < 81`, indices `0..3`.  LABEL: NEW. -/
theorem op114_n4_gate_table2_1 : (List.range 81).map (fun r => (List.range 4).map (fun j => op114_n4_winGateB 1 1 r j)) =
    [[false, false, false, false], [false, false, false, false], [false, false, true, true], [false, false, false, true], [false, false, false, false], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, false, false], [false, false, false, true], [false, true, true, false], [false, true, false, true], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, true], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, true, true], [false, true, false, false], [false, false, false, true], [false, false, false, true], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, false], [false, false, false, true], [false, false, false, true], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, true], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, false, false], [false, true, true, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, false], [false, false, false, false]] := by
  decide
/-- THE PAYOFF OF THE WORLD `s = 1`, chart `k = 1`: the classes that survive BOTH blocks (bad at indices 0..3) are exactly
the 44 classes of `op114_n4_S2 1`; these are the classes the echo argument must still handle.  LABEL: NEW. -/
theorem op114_n4_two_block_1 (m : Nat) : GSTOmegaBadPrefix 1 1 m 4 ↔ m % 81 ∈ op114_n4_S2 1 :=
  op114_n4_window_dichotomy 1 1 m 4 (by decide) _ _ op114_n4_S2_all_1 op114_n4_F2_any_1 op114_n4_partition2_1
/-- LABEL: NEW. -/
theorem op114_n4_two_gate_1 (m : Nat) : (∃ j, j < 4 ∧ GSTOmegaGatePolynomial (gstOmega 1 1 m j) = 0) ↔ m % 81 ∈ op114_n4_F2 1 :=
  op114_n4_window_gate_dichotomy 1 1 m 4 (by decide) _ _ op114_n4_S2_all_1 op114_n4_F2_any_1 op114_n4_partition2_1

/-- World `s = 1`, chart `k = 2`: the two-block survivor table over the classes mod 81.  LABEL: NEW. -/
theorem op114_n4_S2_all_2 : (op114_n4_S2 2).all (fun r => (List.range 4).all (fun j => op114_n4_winGateB 1 2 (r % 3^(j+1)) j = false)) = true := by
  decide
theorem op114_n4_F2_any_2 : (op114_n4_F2 2).all (fun r => (List.range 4).any (fun j => op114_n4_winGateB 1 2 (r % 3^(j+1)) j)) = true := by
  decide
theorem op114_n4_partition2_2 : (List.range 81).all (fun r => (op114_n4_S2 2).contains r || (op114_n4_F2 2).contains r) = true := by
  decide
/-- THE COMPLETE FOUR-INDEX GATE TABLE of chart (1,2): every class `r < 81`, indices `0..3`.  LABEL: NEW. -/
theorem op114_n4_gate_table2_2 : (List.range 81).map (fun r => (List.range 4).map (fun j => op114_n4_winGateB 1 2 r j)) =
    [[false, false, false, false], [false, false, true, false], [true, false, false, false], [false, false, false, true], [false, false, true, false], [true, true, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, true], [false, false, false, false], [true, true, true, true], [false, false, true, false], [false, false, false, false], [true, false, false, true], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, true, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, true], [false, false, false, false], [false, false, true, true], [true, false, false, false], [false, false, false, false], [false, false, true, false], [true, true, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, true], [true, true, true, false], [false, false, true, true], [false, false, false, false], [true, false, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, true, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, true], [false, false, true, false], [true, false, false, true], [false, false, false, false], [false, false, true, false], [true, true, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, true], [false, false, false, false], [false, false, false, false], [true, true, true, false], [false, false, true, false], [false, false, false, true], [true, false, false, false], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, true, false, false], [false, false, false, false], [false, false, false, true], [true, false, false, false]] := by
  decide
/-- THE PAYOFF OF THE WORLD `s = 1`, chart `k = 2`: the classes that survive BOTH blocks (bad at indices 0..3) are exactly
the 36 classes of `op114_n4_S2 2`; these are the classes the echo argument must still handle.  LABEL: NEW. -/
theorem op114_n4_two_block_2 (m : Nat) : GSTOmegaBadPrefix 1 2 m 4 ↔ m % 81 ∈ op114_n4_S2 2 :=
  op114_n4_window_dichotomy 1 2 m 4 (by decide) _ _ op114_n4_S2_all_2 op114_n4_F2_any_2 op114_n4_partition2_2
/-- LABEL: NEW. -/
theorem op114_n4_two_gate_2 (m : Nat) : (∃ j, j < 4 ∧ GSTOmegaGatePolynomial (gstOmega 1 2 m j) = 0) ↔ m % 81 ∈ op114_n4_F2 2 :=
  op114_n4_window_gate_dichotomy 1 2 m 4 (by decide) _ _ op114_n4_S2_all_2 op114_n4_F2_any_2 op114_n4_partition2_2

/-- World `s = 1`, chart `k = 3`: the two-block survivor table over the classes mod 81.  LABEL: NEW. -/
theorem op114_n4_S2_all_3 : (op114_n4_S2 3).all (fun r => (List.range 4).all (fun j => op114_n4_winGateB 1 3 (r % 3^(j+1)) j = false)) = true := by
  decide
theorem op114_n4_F2_any_3 : (op114_n4_F2 3).all (fun r => (List.range 4).any (fun j => op114_n4_winGateB 1 3 (r % 3^(j+1)) j)) = true := by
  decide
theorem op114_n4_partition2_3 : (List.range 81).all (fun r => (op114_n4_S2 3).contains r || (op114_n4_F2 3).contains r) = true := by
  decide
/-- THE COMPLETE FOUR-INDEX GATE TABLE of chart (1,3): every class `r < 81`, indices `0..3`.  LABEL: NEW. -/
theorem op114_n4_gate_table2_3 : (List.range 81).map (fun r => (List.range 4).map (fun j => op114_n4_winGateB 1 3 r j)) =
    [[false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, true], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, false, false], [false, true, true, true], [false, true, false, false], [false, false, false, false], [false, false, false, true], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, true], [false, false, false, false], [false, false, true, true], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, true, true, false], [false, true, false, true], [false, false, false, false], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, true], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, true, false], [false, false, false, true], [false, false, false, false], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, false, false], [false, false, false, false], [false, true, true, false], [false, true, false, false], [false, false, false, true], [false, false, false, false], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false], [false, true, false, false], [false, true, false, false], [false, false, false, true], [false, false, false, false]] := by
  decide
/-- THE PAYOFF OF THE WORLD `s = 1`, chart `k = 3`: the classes that survive BOTH blocks (bad at indices 0..3) are exactly
the 44 classes of `op114_n4_S2 3`; these are the classes the echo argument must still handle.  LABEL: NEW. -/
theorem op114_n4_two_block_3 (m : Nat) : GSTOmegaBadPrefix 1 3 m 4 ↔ m % 81 ∈ op114_n4_S2 3 :=
  op114_n4_window_dichotomy 1 3 m 4 (by decide) _ _ op114_n4_S2_all_3 op114_n4_F2_any_3 op114_n4_partition2_3
/-- LABEL: NEW. -/
theorem op114_n4_two_gate_3 (m : Nat) : (∃ j, j < 4 ∧ GSTOmegaGatePolynomial (gstOmega 1 3 m j) = 0) ↔ m % 81 ∈ op114_n4_F2 3 :=
  op114_n4_window_gate_dichotomy 1 3 m 4 (by decide) _ _ op114_n4_S2_all_3 op114_n4_F2_any_3 op114_n4_partition2_3

/-- World `s = 1`, chart `k = 4`: the two-block survivor table over the classes mod 81.  LABEL: NEW. -/
theorem op114_n4_S2_all_4 : (op114_n4_S2 4).all (fun r => (List.range 4).all (fun j => op114_n4_winGateB 1 4 (r % 3^(j+1)) j = false)) = true := by
  decide
theorem op114_n4_F2_any_4 : (op114_n4_F2 4).all (fun r => (List.range 4).any (fun j => op114_n4_winGateB 1 4 (r % 3^(j+1)) j)) = true := by
  decide
theorem op114_n4_partition2_4 : (List.range 81).all (fun r => (op114_n4_S2 4).contains r || (op114_n4_F2 4).contains r) = true := by
  decide
/-- THE COMPLETE FOUR-INDEX GATE TABLE of chart (1,4): every class `r < 81`, indices `0..3`.  LABEL: NEW. -/
theorem op114_n4_gate_table2_4 : (List.range 81).map (fun r => (List.range 4).map (fun j => op114_n4_winGateB 1 4 r j)) =
    [[false, false, false, false], [false, false, true, false], [true, false, false, false], [false, false, false, true], [false, false, true, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, true], [false, false, false, false], [true, false, true, true], [false, true, false, false], [false, false, false, false], [true, false, true, false], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, true], [false, false, false, false], [false, false, true, true], [true, false, false, false], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, true], [true, false, true, false], [false, true, false, true], [false, false, false, false], [true, false, true, false], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, true, false, true], [false, false, false, false], [true, false, false, false], [false, false, false, true], [false, false, true, false], [true, false, false, true], [false, false, false, false], [false, false, true, false], [true, false, false, false], [false, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, true], [false, false, false, false], [false, false, false, false], [true, false, true, false], [false, true, false, false], [false, false, false, true], [true, false, true, false], [false, false, true, false], [false, false, false, false], [true, false, false, false], [false, false, false, false], [false, false, false, false], [true, false, false, false], [false, true, false, false], [false, false, false, true], [true, false, false, false]] := by
  decide
/-- THE PAYOFF OF THE WORLD `s = 1`, chart `k = 4`: the classes that survive BOTH blocks (bad at indices 0..3) are exactly
the 30 classes of `op114_n4_S2 4`; these are the classes the echo argument must still handle.  LABEL: NEW. -/
theorem op114_n4_two_block_4 (m : Nat) : GSTOmegaBadPrefix 1 4 m 4 ↔ m % 81 ∈ op114_n4_S2 4 :=
  op114_n4_window_dichotomy 1 4 m 4 (by decide) _ _ op114_n4_S2_all_4 op114_n4_F2_any_4 op114_n4_partition2_4
/-- LABEL: NEW. -/
theorem op114_n4_two_gate_4 (m : Nat) : (∃ j, j < 4 ∧ GSTOmegaGatePolynomial (gstOmega 1 4 m j) = 0) ↔ m % 81 ∈ op114_n4_F2 4 :=
  op114_n4_window_gate_dichotomy 1 4 m 4 (by decide) _ _ op114_n4_S2_all_4 op114_n4_F2_any_4 op114_n4_partition2_4

/-! ### THE 6^k ALIGNMENT, negative half: for `k ≤ s` the first-block verdict is NOT a function of `m mod 6^k` (the
mixed-radix coordinate of the equal-scale family) — explicit kernel-decided counterexamples.  Exceptions: the charts
whose survivor set is the single class `m ≡ 1 (mod 3)` ((1,2), (1,k ≥ 4)), where the verdict is a function of `m mod 6`. -/

/-- Chart (1,1): `0` and `6` have the same mixed-radix coordinate mod 6^1 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_1_1_1 : 0 % 6^1 = 6 % 6^1 ∧
    ¬ (GSTOmegaBadPrefix 1 1 0 2 ↔ GSTOmegaBadPrefix 1 1 6 2) := by
  rw [op114_n4_first_block_1_1, op114_n4_first_block_1_1]
  decide

/-- Chart (1,3): `0` and `6` have the same mixed-radix coordinate mod 6^1 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_1_3_1 : 0 % 6^1 = 6 % 6^1 ∧
    ¬ (GSTOmegaBadPrefix 1 3 0 2 ↔ GSTOmegaBadPrefix 1 3 6 2) := by
  rw [op114_n4_first_block_1_3, op114_n4_first_block_1_3]
  decide

/-- Chart (1,4): `0` and `6` have the same mixed-radix coordinate mod 6^1 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_1_4_1 : 0 % 6^1 = 6 % 6^1 ∧
    ¬ (GSTOmegaBadPrefix 1 4 0 2 ↔ GSTOmegaBadPrefix 1 4 6 2) := by
  rw [op114_n4_first_block_1_4, op114_n4_first_block_1_4]
  decide

/-- Chart (2,1): `3` and `9` have the same mixed-radix coordinate mod 6^1 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_2_1_1 : 3 % 6^1 = 9 % 6^1 ∧
    ¬ (GSTOmegaBadPrefix 2 1 3 3 ↔ GSTOmegaBadPrefix 2 1 9 3) := by
  rw [op114_n4_first_block_2_1, op114_n4_first_block_2_1]
  decide

/-- Chart (2,2): `0` and `6` have the same mixed-radix coordinate mod 6^1 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_2_2_1 : 0 % 6^1 = 6 % 6^1 ∧
    ¬ (GSTOmegaBadPrefix 2 2 0 3 ↔ GSTOmegaBadPrefix 2 2 6 3) := by
  rw [op114_n4_first_block_2_2, op114_n4_first_block_2_2]
  decide

/-- Chart (2,3): `0` and `6` have the same mixed-radix coordinate mod 6^1 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_2_3_1 : 0 % 6^1 = 6 % 6^1 ∧
    ¬ (GSTOmegaBadPrefix 2 3 0 3 ↔ GSTOmegaBadPrefix 2 3 6 3) := by
  rw [op114_n4_first_block_2_3, op114_n4_first_block_2_3]
  decide

/-- Chart (2,4): `5` and `11` have the same mixed-radix coordinate mod 6^1 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_2_4_1 : 5 % 6^1 = 11 % 6^1 ∧
    ¬ (GSTOmegaBadPrefix 2 4 5 3 ↔ GSTOmegaBadPrefix 2 4 11 3) := by
  rw [op114_n4_first_block_2_4, op114_n4_first_block_2_4]
  decide

/-- Chart (3,1): `2` and `8` have the same mixed-radix coordinate mod 6^1 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_3_1_1 : 2 % 6^1 = 8 % 6^1 ∧
    ¬ (GSTOmegaBadPrefix 3 1 2 4 ↔ GSTOmegaBadPrefix 3 1 8 4) := by
  rw [op114_n4_first_block_3_1, op114_n4_first_block_3_1]
  decide

/-- Chart (3,1): `1` and `37` have the same mixed-radix coordinate mod 6^2 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_3_1_2 : 1 % 6^2 = 37 % 6^2 ∧
    ¬ (GSTOmegaBadPrefix 3 1 1 4 ↔ GSTOmegaBadPrefix 3 1 37 4) := by
  rw [op114_n4_first_block_3_1, op114_n4_first_block_3_1]
  decide

/-- Chart (3,2): `0` and `6` have the same mixed-radix coordinate mod 6^1 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_3_2_1 : 0 % 6^1 = 6 % 6^1 ∧
    ¬ (GSTOmegaBadPrefix 3 2 0 4 ↔ GSTOmegaBadPrefix 3 2 6 4) := by
  rw [op114_n4_first_block_3_2, op114_n4_first_block_3_2]
  decide

/-- Chart (3,2): `0` and `36` have the same mixed-radix coordinate mod 6^2 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_3_2_2 : 0 % 6^2 = 36 % 6^2 ∧
    ¬ (GSTOmegaBadPrefix 3 2 0 4 ↔ GSTOmegaBadPrefix 3 2 36 4) := by
  rw [op114_n4_first_block_3_2, op114_n4_first_block_3_2]
  decide

/-- Chart (3,3): `0` and `6` have the same mixed-radix coordinate mod 6^1 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_3_3_1 : 0 % 6^1 = 6 % 6^1 ∧
    ¬ (GSTOmegaBadPrefix 3 3 0 4 ↔ GSTOmegaBadPrefix 3 3 6 4) := by
  rw [op114_n4_first_block_3_3, op114_n4_first_block_3_3]
  decide

/-- Chart (3,3): `1` and `37` have the same mixed-radix coordinate mod 6^2 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_3_3_2 : 1 % 6^2 = 37 % 6^2 ∧
    ¬ (GSTOmegaBadPrefix 3 3 1 4 ↔ GSTOmegaBadPrefix 3 3 37 4) := by
  rw [op114_n4_first_block_3_3, op114_n4_first_block_3_3]
  decide

/-- Chart (3,4): `0` and `6` have the same mixed-radix coordinate mod 6^1 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_3_4_1 : 0 % 6^1 = 6 % 6^1 ∧
    ¬ (GSTOmegaBadPrefix 3 4 0 4 ↔ GSTOmegaBadPrefix 3 4 6 4) := by
  rw [op114_n4_first_block_3_4, op114_n4_first_block_3_4]
  decide

/-- Chart (3,4): `0` and `36` have the same mixed-radix coordinate mod 6^2 and different first-block verdicts.  LABEL: NEW. -/
theorem op114_n4_not_6k_3_4_2 : 0 % 6^2 = 36 % 6^2 ∧
    ¬ (GSTOmegaBadPrefix 3 4 0 4 ↔ GSTOmegaBadPrefix 3 4 36 4) := by
  rw [op114_n4_first_block_3_4, op114_n4_first_block_3_4]
  decide


/-! ## Axioms of every public theorem (lane rule 2) -/
#print axioms op114_n4_gate_iff_firstGateB
#print axioms op114_n4_badPrefix_of_survivors
#print axioms op114_n4_gate_of_forced
#print axioms op114_n4_survivors_iff
#print axioms op114_n4_forced_iff
#print axioms op114_n4_partition_iff
#print axioms op114_n4_first_block_dichotomy_pt
#print axioms op114_n4_first_block_dichotomy
#print axioms op114_n4_first_gate_dichotomy
#print axioms op114_n4_winT_eq
#print axioms op114_n4_winX_eq
#print axioms op114_n4_pair_window
#print axioms op114_n4_gate_iff_winGateB
#print axioms op114_n4_win_survivors_iff
#print axioms op114_n4_win_forced_iff
#print axioms op114_n4_win_partition_iff
#print axioms op114_n4_window_dichotomy_pt
#print axioms op114_n4_window_dichotomy
#print axioms op114_n4_window_gate_dichotomy
#print axioms op114_n4_uniform_pair
#print axioms op114_n4_firstGateB_uniform
#print axioms op114_n4_c_mod9
#print axioms op114_n4_c_mod81
#print axioms op114_n4_c_mod243
#print axioms op114_n4_A_mod35
#print axioms op114_n4_c_cycle
#print axioms op114_n4_c_period
#print axioms op114_n4_H_23
#print axioms op114_n4_nav_classification
#print axioms op114_n4_origin_modulus
#print axioms op114_n4_origin_modulus_6k
#print axioms op114_n4_cylinder
#print axioms op114_n4_cylinder_forces
#print axioms op114_n4_cylinder_gate
#print axioms op114_n4_phase_invisible
#print axioms op114_n4_verdict_mod_6k
#print axioms op114_n4_S1_all_1_1
#print axioms op114_n4_F1_any_1_1
#print axioms op114_n4_partition_1_1
#print axioms op114_n4_disjoint_1_1
#print axioms op114_n4_gate_table_1_1
#print axioms op114_n4_cell_table_1_1
#print axioms op114_n4_first_block_1_1
#print axioms op114_n4_first_gate_1_1
#print axioms op114_n4_S1_all_1_2
#print axioms op114_n4_F1_any_1_2
#print axioms op114_n4_partition_1_2
#print axioms op114_n4_disjoint_1_2
#print axioms op114_n4_gate_table_1_2
#print axioms op114_n4_cell_table_1_2
#print axioms op114_n4_first_block_1_2
#print axioms op114_n4_first_gate_1_2
#print axioms op114_n4_S1_all_1_3
#print axioms op114_n4_F1_any_1_3
#print axioms op114_n4_partition_1_3
#print axioms op114_n4_disjoint_1_3
#print axioms op114_n4_gate_table_1_3
#print axioms op114_n4_cell_table_1_3
#print axioms op114_n4_first_block_1_3
#print axioms op114_n4_first_gate_1_3
#print axioms op114_n4_S1_all_1_4
#print axioms op114_n4_F1_any_1_4
#print axioms op114_n4_partition_1_4
#print axioms op114_n4_disjoint_1_4
#print axioms op114_n4_gate_table_1_4
#print axioms op114_n4_cell_table_1_4
#print axioms op114_n4_first_block_1_4
#print axioms op114_n4_first_gate_1_4
#print axioms op114_n4_S1_all_2_1
#print axioms op114_n4_F1_any_2_1
#print axioms op114_n4_partition_2_1
#print axioms op114_n4_disjoint_2_1
#print axioms op114_n4_gate_table_2_1
#print axioms op114_n4_cell_table_2_1
#print axioms op114_n4_first_block_2_1
#print axioms op114_n4_first_gate_2_1
#print axioms op114_n4_S1_all_2_2
#print axioms op114_n4_F1_any_2_2
#print axioms op114_n4_partition_2_2
#print axioms op114_n4_disjoint_2_2
#print axioms op114_n4_gate_table_2_2
#print axioms op114_n4_cell_table_2_2
#print axioms op114_n4_first_block_2_2
#print axioms op114_n4_first_gate_2_2
#print axioms op114_n4_S1_all_2_3
#print axioms op114_n4_F1_any_2_3
#print axioms op114_n4_partition_2_3
#print axioms op114_n4_disjoint_2_3
#print axioms op114_n4_gate_table_2_3
#print axioms op114_n4_cell_table_2_3
#print axioms op114_n4_first_block_2_3
#print axioms op114_n4_first_gate_2_3
#print axioms op114_n4_S1_all_2_4
#print axioms op114_n4_F1_any_2_4
#print axioms op114_n4_partition_2_4
#print axioms op114_n4_disjoint_2_4
#print axioms op114_n4_gate_table_2_4
#print axioms op114_n4_cell_table_2_4
#print axioms op114_n4_first_block_2_4
#print axioms op114_n4_first_gate_2_4
#print axioms op114_n4_S1_all_3_1
#print axioms op114_n4_F1_any_3_1
#print axioms op114_n4_partition_3_1
#print axioms op114_n4_disjoint_3_1
#print axioms op114_n4_gate_table_3_1
#print axioms op114_n4_first_block_3_1
#print axioms op114_n4_first_gate_3_1
#print axioms op114_n4_S1_all_3_2
#print axioms op114_n4_F1_any_3_2
#print axioms op114_n4_partition_3_2
#print axioms op114_n4_disjoint_3_2
#print axioms op114_n4_gate_table_3_2
#print axioms op114_n4_first_block_3_2
#print axioms op114_n4_first_gate_3_2
#print axioms op114_n4_S1_all_3_3
#print axioms op114_n4_F1_any_3_3
#print axioms op114_n4_partition_3_3
#print axioms op114_n4_disjoint_3_3
#print axioms op114_n4_gate_table_3_3
#print axioms op114_n4_first_block_3_3
#print axioms op114_n4_first_gate_3_3
#print axioms op114_n4_S1_all_3_4
#print axioms op114_n4_F1_any_3_4
#print axioms op114_n4_partition_3_4
#print axioms op114_n4_disjoint_3_4
#print axioms op114_n4_gate_table_3_4
#print axioms op114_n4_first_block_3_4
#print axioms op114_n4_first_gate_3_4
#print axioms op114_n4_S1_all_3_5
#print axioms op114_n4_F1_any_3_5
#print axioms op114_n4_partition_3_5
#print axioms op114_n4_disjoint_3_5
#print axioms op114_n4_gate_table_3_5
#print axioms op114_n4_first_block_3_5
#print axioms op114_n4_first_gate_3_5
#print axioms op114_n4_S1_all_3_6
#print axioms op114_n4_F1_any_3_6
#print axioms op114_n4_partition_3_6
#print axioms op114_n4_disjoint_3_6
#print axioms op114_n4_gate_table_3_6
#print axioms op114_n4_first_block_3_6
#print axioms op114_n4_first_gate_3_6
#print axioms op114_n4_S1_all_3_7
#print axioms op114_n4_F1_any_3_7
#print axioms op114_n4_partition_3_7
#print axioms op114_n4_disjoint_3_7
#print axioms op114_n4_gate_table_3_7
#print axioms op114_n4_first_block_3_7
#print axioms op114_n4_first_gate_3_7
#print axioms op114_n4_S1_all_2_10
#print axioms op114_n4_F1_any_2_10
#print axioms op114_n4_partition_2_10
#print axioms op114_n4_disjoint_2_10
#print axioms op114_n4_cell_table_2_10
#print axioms op114_n4_first_block_2_10
#print axioms op114_n4_first_gate_2_10
#print axioms op114_n4_S1_all_3_32
#print axioms op114_n4_F1_any_3_32
#print axioms op114_n4_partition_3_32
#print axioms op114_n4_disjoint_3_32
#print axioms op114_n4_first_block_3_32
#print axioms op114_n4_first_gate_3_32
#print axioms op114_n4_uniform_first_block1
#print axioms op114_n4_uniform_first_block2
#print axioms op114_n4_uniform_first_block3
#print axioms op114_n4_S2_all_1
#print axioms op114_n4_F2_any_1
#print axioms op114_n4_partition2_1
#print axioms op114_n4_gate_table2_1
#print axioms op114_n4_two_block_1
#print axioms op114_n4_two_gate_1
#print axioms op114_n4_S2_all_2
#print axioms op114_n4_F2_any_2
#print axioms op114_n4_partition2_2
#print axioms op114_n4_gate_table2_2
#print axioms op114_n4_two_block_2
#print axioms op114_n4_two_gate_2
#print axioms op114_n4_S2_all_3
#print axioms op114_n4_F2_any_3
#print axioms op114_n4_partition2_3
#print axioms op114_n4_gate_table2_3
#print axioms op114_n4_two_block_3
#print axioms op114_n4_two_gate_3
#print axioms op114_n4_S2_all_4
#print axioms op114_n4_F2_any_4
#print axioms op114_n4_partition2_4
#print axioms op114_n4_gate_table2_4
#print axioms op114_n4_two_block_4
#print axioms op114_n4_two_gate_4
#print axioms op114_n4_not_6k_1_1_1
#print axioms op114_n4_not_6k_1_3_1
#print axioms op114_n4_not_6k_1_4_1
#print axioms op114_n4_not_6k_2_1_1
#print axioms op114_n4_not_6k_2_2_1
#print axioms op114_n4_not_6k_2_3_1
#print axioms op114_n4_not_6k_2_4_1
#print axioms op114_n4_not_6k_3_1_1
#print axioms op114_n4_not_6k_3_1_2
#print axioms op114_n4_not_6k_3_2_1
#print axioms op114_n4_not_6k_3_2_2
#print axioms op114_n4_not_6k_3_3_1
#print axioms op114_n4_not_6k_3_3_2
#print axioms op114_n4_not_6k_3_4_1
#print axioms op114_n4_not_6k_3_4_2

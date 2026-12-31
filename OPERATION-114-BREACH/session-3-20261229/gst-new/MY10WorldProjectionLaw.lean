-- Operation 114, seat MY10 (wave 19): BOSS'S MOVE 10 — THE WORLD PROJECTION OF THE ELEVEN EQUATIONS, AS EXACT
-- INTEGER LAWS, AIMED AT THE SHEET-ZERO PIECE.  GST-only.
-- Source: GST_V2_11_EQUATION_INTERCONNECTION_MASTER.md §7–§9 (ker07-snapshot): the digit polynomial `D_R(x)`,
-- the output polynomial `E_R(x) = D_(4R)(x)`, the carry polynomial `C_R(x)`, the master generating identity
-- `4 D_R(x) - E_R(x) = (3/x - 1) C_R(x)` (L271), the cross-world evaluation `E_∞(R) = (2/5) D_R(1/2)` (L256), the
-- general world projection `x = 3/K`, `4 D_R(3/K) - E_R(3/K) = (K-1) C_R(3/K)` (L332), and the modular shadow
-- `D_R(3/K) ≡ D_R(3) = R (mod K-1)` (L340).
-- Repository mathematics only: the ×4 cell law of PFDivisionFCarryGeometryLaw (`op114_pf_cell_mass`: the GST cell
-- `C_i + 4 d_i = e_i + 3 C_(i+1)` of the master file, L267), the determinant laws of PHDivisionHDeterminantLaw,
-- the Worldtrace tail chart of S5WorldtraceTailLaw.  Every evaluation is cleared to an integer identity with the
-- exact boundary term.  Every theorem carries a `-- LABEL:` line: RESTATEMENT (of which repository statement) or
-- NEW (which modules it combines).
-- Tactics: exact, apply, refine, intro, induction, rcases, rw, simp only (core rewriting lemmas), omega, decide on
-- closed numerals (≤ 4^10).  No sorry / admit / axiom / native_decide / set_option.
-- CONTENTS (LABEL in each docstring):
--   §1 RESTATEMENT  op114_my10_world_projection (EQ:332 with the exact boundary term), _cleared, _of_lt
--   §2 RESTATEMENT  op114_my10_world_shadow (EQ:340), _of_lt
--   §3 RESTATEMENT  op114_my10_binary_projection (L275), op114_my10_cross_world (EQ:256), _of_lt;
--      NEW          op114_my10_carry_flux_potential (EQ10 = the carry-flux potential, L277)
--   §4 NEW          op114_my10_quiet_world_law, op114_my10_quiet_child_law, op114_my10_quiet_projection
--                  (the exact no-go: on quiet rows the projection is the quiet polynomial identity)
--   §5 NEW          op114_my10_weighted_surplus (PH LAW 4 projected on every world K)
--   §6 NEW          op114_my10_sheet_zero_rows, op114_my10_sheet_zero_quiet_iff (S5 × PF),
--                  op114_my10_sheet_zero_exceptions, op114_my10_sheet_zero_loud (kernel numerals)
-- THE TARGET (every 4^K, K ≥ 5, has a ternary digit 2) IS NOT PROVED HERE; §4 and §6 state exactly why the
-- world projection alone does not reach it.
-- Harness: operation-114/wave-19/MY10 (byte-exact definitions + verbatim ingredient statements; core Lean 4.33).
import PFDivisionFCarryGeometryLaw
import PHDivisionHDeterminantLaw
import S5WorldtraceTailLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## 0. The world-weighted sums (new objects) -/

/-- **THE WORLD-WEIGHTED ROW SUM.**  For a row function `f` (a digit word, a carry word, ...), the cardinality `K`
and `N` rows: `Σ_{i<N} f i * 3^i * K^(N-1-i)`, i.e. `K^(N-1) * F(3/K)` for the polynomial `F(x) = Σ f i x^i`.
Recursion: `W 0 = 0`, `W (N+1) = K * W N + f N * 3^N`. -/
def op114_my10_wsum (f : Nat → Nat) (K N : Nat) : Nat :=
  match N with
  | 0 => 0
  | N+1 => K * op114_my10_wsum f K N + f N * 3 ^ N

/-- **THE BINARY-COORDINATE ROW SUM** (`x = 1/2`, the world `K = 6` of the master file §7):
`Σ_{i<N} f i * 2^(N-1-i)`, i.e. `2^(N-1) * F(1/2)`.  Recursion: `B 0 = 0`, `B (N+1) = 2 * B N + f N`. -/
def op114_my10_bsum (f : Nat → Nat) (N : Nat) : Nat :=
  match N with
  | 0 => 0
  | N+1 => 2 * op114_my10_bsum f N + f N

/-- **EQ10, THE WEIGHTED NORMALIZED RESIDUE SUM** (master file L45, L256), for a number `R`:
`Σ_{p<N} 6^(N-1-p) * (R % 3^(p+1))`, i.e. `6^(N-1) * Σ_{p<N} 2^(-p) * (R % 3^(p+1)) / 3^(p+1)`.
Recursion: `E 0 = 0`, `E (N+1) = 6 * E N + R % 3^(N+1)`. -/
def op114_my10_eres (R N : Nat) : Nat :=
  match N with
  | 0 => 0
  | N+1 => 6 * op114_my10_eres R N + R % 3 ^ (N+1)

/-- **THE V-WEIGHTED INTEGER ROW SUM**: `Σ_{p<P} f p * 3^p * K^(P-p)` over the integers (no division).
Recursion: `V 0 = 0`, `V (P+1) = K * (V P + f P * 3^P)`. -/
def op114_my10_vsum (f : Nat → Int) (K : Int) (P : Nat) : Int :=
  match P with
  | 0 => 0
  | P+1 => K * (op114_my10_vsum f K P + f P * 3 ^ P)

theorem op114_my10_wsum_zero (f : Nat → Nat) (K : Nat) : op114_my10_wsum f K 0 = 0 := rfl

theorem op114_my10_wsum_succ (f : Nat → Nat) (K N : Nat) :
    op114_my10_wsum f K (N+1) = K * op114_my10_wsum f K N + f N * 3 ^ N := rfl

theorem op114_my10_bsum_zero (f : Nat → Nat) : op114_my10_bsum f 0 = 0 := rfl

theorem op114_my10_bsum_succ (f : Nat → Nat) (N : Nat) :
    op114_my10_bsum f (N+1) = 2 * op114_my10_bsum f N + f N := rfl

theorem op114_my10_eres_zero (R : Nat) : op114_my10_eres R 0 = 0 := rfl

theorem op114_my10_eres_succ (R N : Nat) :
    op114_my10_eres R (N+1) = 6 * op114_my10_eres R N + R % 3 ^ (N+1) := rfl

theorem op114_my10_vsum_zero (f : Nat → Int) (K : Int) : op114_my10_vsum f K 0 = 0 := rfl

theorem op114_my10_vsum_succ (f : Nat → Int) (K : Int) (P : Nat) :
    op114_my10_vsum f K (P+1) = K * (op114_my10_vsum f K P + f P * 3 ^ P) := rfl

/-- The carries of `R` vanish at and above every row `p` with `4 * R < 3^p` (the carry is a quotient). -/
theorem op114_my10_carry4_eq_zero_of_lt (R p : Nat) (h : 4 * R < 3 ^ p) : carry4 R p = 0 := by
  unfold carry4
  rw [Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.mod_le R (3 ^ p))) h)]

/-! ## 1. THE WORLD PROJECTION (master file §9, L332) as an exact integer identity -/

/-- **THE WORLD PROJECTION, EXACT INTEGER FORM.**  For every `R`, every cardinality `K` and every block of `N` rows:
`4 * W(d) + W(C) = W(e) + K * W(C) + 3^N * C_N` — this is `4 D_R(3/K) - E_R(3/K) = (K-1) C_R(3/K)` cleared of
denominators, with the exact boundary term `3^N * carry4 R N` of the block.  (The master file sums the cell law
`C_i + 4 d_i = e_i + 3 C_(i+1)` to infinity; a finite block carries its outgoing carry.)
LABEL: RESTATEMENT of EQ:332 / master L271 (proved from PF `op114_pf_cell_mass`, `op114_pf_carry4_zero`). -/
theorem op114_my10_world_projection (R K N : Nat) :
    4 * op114_my10_wsum (digit3 R) K N + op114_my10_wsum (carry4 R) K N
      = op114_my10_wsum (digit3 (4 * R)) K N + K * op114_my10_wsum (carry4 R) K N + 3 ^ N * carry4 R N := by
  induction N with
  | zero =>
      simp only [op114_my10_wsum_zero, Nat.pow_zero, op114_pf_carry4_zero, Nat.mul_zero, Nat.add_zero,
        Nat.zero_add, Nat.mul_one]
  | succ N ih =>
      have hcell : carry4 R N + 4 * digit3 R N = digit3 (4 * R) N + 3 * carry4 R (N+1) := op114_pf_cell_mass R N
      have hK : K * (4 * op114_my10_wsum (digit3 R) K N + op114_my10_wsum (carry4 R) K N)
          = K * (op114_my10_wsum (digit3 (4 * R)) K N + K * op114_my10_wsum (carry4 R) K N
              + 3 ^ N * carry4 R N) := congrArg (fun x => K * x) ih
      have hc := congrArg (fun x => 3 ^ N * x) hcell
      simp only [op114_my10_wsum_succ, Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] at hK hc ⊢
      omega

/-- **EQ:332 CLEARED** (`4 D_R(3/K) - E_R(3/K) = (K-1) C_R(3/K)`): on a block whose outgoing carry vanishes the
world projection has no boundary term, exactly as printed in the master file.
LABEL: RESTATEMENT of EQ:332 (from the theorem above). -/
theorem op114_my10_world_projection_cleared (R K N : Nat) (hK : 1 ≤ K) (hN : carry4 R N = 0) :
    4 * op114_my10_wsum (digit3 R) K N
      = op114_my10_wsum (digit3 (4 * R)) K N + (K - 1) * op114_my10_wsum (carry4 R) K N := by
  have h := op114_my10_world_projection R K N
  rw [hN, Nat.mul_zero, Nat.add_zero] at h
  rw [Nat.sub_mul]
  have hKC : 1 * op114_my10_wsum (carry4 R) K N ≤ K * op114_my10_wsum (carry4 R) K N :=
    Nat.mul_le_mul_right _ hK
  omega

/-- Every `R` has blocks with vanishing outgoing carry: every block starting at or above `3^N > 4 R`.
LABEL: NEW (definitional). -/
theorem op114_my10_world_projection_of_lt (R K N : Nat) (hK : 1 ≤ K) (hR : 4 * R < 3 ^ N) :
    4 * op114_my10_wsum (digit3 R) K N
      = op114_my10_wsum (digit3 (4 * R)) K N + (K - 1) * op114_my10_wsum (carry4 R) K N :=
  op114_my10_world_projection_cleared R K N hK (op114_my10_carry4_eq_zero_of_lt R N hR)

/-! ## 2. The modular shadow `D_R(3/K) ≡ R (mod K-1)` (master file §9, L334-342) -/

/-- `K ≡ 1 (mod K-1)` for `K ≥ 3`. -/
theorem op114_my10_K_mod (K : Nat) (hK : 3 ≤ K) : K % (K - 1) = 1 := by
  have h : (K - 1 + 1) % (K - 1) = 1 % (K - 1) := Nat.add_mod_left _ _
  rw [show K - 1 + 1 = K from by omega, Nat.mod_eq_of_lt (by omega : 1 < K - 1)] at h
  exact h

/-- `R % 3^(N+1) = R % 3^N + d_N * 3^N`: the next digit is the next ternary block of the residue tower. -/
theorem op114_my10_residue_succ (R N : Nat) :
    R % 3 ^ (N+1) = R % 3 ^ N + digit3 R N * 3 ^ N := by
  have hpow : (3:Nat) ^ (N+1) = 3 ^ N * 3 := Nat.pow_succ 3 N
  have h1 : 3 * (R / 3 ^ N / 3) + R / 3 ^ N % 3 = R / 3 ^ N := Nat.div_add_mod _ _
  have h2 : 3 ^ N * (R / 3 ^ N) + R % 3 ^ N = R := Nat.div_add_mod _ _
  have hsplit : 3 ^ (N+1) * (R / 3 ^ N / 3) + (3 ^ N * (R / 3 ^ N % 3) + R % 3 ^ N) = R := by
    calc 3 ^ (N+1) * (R / 3 ^ N / 3) + (3 ^ N * (R / 3 ^ N % 3) + R % 3 ^ N)
        = (3 ^ N * 3) * (R / 3 ^ N / 3) + (3 ^ N * (R / 3 ^ N % 3) + R % 3 ^ N) := by rw [hpow]
      _ = 3 ^ N * (3 * (R / 3 ^ N / 3)) + (3 ^ N * (R / 3 ^ N % 3) + R % 3 ^ N) := by rw [Nat.mul_assoc]
      _ = (3 ^ N * (3 * (R / 3 ^ N / 3)) + 3 ^ N * (R / 3 ^ N % 3)) + R % 3 ^ N := by rw [Nat.add_assoc]
      _ = 3 ^ N * (3 * (R / 3 ^ N / 3) + R / 3 ^ N % 3) + R % 3 ^ N := by rw [← Nat.mul_add]
      _ = 3 ^ N * (R / 3 ^ N) + R % 3 ^ N := by rw [h1]
      _ = R := h2
  have hlt : 3 ^ N * (R / 3 ^ N % 3) + R % 3 ^ N < 3 ^ (N+1) := by
    have ha : R / 3 ^ N % 3 < 3 := Nat.mod_lt _ (by decide : (0:Nat) < 3)
    have hb : R % 3 ^ N < 3 ^ N :=
      Nat.mod_lt R (show (0:Nat) < 3 ^ N from Nat.pow_pos (by decide : (0:Nat) < 3))
    have hc : 3 ^ N * (R / 3 ^ N % 3) ≤ 3 ^ N * 2 := Nat.mul_le_mul_left _ (by omega)
    rw [hpow]
    calc 3 ^ N * (R / 3 ^ N % 3) + R % 3 ^ N < 3 ^ N * (R / 3 ^ N % 3) + 3 ^ N :=
          Nat.add_lt_add_left hb _
      _ ≤ 3 ^ N * 2 + 3 ^ N := Nat.add_le_add_right hc _
      _ = 3 ^ N * (2 + 1) := by rw [show 3 ^ N * 2 + 3 ^ N = 3 ^ N * 2 + 3 ^ N * 1 from by rw [Nat.mul_one],
        Nat.mul_add]
      _ = 3 ^ N * 3 := congrArg (fun x => 3 ^ N * x) (by decide : (2:Nat) + 1 = 3)
  have h0 : (3 ^ (N+1) * (R / 3 ^ N / 3) + (3 ^ N * (R / 3 ^ N % 3) + R % 3 ^ N)) % 3 ^ (N+1)
      = (3 ^ N * (R / 3 ^ N % 3) + R % 3 ^ N) % 3 ^ (N+1) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  have h := congrArg (fun r => r % 3 ^ (N+1)) hsplit.symm
  rw [h0, Nat.mod_eq_of_lt hlt] at h
  unfold digit3
  rw [Nat.mul_comm, Nat.add_comm (R % 3 ^ N) (3 ^ N * (R / 3 ^ N % 3))]
  exact h

/-- **THE MODULAR SHADOW, EXACT FORM** (master file L340: `D_R(3/K) ≡ D_R(3) = R (mod K-1)`): for `K ≥ 3` the
world-weighted digit sum of `N` rows is congruent to the residue `R % 3^N` modulo `K-1`, for every `N` — hence
`K^(N-1) D_R(3/K) ≡ R (mod K-1)` as soon as `R < 3^N`.
LABEL: RESTATEMENT of EQ:340 (proved from the recursion and `K ≡ 1`). -/
theorem op114_my10_world_shadow (R K : Nat) (hK : 3 ≤ K) :
    ∀ N, op114_my10_wsum (digit3 R) K N % (K - 1) = (R % 3 ^ N) % (K - 1) := by
  intro N
  induction N with
  | zero => simp [op114_my10_wsum_zero, Nat.pow_zero, Nat.mod_one]
  | succ N ih =>
      have hmod : (K * op114_my10_wsum (digit3 R) K N) % (K - 1) = op114_my10_wsum (digit3 R) K N % (K - 1) := by
        rw [Nat.mul_mod, op114_my10_K_mod K hK, Nat.one_mul, Nat.mod_mod]
      rw [op114_my10_wsum_succ, Nat.add_mod, hmod, ih, ← Nat.add_mod, op114_my10_residue_succ]

/-- The shadow in the form printed in the master file: `R < 3^N` gives `D_R(3/K) ≡ R (mod K-1)`.
LABEL: RESTATEMENT of EQ:340 (from the theorem above). -/
theorem op114_my10_world_shadow_of_lt (R K N : Nat) (hK : 3 ≤ K) (hR : R < 3 ^ N) :
    op114_my10_wsum (digit3 R) K N % (K - 1) = R % (K - 1) := by
  rw [op114_my10_world_shadow R K hK N, Nat.mod_eq_of_lt hR]

/-! ## 3. The binary coordinate `x = 1/2`: the world `K = 6` (master file §7) -/

/-- **THE BINARY PROJECTION.**  With weights `2^(N-1-i)`: `4 * B(d) = B(e) + 5 * B(C) + 3 * C_N`.  This is
`4 D_R(1/2) - E_R(1/2) = 5 C_R(1/2)` (master L275) cleared of denominators, with the exact boundary term.
The factor five is `3/x - 1` at `x = 1/2`, i.e. `6 - 1`, forced by the cell law.
LABEL: RESTATEMENT of master L275 (proved from PF `op114_pf_cell_mass`, `op114_pf_carry4_zero`). -/
theorem op114_my10_binary_projection (R N : Nat) :
    4 * op114_my10_bsum (digit3 R) N
      = op114_my10_bsum (digit3 (4 * R)) N + 5 * op114_my10_bsum (carry4 R) N + 3 * carry4 R N := by
  induction N with
  | zero => simp only [op114_my10_bsum_zero, op114_pf_carry4_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  | succ N ih =>
      have hcell : carry4 R N + 4 * digit3 R N = digit3 (4 * R) N + 3 * carry4 R (N+1) := op114_pf_cell_mass R N
      simp only [op114_my10_bsum_succ] at ih ⊢
      omega

/-- **THE CROSS-WORLD EVALUATION** (master file L256: `E_∞(R) = (2/5) D_R(1/2)`), cleared of denominators and
exact for every block: `5 * EQ10(R, N+1) + R % 3^(N+1) = 2 * 3^(N+1) * B(d, N+1)`.  Divided by `5 * 6^N` this
reads `Σ_{p≤N} 6^(-p) (R % 3^(p+1)) + R % 3^(N+1) / (5 * 6^N) = (6/5) * Σ_{i≤N} d_i 2^(-i)`, i.e.
`3 * E_∞(R) = (6/5) D_R(1/2)`, i.e. `E_∞(R) = (2/5) D_R(1/2)`, once `R < 3^(N+1)`.  The `5` is `6 - 1`: it
comes out of the geometric sum `Σ_{p≥0} 6^(-p) = 6/5` of the world `x = 1/2 = 3/6` (weights `2^(-p) 3^(-p)`),
the same `5 = 3/x - 1` as in the binary projection.  (The eleven-equation source file defining EQ10 is not in
the clone; the weights are those of the master file's own description, "weighted normalized residue sum",
and the identity above is the exact content of its L256.)
LABEL: RESTATEMENT of EQ:256 (exact integer form). -/
theorem op114_my10_cross_world (R : Nat) : ∀ N,
    5 * op114_my10_eres R (N+1) + R % 3 ^ (N+1) = 2 * 3 ^ (N+1) * op114_my10_bsum (digit3 R) (N+1) := by
  intro N
  induction N with
  | zero =>
      show 5 * (6 * 0 + R % 3 ^ 1) + R % 3 ^ 1 = 2 * 3 ^ 1 * (2 * 0 + digit3 R 0)
      rw [Nat.pow_one]
      unfold digit3
      rw [Nat.pow_zero, Nat.div_one]
      omega
  | succ N ih =>
      rw [op114_my10_eres_succ, op114_my10_bsum_succ, op114_my10_residue_succ R (N+1)]
      rw [Nat.pow_succ 3 (N+1), Nat.mul_comm (3 ^ (N+1)) 3, Nat.mul_comm (digit3 R (N+1)) (3 ^ (N+1))]
      rw [Nat.mul_assoc 2 (3 * 3 ^ (N+1)) (2 * op114_my10_bsum (digit3 R) (N+1) + digit3 R (N+1)),
        Nat.mul_assoc 3 (3 ^ (N+1)) (2 * op114_my10_bsum (digit3 R) (N+1) + digit3 R (N+1)),
        Nat.mul_add (3 ^ (N+1)) (2 * op114_my10_bsum (digit3 R) (N+1)) (digit3 R (N+1)),
        Nat.mul_add 3 (3 ^ (N+1) * (2 * op114_my10_bsum (digit3 R) (N+1))) (3 ^ (N+1) * digit3 R (N+1)),
        Nat.mul_left_comm (3 ^ (N+1)) 2 (op114_my10_bsum (digit3 R) (N+1))]
      rw [Nat.mul_assoc] at ih
      omega

/-- **EQ:256 AS PRINTED**: for `R < 3^(N+1)` the cross-world evaluation is `5 * EQ10 + R = 2 * 3^(N+1) * D_R(1/2)`.
LABEL: RESTATEMENT of EQ:256 (from the theorem above). -/
theorem op114_my10_cross_world_of_lt (R N : Nat) (hR : R < 3 ^ (N+1)) :
    5 * op114_my10_eres R (N+1) + R = 2 * 3 ^ (N+1) * op114_my10_bsum (digit3 R) (N+1) := by
  rw [← op114_my10_cross_world R N, Nat.mod_eq_of_lt hR]

/-- **EQ10 IS THE GLOBAL CARRY-FLUX POTENTIAL** (master file L277): for `4 * R < 3^(N+1)`,
`4 * EQ10(R) = EQ10(4 R) + 2 * 3^(N+1) * B(C_R)`, i.e. `C_R(1/2) = 4 E_∞(R) - E_∞(4 R)`: the binary carry
potential is the cross-world evaluation of the parent minus that of the child, and the factor five of the
master identity cancels between the two cross-world evaluations.
LABEL: NEW (composition of the binary projection and the cross-world evaluation; PF cell law only). -/
theorem op114_my10_carry_flux_potential (R N : Nat) (hR : 4 * R < 3 ^ (N+1)) :
    4 * op114_my10_eres R (N+1)
      = op114_my10_eres (4 * R) (N+1) + 2 * 3 ^ (N+1) * op114_my10_bsum (carry4 R) (N+1) := by
  have hR1 : R < 3 ^ (N+1) := by omega
  have hA := op114_my10_cross_world_of_lt R N hR1
  have hB := op114_my10_cross_world_of_lt (4 * R) N hR
  have hb := op114_my10_binary_projection R (N+1)
  rw [op114_my10_carry4_eq_zero_of_lt R (N+1) hR, Nat.mul_zero, Nat.add_zero] at hb
  have hb' : 3 ^ (N+1) * (4 * op114_my10_bsum (digit3 R) (N+1))
      = 3 ^ (N+1) * (op114_my10_bsum (digit3 (4 * R)) (N+1) + 5 * op114_my10_bsum (carry4 R) (N+1)) :=
    congrArg (fun x => 3 ^ (N+1) * x) hb
  rw [Nat.mul_add, Nat.mul_left_comm (3 ^ (N+1)) 4 (op114_my10_bsum (digit3 R) (N+1)),
    Nat.mul_left_comm (3 ^ (N+1)) 5 (op114_my10_bsum (carry4 R) (N+1))] at hb'
  simp only [Nat.mul_assoc] at hA hB ⊢
  omega

/-! ## 4. The quiet band: what the projection says on rows without a digit two (PF quiet laws) -/

/-- **THE QUIET WORLD LAW (CARRY PART).**  On a quiet prefix `0..P` the world-weighted carry sum is three
times the world-weighted digit sum of the prefix `0..P-1`, at every cardinality `K`: on quiet rows the carry
word IS the digit word shifted by one (`op114_pf_quiet_carry_is_previous_digit`, `op114_pf_quiet_next_eq_digit`).
LABEL: NEW (PF quiet laws × the world-weighted sums). -/
theorem op114_my10_quiet_world_law (R K : Nat) : ∀ P : Nat, (∀ q, q ≤ P → digit3 R q ≠ 2) →
    op114_my10_wsum (carry4 R) K (P+1) = 3 * op114_my10_wsum (digit3 R) K P := by
  intro P
  induction P with
  | zero =>
      intro _
      -- REPAIR (lane run 52950571319): under Mathlib the simp list leaves `0 * 3 ^ 0 = 0`; close it explicitly.
      simp only [op114_my10_wsum_succ, op114_my10_wsum_zero, Nat.mul_zero, Nat.zero_add, op114_pf_carry4_zero,
        Nat.mul_zero] <;> decide
  | succ P ih =>
      intro hQ
      have hP := ih (fun q hq => hQ q (by omega))
      have hband := op114_pf_quiet_band R (P+1) hQ P (by omega)
      have hc : carry4 R (P+1) = digit3 R P :=
        op114_pf_quiet_next_eq_digit R P (hQ P (by omega)) hband.1
      rw [op114_my10_wsum_succ (carry4 R) K (P+1), op114_my10_wsum_succ (digit3 R) K P, hP, hc,
        Nat.pow_succ, Nat.mul_add,
        Nat.mul_left_comm K 3 (op114_my10_wsum (digit3 R) K P), Nat.mul_comm (digit3 R P) (3 ^ P),
        Nat.mul_comm (digit3 R P) (3 ^ P * 3), Nat.mul_assoc (3 ^ P) 3 (digit3 R P),
        Nat.mul_left_comm (3 ^ P) 3 (digit3 R P)]

/-- **THE QUIET CHILD LAW.**  On a quiet prefix `0..P` the world projection loses its carry: the child's word
is the parent's word plus its one-row shift, `W(e) = W(d) + 3 * W(d, previous)`, at every cardinality `K`.
This is the polynomial identity `E_R(x) = (1 + x) D_R(x)` of a quiet word, in every world.
LABEL: NEW (PF cell law × the quiet world law). -/
theorem op114_my10_quiet_child_law (R K P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) :
    op114_my10_wsum (digit3 (4 * R)) K (P+1)
      = op114_my10_wsum (digit3 R) K (P+1) + 3 * op114_my10_wsum (digit3 R) K P := by
  have hC := op114_my10_quiet_world_law R K P hQ
  have hband := op114_pf_quiet_band R P hQ P (Nat.le_refl _)
  have hc : carry4 R (P+1) = digit3 R P :=
    op114_pf_quiet_next_eq_digit R P (hQ P (Nat.le_refl _)) hband.1
  have h1 := op114_my10_world_projection R K (P+1)
  rw [hC, hc] at h1
  have hD : op114_my10_wsum (digit3 R) K (P+1)
      = K * op114_my10_wsum (digit3 R) K P + digit3 R P * 3 ^ P := op114_my10_wsum_succ _ _ _
  have h3 : 3 * op114_my10_wsum (digit3 R) K (P+1)
      = K * (3 * op114_my10_wsum (digit3 R) K P) + 3 * (3 ^ P * digit3 R P) := by
    rw [hD, Nat.mul_add, Nat.mul_left_comm K 3 (op114_my10_wsum (digit3 R) K P),
      Nat.mul_comm (digit3 R P) (3 ^ P)]
  rw [Nat.pow_succ 3 P, Nat.mul_assoc (3 ^ P) 3 (digit3 R P),
    Nat.mul_left_comm (3 ^ P) 3 (digit3 R P)] at h1
  omega

/-- **THE PROJECTION ON A QUIET PREFIX CARRIES NO CARRY.**  For a quiet prefix `0..P` and EVERY cardinality
`K`, the world projection is an identity of the digit word alone (the carry sum is `3 *` the shifted digit
sum and the outgoing carry is the digit `d_P`).  Consequence (the exact no-go of this seat): the world
projection restricted to quiet words is the polynomial identity of a quiet word and imposes nothing beyond
quietness; it cannot separate the quiet exceptions `4^1`, `4^4` from any hypothetical quiet sheet-zero power.
LABEL: NEW (composition of the three theorems above). -/
theorem op114_my10_quiet_projection (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) :
    ∀ K : Nat, 4 * op114_my10_wsum (digit3 R) K (P+1) + 3 * op114_my10_wsum (digit3 R) K P
      = op114_my10_wsum (digit3 (4 * R)) K (P+1) + 3 * K * op114_my10_wsum (digit3 R) K P
        + 3 ^ (P+1) * digit3 R P := by
  intro K
  have hC := op114_my10_quiet_world_law R K P hQ
  have hband := op114_pf_quiet_band R P hQ P (Nat.le_refl _)
  have hc : carry4 R (P+1) = digit3 R P :=
    op114_pf_quiet_next_eq_digit R P (hQ P (Nat.le_refl _)) hband.1
  have h1 := op114_my10_world_projection R K (P+1)
  rw [hC, hc, Nat.mul_left_comm K 3 (op114_my10_wsum (digit3 R) K P)] at h1
  rw [Nat.mul_assoc 3 K (op114_my10_wsum (digit3 R) K P)]
  omega

/-! ## 5. The world projection of the surplus law (PH × PF) -/

/-- **THE WEIGHTED SURPLUS LAW.**  On a quiet prefix `0..P` (`P ≥ 1`) the determinant surplus of PH
(`op114_ph_detSum`, PH LAW 4) projects onto every world `K`: with the weights `3^p K^(P-p)`,
`3 * Σ_{p<P} det_p 3^p K^(P-p) ≤ (K-3) Σ_{p<P} d_p 3^p K^(P-p) - K^(P+1) d_0 - 3 K^P d_1 + K 3^P d_P`.
The world `K = 9` (`x = 1/3`, modulus `8`) is the world in which PH's telescoping is exact (`K/3 = 1`);
at `K = 9` and `d_0 = 1` the right side is at most `0`: no surplus in the 9-world.
LABEL: NEW (PH `op114_ph_quiet_rowDet_eq` × PF `op114_pf_quiet_band`, `op114_pf_quiet_carry_is_previous_digit`). -/
theorem op114_my10_weighted_surplus (R : Nat) (K : Int) (hK : 0 ≤ K) : ∀ P : Nat, 1 ≤ P →
    (∀ q, q ≤ P → digit3 R q ≠ 2) →
    3 * op114_my10_vsum (op114_ph_rowDet R) K P
      ≤ (K - 3) * op114_my10_vsum (fun p => (digit3 R p : Int)) K P
        - K * (K ^ P * (digit3 R 0 : Int)) - 3 * (K ^ P * (digit3 R 1 : Int))
        + K * (3 ^ P * (digit3 R P : Int)) := by
  intro P
  induction P with
  | zero => intro h; omega
  | succ P ih =>
      intro hP hQ
      rcases Nat.eq_zero_or_pos P with h0 | hpos
      · subst h0
        have hd0 : op114_ph_rowDet R 0 = -(digit3 R 0 : Int) := by
          have h := @op114_ph_quiet_rowDet_eq R 1 hQ 0 (by omega)
          rw [op114_pf_carry4_zero] at h
          omega
        have hd1 : op114_my10_vsum (fun p => (digit3 R p : Int)) K (0+1) = K * (digit3 R 0 : Int) := by
          rw [op114_my10_vsum_succ, op114_my10_vsum_zero, Int.zero_add, Int.pow_zero, Int.mul_one]
        have hd2 : op114_my10_vsum (op114_ph_rowDet R) K (0+1) = K * -(digit3 R 0 : Int) := by
          rw [op114_my10_vsum_succ, op114_my10_vsum_zero, Int.zero_add, Int.pow_zero, Int.mul_one, hd0]
        rw [hd1, hd2, Int.pow_one, Int.pow_one, Int.sub_mul, Int.mul_neg, Int.mul_left_comm K 3 (digit3 R 1)]
        omega
      · have hqP : ∀ q, q ≤ P → digit3 R q ≠ 2 := fun q hq => hQ q (by omega)
        have ihP := ih (by omega) hqP
        have hrow := @op114_ph_quiet_rowDet_eq R (P+1) hQ P (by omega)
        have hsub : P - 1 + 1 = P := by omega
        have hcm := op114_pf_quiet_carry_is_previous_digit R (P+1) hQ (P-1) (by omega)
        rw [hsub] at hcm
        have hband := op114_pf_quiet_band R (P+1) hQ (P-1) (by omega)
        have hmul : (digit3 R (P-1) : Int) * (digit3 R (P+1) : Int) ≤ 1 * (digit3 R (P+1) : Int) :=
          Int.ofNat_le.mpr (Nat.mul_le_mul_right _ hband.2)
        have hdet : op114_ph_rowDet R P ≤ (digit3 R (P+1) : Int) - (digit3 R P : Int) := by
          rw [hrow, hcm]; omega
        have hpos3 : (0:Int) ≤ 3 * (K * 3 ^ P) :=
          Int.mul_nonneg (by decide) (Int.mul_nonneg hK (Int.pow_nonneg (by decide)))
        have m1 := Int.mul_le_mul_of_nonneg_left ihP hK
        have m2 := Int.mul_le_mul_of_nonneg_left hdet hpos3
        -- every term is put in the shape `literal * (K * atom)` or `literal * atom`
        rw [op114_my10_vsum_succ, op114_my10_vsum_succ, Int.pow_succ K P, Int.pow_succ 3 P]
        rw [Int.mul_add K (op114_my10_vsum (op114_ph_rowDet R) K P) (op114_ph_rowDet R P * 3 ^ P),
          Int.mul_comm (op114_ph_rowDet R P) (3 ^ P),
          Int.mul_add K (op114_my10_vsum (fun p => (digit3 R p : Int)) K P) (digit3 R P * 3 ^ P),
          Int.mul_comm (digit3 R P) (3 ^ P),
          Int.mul_assoc (K ^ P) K (digit3 R 0), Int.mul_left_comm (K ^ P) K (digit3 R 0),
          Int.mul_assoc (K ^ P) K (digit3 R 1), Int.mul_left_comm (K ^ P) K (digit3 R 1),
          Int.mul_assoc (3 ^ P) 3 (digit3 R (P+1)), Int.mul_left_comm (3 ^ P) 3 (digit3 R (P+1)),
          Int.mul_left_comm K 3 (3 ^ P * digit3 R (P+1))]
        rw [Int.mul_add 3 (K * op114_my10_vsum (op114_ph_rowDet R) K P) (K * (3 ^ P * op114_ph_rowDet R P)),
          Int.mul_add (K - 3) (K * op114_my10_vsum (fun p => (digit3 R p : Int)) K P)
            (K * (3 ^ P * digit3 R P)),
          Int.sub_mul K 3 (K * op114_my10_vsum (fun p => (digit3 R p : Int)) K P),
          Int.sub_mul K 3 (K * (3 ^ P * digit3 R P))]
        rw [Int.mul_add K ((K - 3) * op114_my10_vsum (fun p => (digit3 R p : Int)) K P
              - K * (K ^ P * digit3 R 0) - 3 * (K ^ P * digit3 R 1)) (K * (3 ^ P * digit3 R P)),
          Int.mul_sub K ((K - 3) * op114_my10_vsum (fun p => (digit3 R p : Int)) K P
              - K * (K ^ P * digit3 R 0)) (3 * (K ^ P * digit3 R 1)),
          Int.mul_sub K ((K - 3) * op114_my10_vsum (fun p => (digit3 R p : Int)) K P) (K * (K ^ P * digit3 R 0)),
          Int.sub_mul K 3 (op114_my10_vsum (fun p => (digit3 R p : Int)) K P),
          Int.mul_sub K (K * op114_my10_vsum (fun p => (digit3 R p : Int)) K P) (3 * op114_my10_vsum (fun p => (digit3 R p : Int)) K P),
          Int.mul_left_comm K 3 (op114_my10_vsum (fun p => (digit3 R p : Int)) K P),
          Int.mul_left_comm K 3 (op114_my10_vsum (op114_ph_rowDet R) K P),
          Int.mul_left_comm K 3 (K ^ P * digit3 R 1)] at m1
        rw [Int.mul_sub (3 * (K * 3 ^ P)) (digit3 R (P+1)) (digit3 R P),
          Int.mul_assoc 3 (K * 3 ^ P) (digit3 R (P+1)), Int.mul_assoc K (3 ^ P) (digit3 R (P+1)),
          Int.mul_assoc 3 (K * 3 ^ P) (digit3 R P), Int.mul_assoc K (3 ^ P) (digit3 R P),
          Int.mul_assoc 3 (K * 3 ^ P) (op114_ph_rowDet R P),
          Int.mul_assoc K (3 ^ P) (op114_ph_rowDet R P)] at m2
        omega

/-! ## 6. The sheet-zero piece: rows of `4 * 64^m` through the projection (S5 × PF) -/

/-- **THE ROWS OF A SHEET-ZERO POWER.**  `4^(3m+1) = 4 * 64^m = 4 + 252 * H_m` with `H_m = (64^m - 1)/63`
the Worldtrace tail (S5 `op114_s5_dust_chart`): rows 0, 1 are `1, 1`, and row `q + 2` is row `q` of
`28 * H_m` (S5 `op114_s5_dust_row_shift`).
LABEL: NEW bridge (S5 `op114_s5_dust_chart`, `op114_s5_dust_row_shift` × PF `op114_pf_digit3_eq_gstDigitS`). -/
theorem op114_my10_sheet_zero_rows (m : Nat) :
    digit3 (4 ^ (1 + 3 * m)) 0 = 1 ∧ digit3 (4 ^ (1 + 3 * m)) 1 = 1 ∧
      ∀ q, digit3 (4 ^ (1 + 3 * m)) (q + 2) = digit3 (28 * op114_s5_wtTail m) q := by
  have hchart := op114_s5_dust_chart m
  refine ⟨?_, ?_, fun q => ?_⟩
  · show 4 ^ (1 + 3 * m) / 3 ^ 0 % 3 = 1
    rw [Nat.pow_zero, Nat.div_one, hchart]
    have h : (4:Nat) + 252 * op114_s5_wtTail m = 4 + 3 * (84 * op114_s5_wtTail m) := by omega
    rw [h, Nat.add_mul_mod_self_left]
  · show 4 ^ (1 + 3 * m) / 3 ^ 1 % 3 = 1
    rw [Nat.pow_one, hchart]
    have h : (4:Nat) + 252 * op114_s5_wtTail m = 4 + 3 * (84 * op114_s5_wtTail m) := by omega
    rw [h, Nat.add_mul_div_left _ _ (by decide : (0:Nat) < 3)]
    have h2 : 4 / 3 + 84 * op114_s5_wtTail m = 1 + 3 * (28 * op114_s5_wtTail m) := by omega
    rw [h2, Nat.add_mul_mod_self_left]
  · rw [op114_pf_digit3_eq_gstDigitS, op114_pf_digit3_eq_gstDigitS, op114_s5_dust_row_shift m q]

/-- **THE SHEET-ZERO PIECE THROUGH THE PROJECTION.**  A sheet-zero power `4^(3m+1)` is quiet if and only if
`28 * H_m` is quiet (`H_m` the Worldtrace tail): the projection on its quiet prefix sees exactly the rows of
`28 * H_m`.  This is a NECESSARY AND SUFFICIENT condition — a restatement of the sheet-zero piece, not a
separation: `28 * H` quiet does not imply `H` quiet (python: `H = 703 = 200222_3`, `28 * 703 = 3^9 + 1`).
LABEL: NEW bridge (S5 × the row law above). -/
theorem op114_my10_sheet_zero_quiet_iff (m : Nat) :
    (∀ q, digit3 (4 ^ (1 + 3 * m)) q ≠ 2) ↔ (∀ q, digit3 (28 * op114_s5_wtTail m) q ≠ 2) := by
  have hrows := op114_my10_sheet_zero_rows m
  constructor
  · intro h q
    rw [← hrows.2.2 q]
    exact h (q + 2)
  · intro h q
    rcases Nat.lt_or_ge q 2 with hq | hq
    · rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · rw [hrows.1]; decide
      · rw [hrows.2.1]; decide
    · have hq2 : q = (q - 2) + 2 := by omega
      rw [hq2, hrows.2.2 (q - 2)]
      exact h (q - 2)

/-- The quiet sheet-zero exceptions `m = 0, 1` (`K = 1, 4`): `4 = 11_3` and `256 = 100111_3` have no digit two
on every row up to their length.  Closed numerals.  LABEL: NEW (kernel computation). -/
theorem op114_my10_sheet_zero_exceptions :
    (∀ q, q ≤ 2 → digit3 (4 ^ 1) q ≠ 2) ∧ (∀ q, q ≤ 6 → digit3 (4 ^ 4) q ≠ 2) := by
  decide

/-- The next sheet-zero powers are loud: `4^7 = 21112211_3` has digit two at row 2, `4^10` at row 7.
Closed numerals.  LABEL: NEW (kernel computation). -/
theorem op114_my10_sheet_zero_loud :
    digit3 (4 ^ (1 + 3 * 2)) 2 = 2 ∧ digit3 (4 ^ (1 + 3 * 3)) 7 = 2 := by
  decide

#print axioms op114_my10_wsum_zero
#print axioms op114_my10_wsum_succ
#print axioms op114_my10_bsum_zero
#print axioms op114_my10_bsum_succ
#print axioms op114_my10_eres_zero
#print axioms op114_my10_eres_succ
#print axioms op114_my10_vsum_zero
#print axioms op114_my10_vsum_succ
#print axioms op114_my10_carry4_eq_zero_of_lt
#print axioms op114_my10_world_projection
#print axioms op114_my10_world_projection_cleared
#print axioms op114_my10_world_projection_of_lt
#print axioms op114_my10_K_mod
#print axioms op114_my10_residue_succ
#print axioms op114_my10_world_shadow
#print axioms op114_my10_world_shadow_of_lt
#print axioms op114_my10_binary_projection
#print axioms op114_my10_cross_world
#print axioms op114_my10_cross_world_of_lt
#print axioms op114_my10_carry_flux_potential
#print axioms op114_my10_quiet_world_law
#print axioms op114_my10_quiet_child_law
#print axioms op114_my10_quiet_projection
#print axioms op114_my10_weighted_surplus
#print axioms op114_my10_sheet_zero_rows
#print axioms op114_my10_sheet_zero_quiet_iff
#print axioms op114_my10_sheet_zero_exceptions
#print axioms op114_my10_sheet_zero_loud

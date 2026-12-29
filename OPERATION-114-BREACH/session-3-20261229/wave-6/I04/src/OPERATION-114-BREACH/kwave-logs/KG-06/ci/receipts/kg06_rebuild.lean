/-
  KG-06 — INDEPENDENT REBUILD (adversarial audit artifact)
  Operation 114 / K-WAVE, seat KG-06 (the Lean lane's attack dog).

  PURPOSE: rebuild ONE proof from scratch, by a DIFFERENT route than the seat's,
  and check statement-exactness against the campaign's frozen forms. Targets:

  (1) The R2 rung (Theorem 1) — KF-01's route: factorization 4^(3m+2) = 64^m*16
      (Nat.pow_add + Nat.pow_mul) + induction on 64^m (Nat.pow_succ) + omega
      bridges. MY route: induction on m stepping the EXPONENT by +3
      (4^((3m+2)+3) = 4^(3m+2) * 4^3 via Nat.pow_add + Nat.mul_mod + closed
      numerals), digit bridge by omega. No factorization lemma, no Nat.pow_mul,
      no Nat.pow_succ — disjoint machinery.

  (2) kill_13 rebuilt at the ALTERNATE witness p = 14 (KF-04/KF-05 use p = 10;
      the machine table says 4^13 has 2s at columns {10, 14}).

  (3) Statement-exactness: the statements below are KF-01's charter-literal
      statement, KF-04's thm1 statement (with d unfolded), and the brief's
      SHARED-CONTEXT §1 target form — verbatim.

  Lean 4.37.1 core, zero imports. Compile: lean kg06_rebuild.lean
-/

namespace KG06

/-- Campaign digit function (brief §1, frozen): d_p(X) = (X / 3^p) % 3. -/
def td (p x : Nat) : Nat := (x / 3 ^ p) % 3

/- ════════ (1) THE R2 RUNG, MY OWN ROUTE ════════

    Base:    4^2 = 16 ≡ 7 (mod 9)                      (closed numeral).
    Step:    4^((3m+2)+3) = 4^(3m+2) · 4^3 = 4^(3m+2) · 64,
             and (x · 64) % 9 = (x%9)·(64%9) % 9 = (x%9)·1 % 9,
             so the residue 7 is preserved.            (Nat.mul_mod, numerals) -/

/-- The induction step: residue 7 survives adding 3 to the exponent. -/
theorem step_res (m : Nat) (h : 4 ^ (3 * m + 2) % 9 = 7) :
    4 ^ (3 * (m + 1) + 2) % 9 = 7 := by
  have he : 3 * (m + 1) + 2 = (3 * m + 2) + 3 := by omega
  rw [he, Nat.pow_add]
  have h43 : (4 : Nat) ^ 3 = 64 := rfl
  have h64 : (64 : Nat) % 9 = 1 := rfl
  rw [h43, Nat.mul_mod, h, h64, Nat.mul_one]
  -- goal `7 % 9 = 7` is closed by the rewrite's automatic rfl (closed numeral)

/-- The mod-9 residue law, MY route: induction on m with exponent step +3. -/
theorem r2_res (m : Nat) : 4 ^ (3 * m + 2) % 9 = 7 := by
  induction m with
  | zero => rfl                      -- 4^2 % 9 = 16 % 9 = 7 : closed numeral
  | succ m ih => exact step_res m ih

/-- My own digit bridge: X ≡ 7 (mod 9) ⟹ (X/3) % 3 = 2 (7 = 21₃). -/
theorem dig_bridge (X : Nat) (h : X % 9 = 7) : (X / 3) % 3 = 2 := by omega

/-- THE R2 RUNG — KF-01's CHARTER-LITERAL STATEMENT, my route:
    d_1(4^(3m+2)) = 2 for every m ≥ 0 (statement verbatim from theorem1.lean). -/
theorem kg_r2_kill (m : Nat) : (4 ^ (3 * m + 2) / 3 ^ 1) % 3 = 2 := by
  rw [Nat.pow_one]
  exact dig_bridge _ (r2_res m)

/-- KF-04's certificate.lean §3 statement (`thm1`), same theorem, my route. -/
theorem kg_thm1 (m : Nat) : td 1 (4 ^ (3 * m + 2)) = 2 := kg_r2_kill m

/-- The reduction-ready face form (KF-01 §6 `r2_face_kill`, statement verbatim):
    EVERY exponent K ≡ 2 (mod 3) is dead — witness p = 1. -/
theorem kg_r2_face (K : Nat) (h : K % 3 = 2) : ∃ p, td p (4 ^ K) = 2 := by
  have hm : K = 3 * (K / 3) + 2 := by omega
  rw [hm]
  exact ⟨1, kg_thm1 (K / 3)⟩

/- ════════ (2) kill_13 AT THE ALTERNATE WITNESS ════════
    KF-04/KF-05: ⟨10, by decide⟩. The table's other 2-column of 4^13 is 14:
    4^13 = 67,108,864 = 11200021111001111₃; 67,108,864 / 3^14 = 4;
    4 % 3 = 1 — WAIT: that is the digit check for p = 14, done by the kernel
    below. (Adversarial self-note: 3^14 = 4,782,969; 67,108,864 / 4,782,969
    = 14; 14 % 3 = 2 ✓.) -/
theorem kg_kill_13_alt : ∃ p, (4 ^ 13 / 3 ^ p) % 3 = 2 := ⟨14, by decide⟩

/-- And K = 12 at its single certified column (KE-07: [10]) — sanity re-check. -/
theorem kg_kill_12 : ∃ p, (4 ^ 12 / 3 ^ p) % 3 = 2 := ⟨10, by decide⟩

/- ════════ (3) NEGATIVE CONTROLS (the kernel must REFUTE these) ════════
    (as examples with `decide` on the FALSE statement they fail to compile;
    we instead prove the refutations, which MUST compile) -/
theorem kg_refute_wrong_witness_12 : ¬ ((4 ^ 12 / 3 ^ 11) % 3 = 2) := by decide
theorem kg_refute_wrong_value_12 : ¬ ((4 ^ 12 / 3 ^ 10) % 3 = 1) := by decide

end KG06

-- Receipts: axiom audit (must be standard-three only; no sorryAx/ofReduceBool).
#print axioms KG06.step_res
#print axioms KG06.r2_res
#print axioms KG06.dig_bridge
#print axioms KG06.kg_r2_kill
#print axioms KG06.kg_thm1
#print axioms KG06.kg_r2_face
#print axioms KG06.kg_kill_13_alt
#print axioms KG06.kg_kill_12
#print axioms KG06.kg_refute_wrong_witness_12
#print axioms KG06.kg_refute_wrong_value_12

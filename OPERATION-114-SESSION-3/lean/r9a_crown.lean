/-
r9a_crown.lean — SELECTOR ROUND r9a — THE CROWN: THE OPEN PROPOSITION IN EVERY EQUIVALENT FORM THE LANE
HAS PROVED, THE PORTRAIT OF A SHADOW, AND THE LOUD MAJORITY (Operation 114, session 3).

Lean 4.33.0-rc2 core only.  This file imports the lane modules `r1a_roof`, `r1b_runs`, `r1c_tree_gate`,
`r1d_statement`, `r2a_guarded`, `r2b_least`, `r3a_descent`, `r4a_kill`, `r4b_phi`, `r4c_transducers`,
`r4d_element`, `r5c_small`, `r6a_selector`, `r6b_distances`, `r7a_generator`, `r7b_modpow` and
`r7c_records`, and contains no new mathematics: every proof is an assembly of the lane's theorems.  No
placeholders, no new axioms, no kernel-bypass tactics, no kernel evaluation beyond the closed numerals
of the lane (3 ^ 7 = 2187, 0 < 3), and no `exponentiation.threshold`.

Vocabulary of the lane.  `d p x = x / 3 ^ p % 3` (LSB-indexed ternary digit).  The modules R1A, R1B,
R1C, R1D, R4C, R4D and R6B each define `quiet x := ∀ p, d p x ≠ 2` in their own namespace; the
definitions are the same expression, and this file passes a proof of one to a theorem expecting another
(the elaborator unfolds both).  The file `r3a_descent.lean` declares no namespace: its theorems
(`gate_of_state_selector`, `least_descent_column`, `loud_of_lowest_two`, `rung_two`) live at the root
and are quoted here without a prefix.  A SHADOW is `R4D.Shadow m := R4D.quiet (4 ^ m)` (the monolith's
`EternallyShadowed m`): no ternary digit of 4 ^ m equals 2.

Part 1 — THE OPEN PROPOSITION in its equivalent forms (closed theorems, no hypothesis):
  * `gate_iff_tree_gate`        : `R1D.Gate ↔ R2B.TreeGate`                         (r2b_least);
  * `gate_iff_erdos_ternary_2`  : `R1D.Gate ↔ R1D.ErdosTernary2`                     (r1d, r2b);
  * `gate_iff_no_shadow`        : `R1D.Gate ↔ ∀ m, 5 ≤ m → ¬ Shadow m`              (the gate unfolded);
  * `gate_iff_shadow_set`       : `R1D.Gate ↔ (∀ m, Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4)` (r4d_element);
  * `gate_iff_socket`           : `R1D.Gate ↔ R6A.ustar_socket`                     (r6a_selector);
  * `gate_iff_all`              : the chain of the four forms of the brief;
  * `equivalent_forms`          : the same equivalences as a conjunction.
Part 2 — THE SUFFICIENT CONDITIONS that are NOT proved and are displayed as hypotheses
  (`sufficient_conditions`): the cut selector (r1a_roof), the state selector (r3a_descent), the
  candidate kill bound `R7C.KillBound5` (r7c_records), any sub-linear window (r4a_kill), the three
  selector lanes (r6a_selector), the socket (r6a_selector), the two faces (r1d_statement) and the
  general least-counterexample selector (r1a_roof).
Part 3 — THE FULL PORTRAIT OF A SHADOW (`shadow_portrait`): every necessary condition the lane has
  proved for a shadow m ≥ 5, and `least_counterexample_portrait` for a least counterexample.
Part 4 — THE LOUD MAJORITY (`loud_majority`): what is proved unconditionally about exponents in
  general.

Refuted or restricted forms (exact arithmetic, `../scripts/r9a_check.py`; see the comments):
  * "a shadow m ≥ 5 has no proper cut" is NOT a theorem of the lane for every shadow: the no-cut law
    (`R1A.least_counterexample_no_cut`) needs that m is the least counterexample.  What holds for
    every shadow is the descent `shadow_cut_descent`: a proper cut of a shadow produces a smaller
    shadow that is at least 5.  The no-cut law is stated in `least_counterexample_portrait`.
  * "the next ternary digit of a shadow above its lowest nonzero digit is 1 or 2" is proved by the
    lane (`R5C.second_digit_surv`) only when the lowest nonzero digit sits in column j ≥ 1; for a
    lowest nonzero digit in column 0 the law would read "m ≢ 1 (mod 9)", which the lane does not
    prove (`R5C.second_digit` has the hypothesis 1 ≤ j: e 0 ≡ 1 (mod 9), not 7).  The portrait states
    the proved form.

Every statement was checked with exact integer arithmetic (`../scripts/r9a_check.py`: the portrait
conjuncts on the shadows 0, 1, 4; the loud-majority statements on all K < 3 ^ 12).
-/

import r1a_roof
import r1b_runs
import r1c_tree_gate
import r1d_statement
import r2a_guarded
import r2b_least
import r3a_descent
import r4a_kill
import r4b_phi
import r4c_transducers
import r4d_element
import r5c_small
import r6a_selector
import r6b_distances
import r7a_generator
import r7b_modpow
import r7c_records

namespace R9A

/-! ### Part 1 — the open proposition in its equivalent forms -/

/-- THE GATE IS THE TREE GATE.  No exponent K ≥ 5 is quiet (`R1D.Gate`) exactly when no integer
point K ≥ 5 lies in level 2 * K of the survivor tree (`R2B.TreeGate`).  Source: r2b_least. -/
theorem gate_iff_tree_gate : R1D.Gate ↔ R2B.TreeGate := R2B.tree_gate_iff_gate.symm

/-- THE GATE IS THE MONOLITH'S STATEMENT.  No exponent K ≥ 5 is quiet exactly when every power
2 ^ n with n ≥ 9 carries a ternary digit 2 (`R1D.ErdosTernary2`).  Sources: r1d_statement (from the
gate), r2b_least (from the conjecture). -/
theorem gate_iff_erdos_ternary_2 : R1D.Gate ↔ R1D.ErdosTernary2 :=
  ⟨R1D.erdos_ternary_2_universal,
    fun h => R2B.tree_gate_iff_gate.mp (R2B.erdos_ternary_2_iff_tree_gate.mp h)⟩

/-- THE GATE IS THE UNIVERSAL NON-SHADOW STATEMENT.  The gate `∀ K, 5 ≤ K → ¬ quiet (4 ^ K)` is the
statement that no exponent m ≥ 5 is a shadow, read through `R4D.Shadow`. -/
theorem gate_iff_no_shadow : R1D.Gate ↔ ∀ m : Nat, 5 ≤ m → ¬ R4D.Shadow m :=
  ⟨fun h m hm hs => h m hm hs, fun h K hK hq => h K hK hq⟩

/-- THE GATE IS THE SET FORM.  No exponent K ≥ 5 is quiet exactly when the shadows are precisely the
three paid exponents 0, 1 and 4 (`R4D.shadow_set_iff_exhibited`, through the gate form of the
conjecture). -/
theorem gate_iff_shadow_set :
    R1D.Gate ↔ (∀ m, R4D.Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4) :=
  gate_iff_erdos_ternary_2.trans R4D.shadow_set_iff_exhibited.symm

/-- THE GATE IS THE SOCKET.  No exponent K ≥ 5 is quiet exactly when no valid datum (c, k, j) of the
monolith has a clean stream (`R6A.ustar_socket`, through `R6A.ustar_socket_iff`). -/
theorem gate_iff_socket : R1D.Gate ↔ R6A.ustar_socket :=
  gate_iff_no_shadow.trans R6A.ustar_socket_iff.symm

/-- THE FOUR FORMS OF THE BRIEF, AS A CHAIN.  The chain `Gate ↔ TreeGate ↔ ErdosTernary2 ↔ set form`
of the brief is written with explicit parentheses (Lean core declares `↔` without associativity, so the
bare chain does not parse).  The conjunction `equivalent_forms` above carries the pairwise statements;
this chain is their parity form: the gate holds exactly when the tree gate is equivalent to the
equivalence of the conjecture and the set form. -/
theorem gate_iff_all :
    R1D.Gate ↔ (R2B.TreeGate ↔ (R1D.ErdosTernary2 ↔
      (∀ m, R4D.Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4))) := by
  constructor
  · intro hG
    have hT : R2B.TreeGate := gate_iff_tree_gate.mp hG
    have hE : R1D.ErdosTernary2 := gate_iff_erdos_ternary_2.mp hG
    have hS : ∀ m, R4D.Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4 := gate_iff_shadow_set.mp hG
    -- the goal is `TreeGate ↔ (ErdosTernary2 ↔ set form)`; all three statements hold under hG
    exact ⟨fun _ => ⟨fun _ => hS, fun _ => hE⟩, fun _ => hT⟩
  · intro h
    apply Classical.byContradiction
    intro hG
    have nE : ¬ R1D.ErdosTernary2 := fun hE => hG (gate_iff_erdos_ternary_2.mpr hE)
    have nS : ¬ (∀ m, R4D.Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4) := fun hS => hG (gate_iff_shadow_set.mpr hS)
    have hES : R1D.ErdosTernary2 ↔ (∀ m, R4D.Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4) :=
      ⟨fun hE => absurd hE nE, fun hS => absurd hS nS⟩
    -- h.mpr maps the equivalence `ErdosTernary2 ↔ set form` back to the tree gate
    exact hG (gate_iff_tree_gate.mpr (h.mpr hES))

/-- THE EQUIVALENT FORMS, AS A CONJUNCTION.  The gate, the tree gate, the monolith's conjecture, the
set form of the shadows, the universal non-shadow statement and the socket are equivalent. -/
theorem equivalent_forms :
    (R1D.Gate ↔ R2B.TreeGate) ∧ (R2B.TreeGate ↔ R1D.ErdosTernary2) ∧
      (R1D.ErdosTernary2 ↔ (∀ m, R4D.Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4)) ∧
      (R1D.Gate ↔ ∀ m, 5 ≤ m → ¬ R4D.Shadow m) ∧
      ((∀ m, 5 ≤ m → ¬ R4D.Shadow m) ↔ R6A.ustar_socket) :=
  ⟨gate_iff_tree_gate, R2B.erdos_ternary_2_iff_tree_gate.symm, R4D.shadow_set_iff_exhibited.symm,
    gate_iff_no_shadow, R6A.ustar_socket_iff.symm⟩

/-! ### Part 2 — the sufficient conditions that are not proved -/

/-- THE SUFFICIENT CONDITIONS, DISPLAYED.  Each conjunct is an implication whose hypothesis is not
proved in this repository; every conclusion is the gate `R1D.Gate`.  In order:
  1. the cut selector — a proper cut for every least counterexample (r1a_roof, `R1A.gate_of_cut_selector`);
  2. the state selector — every least counterexample m ≥ 6 keeps all its alternating states of 4 ^ m
     inside {0, 1} (r3a_descent, `gate_of_state_selector`);
  3. the candidate kill bound `R7C.KillBound5` (r7c_records, `R7C.gate_of_kill_bound5`);
  4. any sub-linear window: a digit 2 of 4 ^ K at a column at most f K ≤ K (r4a_kill,
     `R4A.gate_of_sublinear_window`);
  5. the three selector lanes (r6a_selector, `R6A.no_shadow_of_dispatch`);
  6. the socket (r6a_selector, `R6A.no_shadow_of_socket`);
  7. the two faces of the gate (r1d_statement, `R1D.gate_of_faces`);
  8. any selector that refutes every least counterexample (r1a_roof, `R1A.gate_of_selector`). -/
theorem sufficient_conditions :
    ((hsel : ∀ m, 5 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
        ∃ L, R1A.ProperCut m L) → R1D.Gate) ∧
    ((hsel : ∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
        ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1) → R1D.Gate) ∧
    (R7C.KillBound5 → R1D.Gate) ∧
    (∀ f : Nat → Nat, (∀ K, 5 ≤ K → f K ≤ K) →
      (∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4 ^ K) = 2) → R1D.Gate) ∧
    (R6A.SixExclusionLane → R6A.ParityStaircaseLane → R6A.UstarLane → R1D.Gate) ∧
    (R6A.ustar_socket → R1D.Gate) ∧
    ((∀ v, 2 ≤ v → v ≠ 4 → ¬ R1A.quiet (4 ^ (3 * v + 1))) →
      (∀ v, 1 ≤ v → ¬ R1A.quiet (4 ^ (3 * v))) → R1D.Gate) ∧
    ((hsel : ∀ m, 5 ≤ m → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) → R1A.quiet (4 ^ m) → False) →
      R1D.Gate) :=
  ⟨R1A.gate_of_cut_selector, gate_of_state_selector, R7C.gate_of_kill_bound5,
    R4A.gate_of_sublinear_window,
    fun h1 h2 h3 => gate_iff_no_shadow.mpr (R6A.no_shadow_of_dispatch h1 h2 h3),
    fun hs => gate_iff_no_shadow.mpr (R6A.no_shadow_of_socket hs),
    R1D.gate_of_faces, R1A.gate_of_selector⟩

/-! ### Part 3 — the portrait of a shadow -/

/-- A shadow is not the exponent 5 (4 ^ 5 = 1024 = 1101221₃ is loud, `R2B.loud_five`). -/
theorem shadow_ne_five (m : Nat) (h : R4D.Shadow m) : m ≠ 5 := by
  intro h5
  subst h5
  exact R2B.loud_five h

/-- A SHADOW AT LEAST 5 IS AT LEAST 6. -/
theorem shadow_six (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) : 6 ≤ m := by
  by_cases h5 : m = 5
  · exact absurd h5 (shadow_ne_five m h)
  · omega

/-- A SHADOW AT LEAST 5 IS AT LEAST 501.  The kernel receipt of round 4 (`R4A.kill_bound_501`, read
through `R7C.kill_bound5_501`) gives a digit 2 of 4 ^ K in a column at most 3 * D K + 3 for every
5 ≤ K < 501; a shadow has none. -/
theorem shadow_ge_501 (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) : 501 ≤ m := by
  by_cases hlt : m < 501
  · obtain ⟨p, _, hp⟩ := R7C.kill_bound5_501 m hm hlt
    exact absurd hp (h p)
  · omega

/-- A SHADOW AT LEAST 5 IS AT LEAST 2187 = 3 ^ 7.  The shadows below 2187 are exactly 0, 1 and 4
(`R4D.shadow_below_three_pow`). -/
theorem shadow_ge_2187 (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) : 2187 ≤ m := by
  by_cases hlt : m < 2187
  · rcases (R4D.shadow_below_three_pow m hlt).mp h with h0 | h1 | h4 <;> omega
  · omega

/-- THE LOWEST NONZERO TERNARY DIGIT OF A POSITIVE SHADOW IS 1.  For a positive shadow m there is a
column j such that m ≡ 3 ^ j (mod 3 ^ (j + 1)): the digits of m below column j are 0 and the digit in
column j is 1.  (The column is v3 m: by `v3_spec` the quotient m / 3 ^ (v3 m) is not divisible by 3;
if it were ≡ 2 (mod 3), then m ≡ 2 · 3 ^ (v3 m) (mod 3 ^ (v3 m + 1)) and `loud_of_lowest_two`
would kill 4 ^ m.) -/
theorem shadow_lowest_digit (m : Nat) (hm : 1 ≤ m) (h : R4D.Shadow m) :
    ∃ j, m % 3 ^ (j + 1) = 3 ^ j := by
  obtain ⟨hspec, hq0⟩ := v3_spec m hm
  have hmod0 : m % 3 ^ v3 m = 0 := Nat.mod_eq_zero_of_dvd ⟨m / 3 ^ v3 m, hspec⟩
  have hsplit : m % 3 ^ (v3 m + 1) = 3 ^ v3 m * d (v3 m) m + m % 3 ^ v3 m :=
    R1B.mod_split m (v3 m)
  rw [hmod0, Nat.add_zero] at hsplit
  have hlt : m / 3 ^ v3 m % 3 < 3 := Nat.mod_lt _ (by decide : 0 < 3)
  have hc : m / 3 ^ v3 m % 3 = 0 ∨ m / 3 ^ v3 m % 3 = 1 ∨ m / 3 ^ v3 m % 3 = 2 := by omega
  have hq1 : m / 3 ^ v3 m % 3 = 1 := by
    rcases hc with h0 | h1 | h2
    · exact absurd h0 hq0
    · exact h1
    · exfalso
      have hd2 : d (v3 m) m = 2 := h2
      rw [hd2, Nat.mul_comm (3 ^ v3 m) 2] at hsplit
      exact loud_of_lowest_two m (v3 m) hsplit h
  have hd1 : d (v3 m) m = 1 := hq1
  rw [hd1, Nat.mul_one] at hsplit
  exact ⟨v3 m, hsplit⟩

/-- NO LOWEST DIGIT 2.  A shadow m never satisfies m ≡ 2 · 3 ^ j (mod 3 ^ (j + 1)): such an exponent
is killed in column j + 1 (`loud_of_lowest_two`). -/
theorem shadow_no_lowest_two (m : Nat) (h : R4D.Shadow m) : ∀ j, ¬ m % 3 ^ (j + 1) = 2 * 3 ^ j :=
  fun j hj => loud_of_lowest_two m j hj h

/-- THE NEXT DIGIT OF A SHADOW (the proved form).  If the lowest nonzero ternary digit of a shadow m
is a 1 in column j ≥ 1, then the digit of m in column j + 1 is 1 or 2: by `R5C.second_digit_surv`
it is nonzero (a digit below 3 that is not 0), since a digit 0 there would put the digit 2 in column
j + 2 of 4 ^ m (`R5C.second_digit`).  The hypothesis 1 ≤ j belongs to the lane's law. -/
theorem shadow_next_digit (m : Nat) (h : R4D.Shadow m) (j : Nat) (hj : 1 ≤ j)
    (hlow : m % 3 ^ (j + 1) = 3 ^ j) : (m / 3 ^ (j + 1)) % 3 = 1 ∨ (m / 3 ^ (j + 1)) % 3 = 2 := by
  have hne : d (j + 2) (4 ^ m) ≠ 2 := h (j + 2)
  have hnz := R5C.second_digit_surv j m hj hlow hne
  have hlt : (m / 3 ^ (j + 1)) % 3 < 3 := Nat.mod_lt _ (by decide : 0 < 3)
  omega

/-- THE KILL COLUMN OF A SHADOW IS NONE.  For m ≥ 1 the kill column of 4 ^ m is `none` exactly when
4 ^ m is quiet (`R4A.killColumn_none_iff_quiet`). -/
theorem shadow_kill_column (m : Nat) (hm : 1 ≤ m) (h : R4D.Shadow m) : R4A.killColumn m = none :=
  (R4A.killColumn_none_iff_quiet m hm).mpr h

/-- THE CUT DESCENT FOR EVERY SHADOW.  If a shadow m has a proper cut at depth L (the roof
3 ^ (L + 1) covers 4 ^ (m % 3 ^ L), the cut changes the exponent and the remainder is not 0, 1 or 4),
then the remainder m % 3 ^ L is itself a shadow, at least 5 and smaller than m: the cut transports
quietness downwards (`R1A.roof_descent_mod`), and the remainder is neither paid nor 2 or 3 (both
loud).  For a least counterexample the remainder would be a smaller counterexample, so a least
counterexample has no proper cut (`R1A.least_counterexample_no_cut`, `least_counterexample_portrait`). -/
theorem shadow_cut_descent (m : Nat) (h : R4D.Shadow m) (L : Nat) (hcut : R1A.ProperCut m L) :
    R4D.Shadow (m % 3 ^ L) ∧ 5 ≤ m % 3 ^ L ∧ m % 3 ^ L < m := by
  obtain ⟨hroof, hne, hnot⟩ := hcut
  have hqr : R1A.quiet (4 ^ (m % 3 ^ L)) := R1A.roof_descent_mod m L hroof h
  refine ⟨hqr, ?_, Nat.lt_of_le_of_ne (Nat.mod_le m (3 ^ L)) hne⟩
  by_cases h5 : 5 ≤ m % 3 ^ L
  · exact h5
  · exfalso
    have h0 : m % 3 ^ L ≠ 0 := fun e => hnot (Or.inl e)
    have h1 : m % 3 ^ L ≠ 1 := fun e => hnot (Or.inr (Or.inl e))
    have h4 : m % 3 ^ L ≠ 4 := fun e => hnot (Or.inr (Or.inr e))
    have h23 : m % 3 ^ L = 2 ∨ m % 3 ^ L = 3 := by omega
    rcases h23 with h2 | h3
    · rw [h2] at hqr
      exact R1A.loud_two hqr
    · rw [h3] at hqr
      exact R1A.loud_three hqr

/-- THE DEAD DISTANCES AROUND A SHADOW.  For every dead distance dd of the lane (2, 6, 10, 13, 17,
21; `R6B.dead_list`) neither m + dd nor m - dd is a shadow: no two quiet powers of 4 sit at a dead
distance (`R6B.no_shadow_pair`). -/
theorem shadow_dead_distances (m : Nat) (h : R4D.Shadow m) :
    ∀ dd ∈ [2, 6, 10, 13, 17, 21],
      ¬ R4D.Shadow (m + dd) ∧ (dd ≤ m → ¬ R4D.Shadow (m - dd)) := by
  intro dd hdd
  have hd := R6B.dead_list dd hdd
  refine ⟨fun hs => R6B.no_shadow_pair dd hd m ⟨h, hs⟩, ?_⟩
  intro hdm hs
  have he : m - dd + dd = m := Nat.sub_add_cancel hdm
  exact R6B.no_shadow_pair dd hd (m - dd) ⟨hs, by rw [he]; exact h⟩

/-- DISTANCE 3 AT A MULTIPLE OF 3.  A shadow m with m ≡ 0 (mod 3) has no shadow at m + 3
(`R4C.loud_succ_three`: 4 ^ (m + 3) = 64 * 4 ^ m is loud). -/
theorem shadow_succ_three (m : Nat) (h : R4D.Shadow m) (hm3 : m % 3 = 0) :
    ¬ R4D.Shadow (m + 3) :=
  R4C.loud_succ_three m hm3 h

/-- THE CUBE LAW FOR A SHADOW ≡ 1 (mod 9).  A positive shadow m with m ≡ 1 (mod 9) has no shadow at
3 m: 4 ^ (3 m) is the cube of 4 ^ m, and the cube law kills it (`R6B.cube_shadow_nine`). -/
theorem shadow_cube (m : Nat) (hm : 1 ≤ m) (h : R4D.Shadow m) (h9 : m % 9 = 1) :
    ¬ R4D.Shadow (3 * m) := by
  have hsplit : m = 1 + 9 * ((m - 1) / 9) := by
    have hdm : 9 * (m / 9) + m % 9 = m := Nat.div_add_mod m 9
    rw [h9] at hdm
    have hq : (m - 1) / 9 = m / 9 := by omega
    omega
  -- write m as 1 + 9 * t in every hypothesis
  intro hs3
  have key : ∀ t : Nat, m = 1 + 9 * t → False := by
    intro t heq
    subst heq
    exact R6B.cube_shadow_nine t ⟨h, hs3⟩
  exact key ((m - 1) / 9) hsplit

/-- THE FULL PORTRAIT OF A SHADOW.  If m ≥ 5 is a shadow, then:
  * 6 ≤ m, 501 ≤ m, 2187 ≤ m (5 is loud; the kernel receipts below 501; the level-7 table);
  * m ≢ 2 (mod 3) (`R2B.least_mod_three`);
  * m % 3 ^ L is a member of level L + 1 of the survivor tree for every L (`R4D.shadow_iff_levels`);
  * m % 2187 is one of the 128 members of the level-8 table (`R4D.shadow_survivor_seven`);
  * no shadow at distance 2, 6, 10, 13, 17 or 21 of m, on either side (`R6B`);
  * no shadow at m + 3 when 3 ∣ m (`R4C.loud_succ_three`), none at 3 m when m ≡ 1 (mod 9) (`R6B`);
  * the lowest nonzero ternary digit of m is a 1 (`loud_of_lowest_two`, `spine.v3_spec`);
  * when that digit sits in column j ≥ 1, the digit of m in column j + 1 is 1 or 2 (`R5C`);
  * the kill column of 4 ^ m is `none` (`R4A.killColumn_none_iff_quiet`);
  * a proper cut of m produces a smaller shadow that is at least 5 (`R1A.roof_descent_mod`).
The condition "no proper cut" needs that m is the least counterexample; it is stated in
`least_counterexample_portrait`. -/
theorem shadow_portrait (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) :
    6 ≤ m ∧ 501 ≤ m ∧ 2187 ≤ m ∧ (m % 3 = 0 ∨ m % 3 = 1) ∧ (∀ L, m % 3 ^ L ∈ surv (L + 1)) ∧
      m % 2187 ∈ R4D.level8 ∧
      (∀ dd ∈ [2, 6, 10, 13, 17, 21], ¬ R4D.Shadow (m + dd) ∧ (dd ≤ m → ¬ R4D.Shadow (m - dd))) ∧
      (m % 3 = 0 → ¬ R4D.Shadow (m + 3)) ∧ (m % 9 = 1 → ¬ R4D.Shadow (3 * m)) ∧
      (∃ j, m % 3 ^ (j + 1) = 3 ^ j) ∧
      (∀ j, 1 ≤ j → m % 3 ^ (j + 1) = 3 ^ j →
        (m / 3 ^ (j + 1)) % 3 = 1 ∨ (m / 3 ^ (j + 1)) % 3 = 2) ∧
      (∀ j, ¬ m % 3 ^ (j + 1) = 2 * 3 ^ j) ∧ R4A.killColumn m = none ∧
      (∀ L, R1A.ProperCut m L → R4D.Shadow (m % 3 ^ L) ∧ 5 ≤ m % 3 ^ L ∧ m % 3 ^ L < m) :=
  ⟨shadow_six m hm h, shadow_ge_501 m hm h, shadow_ge_2187 m hm h, R2B.least_mod_three m hm h,
    (R4D.shadow_iff_levels m).mp h, R4D.shadow_survivor_seven m hm h, shadow_dead_distances m h,
    shadow_succ_three m h, shadow_cube m (by omega) h, shadow_lowest_digit m (by omega) h,
    shadow_next_digit m h, shadow_no_lowest_two m h, shadow_kill_column m (by omega) h,
    shadow_cut_descent m h⟩

/-- THE PORTRAIT OF A LEAST COUNTEREXAMPLE.  If m ≥ 5 is a shadow and no exponent K with
5 ≤ K < m is a shadow, then:
  * 6 ≤ m; m ≢ 2 (mod 3); m lies in level 2 * m of the survivor tree; m mod 3 ^ n lies in level n + 1
    for every n; m admits no proper cut at any depth (`R2B.least_portrait`, whose last conjunct is
    `R1A.least_counterexample_no_cut`);
  * the loud power 4 ^ (m - 1) has a column k carrying the digit 2, and k is the index of the last
    alternating state of 4 ^ m inside {0, 1}: the states alt (4 ^ m) 0, …, alt (4 ^ m) k are 0 or 1
    (`least_descent_column`);
  * m % 2187 is in the level-8 table, the kill column of 4 ^ m is `none`, and 2187 ≤ m.
The whole portrait of a shadow (`shadow_portrait`) holds for m as well. -/
theorem least_counterexample_portrait (m : Nat) (hm : 5 ≤ m) (hq : R4D.Shadow m)
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R4D.Shadow K) :
    6 ≤ m ∧ (m % 3 = 0 ∨ m % 3 = 1) ∧ m ∈ surv (2 * m) ∧ (∀ n, m % 3 ^ n ∈ surv (n + 1)) ∧
      (∀ L, ¬ R1A.ProperCut m L) ∧
      (∃ k, (∀ j ≤ k, R1B.alt (4 ^ m) j = 0 ∨ R1B.alt (4 ^ m) j = 1) ∧ d k (4 ^ (m - 1)) = 2) ∧
      m % 2187 ∈ R4D.level8 ∧ R4A.killColumn m = none ∧ 2187 ≤ m := by
  obtain ⟨h6, hmod3, hsurv, hlevels, hnocut⟩ := R2B.least_portrait m hm hq hleast
  exact ⟨h6, hmod3, hsurv, hlevels, hnocut,
    least_descent_column m h6 hq hleast,
    R4D.shadow_survivor_seven m hm hq, shadow_kill_column m (by omega) hq, shadow_ge_2187 m hm hq⟩

/-! ### Part 4 — the loud majority -/

/-- K ≡ 2 (mod 3) IS LOUD AT COLUMN 1.  Every exponent K ≡ 2 (mod 3) has the digit 2 in column 1 of
4 ^ K (`rung_two`), so it is not a shadow. -/
theorem loud_mod_three (K : Nat) (hK : K % 3 = 2) : d 1 (4 ^ K) = 2 ∧ ¬ R4D.Shadow K :=
  ⟨rung_two K hK, fun hs => hs 1 (rung_two K hK)⟩

/-- THE 2059 KILLED CLASSES MODULO 2187.  If the residue r of an exponent modulo 2187 = 3 ^ 7 is
not one of the 128 members of the level-8 table, then 4 ^ (r + 2187 * t) carries the digit 2 in a
column p with 1 ≤ p ≤ 7, no column below p does, and r + 2187 * t is not a shadow
(`R6A.kernel_fire_row`, `R4D.loud_of_residue`).  The count of these classes is 2059 (`killed_classes`). -/
theorem loud_off_table (r t : Nat) (hr : r < 2187) (h : r ∉ R4D.level8) :
    ∃ p, 1 ≤ p ∧ p ≤ 7 ∧ (∀ q, q < p → d q (4 ^ (r + 2187 * t)) ≠ 2) ∧
      d p (4 ^ (r + 2187 * t)) = 2 ∧ ¬ R4D.Shadow (r + 2187 * t) := by
  have hres : (r + 2187 * t) % 2187 = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hcase : R6A.ClassKernelCase (r + 2187 * t) := by
    show decide ((r + 2187 * t) % 2187 ∉ R4D.level8) = true
    rw [hres]
    exact (decide_eq_true_iff).mpr h
  obtain ⟨p, hp1, hp7, hmin, hp2⟩ := R6A.kernel_fire_row (r + 2187 * t) hcase
  exact ⟨p, hp1, hp7, hmin, hp2, R4D.loud_of_residue r hr h t⟩

/-- The number of residue classes modulo 2187 outside the level-8 table is 2059 (`R4D.killed_classes_count`). -/
theorem killed_classes :
    ((List.range 2187).filter (fun r => decide (r ∉ R4D.level8))).length = 2059 :=
  R4D.killed_classes_count

/-- NO TWO SHADOWS AT A DEAD DISTANCE.  For dd ∈ {2, 6, 10, 13, 17, 21} no exponent K gives two
shadows K and K + dd (`R6B.no_shadow_pair`, `R6B.dead_list`). -/
theorem no_shadow_pair_dead :
    ∀ dd ∈ [2, 6, 10, 13, 17, 21], ∀ K, ¬ (R4D.Shadow K ∧ R4D.Shadow (K + dd)) :=
  fun dd hdd K hk => R6B.no_shadow_pair dd (R6B.dead_list dd hdd) K hk

/-- ODD EXPONENTS OF 2 ARE LOUD.  For every odd n the power 2 ^ n carries a ternary digit 2
(`R1D.odd_loud`: 2 ^ n ≡ 2, 5 or 8 (mod 9)). -/
theorem odd_exponents_loud (n : Nat) (hn : n % 2 = 1) : R1D.noTernaryTwo (2 ^ n) = false :=
  R1D.odd_loud n hn

/-- THE KERNEL RECEIPT BELOW 501.  Every exponent 5 ≤ K < 501 has the digit 2 in a column at most
3 * D K + 3 of 4 ^ K (`R4A.kill_bound_501` through `R7C.kill_bound5_501`). -/
theorem kill_bound_receipt_501 : ∀ K, 5 ≤ K → K < 501 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2 :=
  R7C.kill_bound5_501

/-- EVERY EXPONENT 5 ≤ K < 501 IS LOUD. -/
theorem loud_below_501 : ∀ K, 5 ≤ K → K < 501 → ¬ R4D.Shadow K := by
  intro K h5 hK h
  obtain ⟨p, _, hp⟩ := R7C.kill_bound5_501 K h5 hK
  exact absurd hp (h p)

/-- EVERY EXPONENT 5 ≤ K < 2187 IS LOUD (the shadows below 3 ^ 7 are 0, 1 and 4,
`R4D.shadow_below_three_pow`). -/
theorem loud_below_2187 : ∀ K, 5 ≤ K → K < 2187 → ¬ R4D.Shadow K := by
  intro K h5 hK h
  rcases (R4D.shadow_below_three_pow K hK).mp h with h0 | h1 | h4 <;> omega

/-- THE RESIDUE TABLE MODULO 27.  For each of the 19 residue classes ρ of the table of r4a_kill
(2, 3, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26) every exponent
K = ρ + 27 * t carries the digit 2 in a column at most 6 of 4 ^ K (`R4A.kill_ρ`).  The other 8
classes (0, 1, 4, 9, 10, 12, 13, 21) are not killed at depth 6 (`R4A.survive_ρ`, smallest
counterexamples 0, 1, 4, 36, 10, 12, 13, 210). -/
theorem residue_table :
    ∀ ρ ∈ [2, 3, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26],
      ∀ t, ∃ p, p ≤ 6 ∧ d p (4 ^ (ρ + 27 * t)) = 2 := by
  intro ρ hρ
  rcases List.mem_cons.mp hρ with rfl | h1
  · exact R4A.kill_2
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact R4A.kill_3
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact R4A.kill_5
      · rcases List.mem_cons.mp h3 with rfl | h4
        · exact R4A.kill_6
        · rcases List.mem_cons.mp h4 with rfl | h5
          · exact R4A.kill_7
          · rcases List.mem_cons.mp h5 with rfl | h6
            · exact R4A.kill_8
            · rcases List.mem_cons.mp h6 with rfl | h7
              · exact R4A.kill_11
              · rcases List.mem_cons.mp h7 with rfl | h8
                · exact R4A.kill_14
                · rcases List.mem_cons.mp h8 with rfl | h9
                  · exact R4A.kill_15
                  · rcases List.mem_cons.mp h9 with rfl | h10
                    · exact R4A.kill_16
                    · rcases List.mem_cons.mp h10 with rfl | h11
                      · exact R4A.kill_17
                      · rcases List.mem_cons.mp h11 with rfl | h12
                        · exact R4A.kill_18
                        · rcases List.mem_cons.mp h12 with rfl | h13
                          · exact R4A.kill_19
                          · rcases List.mem_cons.mp h13 with rfl | h14
                            · exact R4A.kill_20
                            · rcases List.mem_cons.mp h14 with rfl | h15
                              · exact R4A.kill_22
                              · rcases List.mem_cons.mp h15 with rfl | h16
                                · exact R4A.kill_23
                                · rcases List.mem_cons.mp h16 with rfl | h17
                                  · exact R4A.kill_24
                                  · rcases List.mem_cons.mp h17 with rfl | h18
                                    · exact R4A.kill_25
                                    · rcases List.mem_cons.mp h18 with rfl | h19
                                      · exact R4A.kill_26
                                      · cases h19

/-- THE LOUD MAJORITY, GATHERED.  What is proved unconditionally about exponents in general:
  * every K ≡ 2 (mod 3) has the digit 2 in column 1 of 4 ^ K;
  * every exponent whose residue modulo 2187 is off the level-8 table has the digit 2 in a column
    between 1 and 7, and the killed classes number 2059;
  * no two shadows sit at distance 2, 6, 10, 13, 17 or 21;
  * every odd n gives a power 2 ^ n with a ternary digit 2;
  * every 5 ≤ K < 501 has the digit 2 in a column at most 3 * D K + 3;
  * every exponent in one of the 19 residue classes modulo 27 of the table has the digit 2 in a
    column at most 6. -/
theorem loud_majority :
    (∀ K, K % 3 = 2 → d 1 (4 ^ K) = 2) ∧
    (∀ r t, r < 2187 → r ∉ R4D.level8 → ∃ p, 1 ≤ p ∧ p ≤ 7 ∧ d p (4 ^ (r + 2187 * t)) = 2) ∧
    ((List.range 2187).filter (fun r => decide (r ∉ R4D.level8))).length = 2059 ∧
    (∀ dd ∈ [2, 6, 10, 13, 17, 21], ∀ K, ¬ (R4D.Shadow K ∧ R4D.Shadow (K + dd))) ∧
    (∀ n, n % 2 = 1 → R1D.noTernaryTwo (2 ^ n) = false) ∧
    (∀ K, 5 ≤ K → K < 501 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2) ∧
    (∀ ρ ∈ [2, 3, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26],
      ∀ t, ∃ p, p ≤ 6 ∧ d p (4 ^ (ρ + 27 * t)) = 2) :=
  ⟨fun K hK => rung_two K hK,
    fun r t hr h => by
      obtain ⟨p, hp1, hp7, _, hp2, _⟩ := loud_off_table r t hr h
      exact ⟨p, hp1, hp7, hp2⟩,
    killed_classes, no_shadow_pair_dead, R1D.odd_loud, kill_bound_receipt_501, residue_table⟩

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms gate_iff_tree_gate
#print axioms gate_iff_erdos_ternary_2
#print axioms gate_iff_no_shadow
#print axioms gate_iff_shadow_set
#print axioms gate_iff_socket
#print axioms gate_iff_all
#print axioms equivalent_forms
#print axioms sufficient_conditions
#print axioms shadow_ne_five
#print axioms shadow_six
#print axioms shadow_ge_501
#print axioms shadow_ge_2187
#print axioms shadow_lowest_digit
#print axioms shadow_no_lowest_two
#print axioms shadow_next_digit
#print axioms shadow_kill_column
#print axioms shadow_cut_descent
#print axioms shadow_dead_distances
#print axioms shadow_succ_three
#print axioms shadow_cube
#print axioms shadow_portrait
#print axioms least_counterexample_portrait
#print axioms loud_mod_three
#print axioms loud_off_table
#print axioms killed_classes
#print axioms no_shadow_pair_dead
#print axioms odd_exponents_loud
#print axioms kill_bound_receipt_501
#print axioms loud_below_501
#print axioms loud_below_2187
#print axioms residue_table
#print axioms loud_majority

/-!
### THE UNPROVED HYPOTHESES, IN THEIR EXACT LEAN FORM

None of the following is proved in this repository; each implies the gate `R1D.Gate`
(`sufficient_conditions`).  The socket is equivalent to the gate itself (`gate_iff_socket`).

1. The cut selector (r1a_roof.lean, `R1A.gate_of_cut_selector`; refuted as a universal law for all
   exponents by `R2A.guarded_no_cut`, open for the least counterexamples):
   ```lean
   hsel : ∀ m, 5 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
     ∃ L, R1A.ProperCut m L
   ```
2. The state selector (r3a_descent.lean, `gate_of_state_selector`):
   ```lean
   hsel : ∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
     ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1
   ```
3. The candidate kill bound (r7c_records.lean, `R7C.KillBound5`; kernel receipt for 5 ≤ K < 501 in
   `R7C.kill_bound5_501`, exact arithmetic below 3 ^ 22):
   ```lean
   R7C.KillBound5 : ∀ K, 5 ≤ K → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2
   ```
4. Any sub-linear window (r4a_kill.lean, `R4A.gate_of_sublinear_window`):
   ```lean
   ∃ f : Nat → Nat, (∀ K, 5 ≤ K → f K ≤ K) ∧ (∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4 ^ K) = 2)
   ```
5. The three selector lanes (r6a_selector.lean, `R6A.no_shadow_of_dispatch`):
   ```lean
   R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane
   ```
6. The socket (r6a_selector.lean, `R6A.ustar_socket`):
   ```lean
   R6A.ustar_socket : ∀ c k j : Nat, (c = 0 ∨ c = 1 ∨ c = 4) → R6A.deg c ≤ k → j % 3 ≠ 0 →
     5 ≤ c + 3 ^ k * j → ¬ R6A.UstarClean c k j
   ```
7. The two faces of the gate (r1d_statement.lean, `R1D.gate_of_faces`):
   ```lean
   (∀ v, 2 ≤ v → v ≠ 4 → ¬ R1A.quiet (4 ^ (3 * v + 1))) ∧ (∀ v, 1 ≤ v → ¬ R1A.quiet (4 ^ (3 * v)))
   ```
-/

end R9A

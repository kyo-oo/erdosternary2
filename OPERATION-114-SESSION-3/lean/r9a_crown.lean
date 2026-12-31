/-
r9a_crown.lean — SELECTOR ROUNDS r9a AND r10c — THE CROWN, CONSOLIDATED: THE OPEN PROPOSITION IN EVERY
EQUIVALENT FORM THE LANE HAS PROVED, THE PORTRAIT OF A SHADOW, AND THE LOUD MAJORITY (Operation 114,
session 3).  Round r9a built the crown; round r10c (the consolidation seat) extended it with the
modules that landed after it: r6c_cube (R6C), r8a_twoadic (R8A) and r8c_omegatail (R8C), and with the
separation attack of r9c_separation (R9C), whose module sorts after this file and therefore cannot be
imported here (see below).  Round r14c (the consolidation seat with corrections) removed the refuted
linear 2-adic law `R8A.TwoadicLaw` from `sufficient_conditions` (the audit rA12b_audit.lean refutes
it at x = 711 830 699 769 856, `R12B.twoadic_law_refuted`; its implication `R8A.gate_of_twoadic_law`
is vacuous) and corrected the status of the hypotheses in the comments of this file: the cut selector,
the state selector, the general selector, the two faces and the conjunction of the three selector lanes
are EQUIVALENT to the gate, not stronger (rA12b_audit.lean, `R12B.cut_selector_iff_gate`,
`R12B.state_selector_iff_gate`, `R12B.selector_iff_gate`, `R12B.faces_iff_gate`,
`R12B.lanes_iff_gate`; that module sorts after this file and cannot be imported here).  The companion
`rA14c_crown2.lean` (namespace R14C) imports this file and the audit and carries the corrected final
section: the equivalences, the full portrait of a shadow (this file's portrait, the level-14 table,
the u*-stream, the covered core, the carry law) and the final ledger.

Lean 4.33.0-rc2 core only.  This file imports the lane modules `r1a_roof`, `r1b_runs`, `r1c_tree_gate`,
`r1d_statement`, `r2a_guarded`, `r2b_least`, `r3a_descent`, `r4a_kill`, `r4b_phi`, `r4c2_modpow`,
`r4c_transducers`, `r4d_element`, `r5a_tiling`, `r5c_small`, `r6a_selector`, `r6b_distances`,
`r6c_cube`, `r7a_generator`, `r7b_modpow`, `r7c_records`, `r8a_twoadic` and `r8c_omegatail`, and
contains no new mathematics: every proof is an assembly of the lane's theorems (the two derivations of
round r10c, the cube core of a shadow divisible by 3 and the minimum of the block valuations, combine
lane theorems with elementary arithmetic only).  No placeholders, no new axioms, no kernel-bypass
tactics, no kernel evaluation beyond the closed numerals of the lane (3 ^ 7 = 2187, 0 < 3, the digits
of 4 in columns 1 and 2), and no `exponentiation.threshold`.

The module `r9c_separation.lean` (namespace R9C) sorts after `r9a_crown.lean` in the alphabetical
compile order of the lane, so its declarations are not available here.  Its two definitions
`cleanQuot m := (4 ^ m - 1) / 3` and `EternallyShadowed m := ∀ L p, p < L + 1 → d p (4 ^ m) ≠ 2` (and
`RemainingContent`, built on the second) are repeated verbatim in this namespace; `R9A.cleanQuot`,
`R9A.EternallyShadowed` and `R9A.RemainingContent` are the terms of R9C, and the clean-word reduction
and the bottom-half law are derived again from the modules that sort before this file
(`shadow_iff_clean_quotient`, `shadow_iff_bottom_half`).

Vocabulary of the lane.  `d p x = x / 3 ^ p % 3` (LSB-indexed ternary digit).  The modules R1A, R1B,
R1C, R1D, R4C, R4D, R6B, R6C and R8A each define `quiet x := ∀ p, d p x ≠ 2` in their own namespace;
the definitions are the same expression, and this file passes a proof of one to a theorem expecting
another (the elaborator unfolds both).  The file `r3a_descent.lean` declares no namespace: its
theorems (`gate_of_state_selector`, `least_descent_column`, `loud_of_lowest_two`, `rung_two`) live at
the root and are quoted here without a prefix.  A SHADOW is `R4D.Shadow m := R4D.quiet (4 ^ m)` (the
monolith's `EternallyShadowed m`): no ternary digit of 4 ^ m equals 2.  The 2-adic valuation `v2` and
the blocks of digits 1 of a number (`runsOf`, their valuations `rho`) are those of r8a_twoadic.

Part 1 — THE OPEN PROPOSITION in its equivalent forms (closed theorems, no hypothesis):
  * `gate_iff_tree_gate`          : `R1D.Gate ↔ R2B.TreeGate`                        (r2b_least);
  * `gate_iff_erdos_ternary_2`    : `R1D.Gate ↔ R1D.ErdosTernary2`                    (r1d, r2b);
  * `gate_iff_no_shadow`          : `R1D.Gate ↔ ∀ m, 5 ≤ m → ¬ Shadow m`             (the gate unfolded);
  * `gate_iff_shadow_set`         : `R1D.Gate ↔ (∀ m, Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4)` (r4d_element);
  * `gate_iff_socket`             : `R1D.Gate ↔ R6A.ustar_socket`                    (r6a_selector);
  * `gate_iff_tailF`              : `R1D.Gate ↔ R8C.TailF`, the omega-shadow wave tail of the monolith
                                      (r8c_omegatail);
  * `gate_iff_clean_word_equation`: `R1D.Gate ↔ ∀ m, 5 ≤ m → ∃ q, d q (cleanQuot m) = 2` (the clean-word
                                      equation; the clean-word reduction of r9c_separation);
  * `gate_iff_eight`              : `R1D.Gate ↔ ∀ K, 8 ≤ K → ∃ p, d p (4 ^ K) = 2` (the even-exponent
                                      form; the exponents 5, 6, 7 are killed by the kernel receipt);
  * `remaining_content_iff_gate`  : `R1D.Gate ↔ RemainingContent` (the monolith's remaining content);
  * `gate_iff_all`                : the chain of the four forms of the brief;
  * `equivalent_forms`            : the equivalences as a conjunction.
Part 2 — THE SUFFICIENT CONDITIONS that are NOT proved and are displayed as hypotheses
  (`sufficient_conditions`): the cut selector (r1a_roof), the state selector (r3a_descent), the
  candidate kill bound `R7C.KillBound5` (r7c_records), any sub-linear window (r4a_kill), the three
  selector lanes (r6a_selector), the socket (r6a_selector), the two faces (r1d_statement), the
  general least-counterexample selector (r1a_roof), the candidate ratio law `TwoadicRatio`
  (r8a_twoadic), the omega-shadow wave tail (r8c_omegatail) and the clean-word equation.  Round r14c
  removed the candidate linear law `R8A.TwoadicLaw` from this list: it is FALSE (`R12B.twoadic_law_refuted`).
  Eight of the hypotheses displayed (the cut selector, the state selector, the three lanes, the socket,
  the two faces, the general selector, the tail and the clean-word equation) are EQUIVALENT to the gate;
  three (`KillBound5`, the sub-linear window, `TwoadicRatio`) are STRONGER than it (Part 5).
Part 3 — THE FULL PORTRAIT OF A SHADOW (`shadow_portrait`): every necessary condition the lane has
proved for a shadow m ≥ 5, and `least_counterexample_portrait` for a least counterexample.  Round r10c
adds the 2-adic facts (the valuation 2 m, the digit count, the parity of the blocks of odd length,
the cancellation between the blocks of least valuation), the cube facts (the cube core of a shadow
divisible by 3 and its forced digits) and the separation facts (every window in the bottom half, the
quiet quotient word, the omega tail of the monolith).
Part 4 — THE LOUD MAJORITY (`loud_majority`): what is proved unconditionally about exponents in
general, with the digit-count bounds of 4 ^ K, the trivial valuation bound and the two escape
certificates of the separation attack (a dirty digit, a leading digit 2).
Part 5 — THE OPEN PROPOSITION (`THE OPEN PROPOSITION`, a comment block at the end of the file): every
unproved hypothesis of the lane that implies the gate, with its exact Lean statement and its status
(equivalent to the gate, stronger than the gate, or false) as the theorems of the lane determine it;
the final ledger of round r14c, proved as theorems, is `R14C.ledger_equivalent`,
`R14C.ledger_stronger`, `R14C.ledger_refuted` and `R14C.climb_of_even_iff_gate_imp_climb` in
rA14c_crown2.lean.

Refuted or restricted forms (exact arithmetic, `../scripts/r9a_check.py` and `../scripts/r10c_check.py`;
see the comments):
  * "a shadow m ≥ 5 has no proper cut" is NOT a theorem of the lane for every shadow: the no-cut law
    (`R1A.least_counterexample_no_cut`) needs that m is the least counterexample.  What holds for
    every shadow is the descent `shadow_cut_descent`: a proper cut of a shadow produces a smaller
    shadow that is at least 5.  The no-cut law is stated in `least_counterexample_portrait`.
  * "the next ternary digit of a shadow above its lowest nonzero digit is 1 or 2" is proved by the
    lane (`R5C.second_digit_surv`) only when the lowest nonzero digit sits in column j ≥ 1; for a
    lowest nonzero digit in column 0 the law would read "m ≢ 1 (mod 9)", which the lane does not
    prove (`R5C.second_digit` has the hypothesis 1 ≤ j: e 0 ≡ 1 (mod 9), not 7).  The portrait states
    the proved form.
  * "the core of the cube, 4 ^ k for a shadow m = 3 k, is a shadow" is NOT a theorem of the lane: the
    quietness of 4 ^ m = (4 ^ k) ^ 3 constrains the digits of 4 ^ k in columns 0, 1 and 2 only through
    the cube law (`shadow_cube_core`); the forced digits of `R6B.cube_force` need the extra hypothesis
    that 4 ^ k itself is quiet.  The portrait states the cube facts with that hypothesis.
  * "a window of 4 ^ m in the bottom half at one scale has no digit 2" is FALSE: the smallest
    counterexample is the window of 4 ^ 2 = 16 = 121₃ at scale 4, which is 16 ≤ (3 ^ 4 − 1) / 2 = 40 =
    1111₃ while column 1 carries the digit 2 (`../scripts/r10c_check.py`).  The bottom-half law
    (`shadow_iff_bottom_half`) needs every scale: the window at scale p + 1 of a dirty column p lies
    in the top half (`dirty_digit_top_escape`).

Every statement was checked with exact integer arithmetic (`../scripts/r9a_check.py`: the portrait
conjuncts on the shadows 0, 1, 4; the loud-majority statements on all K < 3 ^ 12;
`../scripts/r10c_check.py`: the new portrait conjuncts and the new equivalences on all K < 3 ^ 12;
`../scripts/r14c_check.py`: the corrected final section of the companion rA14c_crown2.lean — its
portrait conjuncts and its equivalences on all K < 3 ^ 12).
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
import r4c2_modpow
import r4c_transducers
import r4d_element
import r5a_tiling
import r5c_small
import r6a_selector
import r6b_distances
import r6c_cube
import r7a_generator
import r7b_modpow
import r7c_records
import r8a_twoadic
import r8c_omegatail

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

/-- THE GATE IS THE Ω-SHADOW WAVE TAIL OF THE MONOLITH.  No exponent K ≥ 5 is quiet exactly when
every exponent K > 500 that satisfies the omega tail owns a ternary digit 2 (`R8C.TailF`; a quiet
4 ^ K with K > 500 satisfies the tail, `R8C.shadow_imp_tail`, and the exponents 5 ≤ K ≤ 500 are
killed by the kernel receipt, `R8C.base_500`).  Source: r8c_omegatail. -/
theorem gate_iff_tailF : R1D.Gate ↔ R8C.TailF := R8C.tailF_iff_gate.symm

/-- THE GATE IN EVEN-EXPONENT FORM.  No exponent K ≥ 5 is quiet exactly when every exponent K ≥ 8
owns a ternary digit 2: the exponents 5, 6 and 7 are loud by the kernel receipt below 501
(`R7C.kill_bound5_501`), and a number that is not quiet has a digit 2 (`R1D.exists_digit_of_not_quiet`). -/
theorem gate_iff_eight : R1D.Gate ↔ ∀ K : Nat, 8 ≤ K → ∃ p, d p (4 ^ K) = 2 := by
  constructor
  · intro hG K hK
    exact R1D.exists_digit_of_not_quiet (4 ^ K) (hG K (by omega))
  · intro h K hK hq
    by_cases h8 : 8 ≤ K
    · obtain ⟨p, hp⟩ := h K h8
      exact hq p hp
    · obtain ⟨p, _, hp⟩ := R7C.kill_bound5_501 K hK (by omega)
      exact hq p hp

/-! ### Part 1b — the monolith's vocabulary: the quotient word and the eternal shadow -/

/-- The quotient word of an exponent: `z = (4 ^ m − 1) / 3` (the monolith's `cleanQuot`).  The
module `r9c_separation.lean` defines the same object (`R9C.cleanQuot`) but sorts after this file and
cannot be imported here; the definition is repeated verbatim, so `R9A.cleanQuot m` is `R9C.cleanQuot m`. -/
def cleanQuot (m : Nat) : Nat := (4 ^ m - 1) / 3

/-- An exponent is ETERNALLY SHADOWED (the monolith's `GSTShadowGapReceipt.EternallyShadowed`) when
every window of its power at every scale is clean: for all L and all p < L + 1, column p of 4 ^ m is
not the digit 2.  This is the definition of `R9C.EternallyShadowed`, repeated; `R4D.Shadow` is the
form of the lane (`eternally_shadowed_iff_shadow`). -/
def EternallyShadowed (m : Nat) : Prop := ∀ L p : Nat, p < L + 1 → d p (4 ^ m) ≠ 2

/-- THE REMAINING CONTENT of the monolith (`GSTShadowGapReceipt.THE_REMAINING_CONTENT` as a
proposition): no exponent m ≥ 5 is eternally shadowed (`R9C.RemainingContent`, repeated). -/
def RemainingContent : Prop := ∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m

/-- Every power of four is one plus three times its quotient word: `4 ^ m = 3 * cleanQuot m + 1`. -/
theorem pow4_eq_succ_three_mul_cleanQuot (m : Nat) : 4 ^ m = 3 * cleanQuot m + 1 := by
  have h1 : 4 ^ m % 3 = 1 := pow4_mod_three m
  have hdm : 3 * (4 ^ m / 3) + 4 ^ m % 3 = 4 ^ m := Nat.div_add_mod (4 ^ m) 3
  rw [h1] at hdm
  unfold cleanQuot
  omega

/-- Column q + 1 of 4 ^ m is column q of its quotient word. -/
theorem digit_pow4_succ (m q : Nat) : d (q + 1) (4 ^ m) = d q (cleanQuot m) := by
  rw [pow4_eq_succ_three_mul_cleanQuot m]
  exact R7A.digit_shift_up (cleanQuot m) 1 q (by decide)

/-- THE ETERNAL SHADOW IS THE SHADOW.  The window form of the monolith (`EternallyShadowed m`) and
the form of the lane (`R4D.Shadow m`: no ternary digit of 4 ^ m equals 2) say the same thing. -/
theorem eternally_shadowed_iff_shadow (m : Nat) : EternallyShadowed m ↔ R4D.Shadow m := by
  constructor
  · intro h
    show ∀ p, d p (4 ^ m) ≠ 2
    intro p
    exact h p p (by omega)
  · intro h L p _
    exact h p

/-- THE CLEAN-WORD REDUCTION.  An exponent m is a shadow exactly when its quotient word is quiet: no
column of `cleanQuot m` carries the digit 2 (column 0 of 4 ^ m is 1, and column q + 1 of 4 ^ m is
column q of the quotient word). -/
theorem shadow_iff_clean_quotient (m : Nat) : R4D.Shadow m ↔ (∀ q, d q (cleanQuot m) ≠ 2) := by
  constructor
  · intro h q
    have hq := h (q + 1)
    rw [digit_pow4_succ] at hq
    exact hq
  · intro h p
    cases p with
    | zero =>
        rw [digit_zero_pow4 m]
        decide
    | succ q =>
        have hq := h q
        rw [← digit_pow4_succ] at hq
        exact hq

/-- THE GATE IN CLEAN-WORD FORM (the clean-word equation).  The gate holds exactly when every
exponent m ≥ 5 owns a dirty column in its quotient word: some column q of `cleanQuot m` carries the
digit 2. -/
theorem gate_iff_clean_word_equation :
    R1D.Gate ↔ (∀ m : Nat, 5 ≤ m → ∃ q, d q (cleanQuot m) = 2) := by
  constructor
  · intro hG m hm
    apply Classical.byContradiction
    intro hc
    exact hG m hm ((shadow_iff_clean_quotient m).mpr fun q hq => hc ⟨q, hq⟩)
  · intro h m hm hq
    obtain ⟨q, hq2⟩ := h m hm
    exact ((shadow_iff_clean_quotient m).mp hq) q hq2

/-- THE REMAINING CONTENT IS THE GATE.  No exponent m ≥ 5 is eternally shadowed (`RemainingContent`)
exactly when no exponent K ≥ 5 is quiet (`R1D.Gate`). -/
theorem remaining_content_iff_gate : RemainingContent ↔ R1D.Gate := by
  constructor
  · intro h K hK hq
    have hsh : EternallyShadowed K := by
      intro L p _
      exact hq p
    exact h K hK hsh
  · intro h m hm hsh
    have hq : R1D.quiet (4 ^ m) := by
      intro p
      exact hsh p p (by omega)
    exact h m hm hq

/-- THE FOUR FORMS OF THE BRIEF, AS A CHAIN.  The chain `Gate ↔ TreeGate ↔ ErdosTernary2 ↔ set form`
of the brief is written with explicit parentheses (Lean core declares `↔` without associativity, so the
bare chain does not parse).  The conjunction `equivalent_forms` below carries the pairwise statements;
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
set form of the shadows, the universal non-shadow statement, the socket, the omega-shadow wave tail of
the monolith, the clean-word equation, the even-exponent form and the remaining content of the
monolith are equivalent. -/
theorem equivalent_forms :
    (R1D.Gate ↔ R2B.TreeGate) ∧ (R2B.TreeGate ↔ R1D.ErdosTernary2) ∧
      (R1D.ErdosTernary2 ↔ (∀ m, R4D.Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4)) ∧
      (R1D.Gate ↔ ∀ m, 5 ≤ m → ¬ R4D.Shadow m) ∧
      ((∀ m, 5 ≤ m → ¬ R4D.Shadow m) ↔ R6A.ustar_socket) ∧
      (R1D.Gate ↔ R8C.TailF) ∧ (R8C.TailF ↔ R1D.ErdosTernary2) ∧
      (R1D.Gate ↔ (∀ m : Nat, 5 ≤ m → ∃ q, d q (cleanQuot m) = 2)) ∧
      (R1D.Gate ↔ (∀ K : Nat, 8 ≤ K → ∃ p, d p (4 ^ K) = 2)) ∧
      (R1D.Gate ↔ RemainingContent) :=
  ⟨gate_iff_tree_gate, R2B.erdos_ternary_2_iff_tree_gate.symm, R4D.shadow_set_iff_exhibited.symm,
    gate_iff_no_shadow, R6A.ustar_socket_iff.symm, gate_iff_tailF, R8C.tailF_iff_erdos_ternary_2,
    gate_iff_clean_word_equation, gate_iff_eight, remaining_content_iff_gate.symm⟩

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
  8. any selector that refutes every least counterexample (r1a_roof, `R1A.gate_of_selector`);
  9. the candidate ratio law `R8A.TwoadicRatio`: 3 · v2 x ≤ 4 · D x for every quiet x ≥ 1
     (r8a_twoadic, `R8A.gate_of_twoadic_ratio`);
  10. the omega-shadow wave tail of the monolith (r8c_omegatail, `R8C.gate_of_tailF`);
  11. the clean-word equation (this file, `gate_iff_clean_word_equation`).
Round r14c removed the former item 9, the candidate linear 2-adic law `R8A.TwoadicLaw` (v2 x ≤ D x + 2
for every quiet x ≥ 1, `R8A.gate_of_twoadic_law`): that hypothesis is FALSE — its smallest
counterexample is x = 711 830 699 769 856 = 10110100101100110101001000110011₃, quiet, with 32 ternary
digits and the 2-adic valuation 35 (`R12B.twoadic_counterexample`, `R12B.twoadic_law_refuted` in
rA12b_audit.lean) — so its implication to the gate is vacuous and it is not a sufficient condition of
the lane.  The candidate ratio law survives (no counterexample is known; 3 · 35 = 105 ≤ 4 · 32 = 128
at the counterexample of the linear law, `R12B.twoadic_ratio_at_counterexample`).
STATUS OF THE HYPOTHESES (the audit rA12b_audit.lean, which sorts after this file).  The hypotheses
1, 2, 5, 6, 7, 8, 10 and 11 are EQUIVALENT to the gate (`R12B.cut_selector_iff_gate`,
`R12B.state_selector_iff_gate`, `R12B.lanes_iff_gate`, `gate_iff_socket`, `R12B.faces_iff_gate`
(and `R12B.faces_full_iff_gate` without the exclusion v ≠ 4), `R12B.selector_iff_gate`,
`gate_iff_tailF`, `gate_iff_clean_word_equation`): under the gate they have no instance or their
conclusion is the gate.  The hypotheses 3, 4 and 9 are STRONGER than the gate: they imply it, and no
converse is proved (`R12B.window_id_of_kill_bound5`: the kill bound implies the weakest window). -/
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
      R1D.Gate) ∧
    (R8A.TwoadicRatio → R1D.Gate) ∧
    (R8C.TailF → R1D.Gate) ∧
    ((∀ m : Nat, 5 ≤ m → ∃ q, d q (cleanQuot m) = 2) → R1D.Gate) :=
  ⟨R1A.gate_of_cut_selector, gate_of_state_selector, R7C.gate_of_kill_bound5,
    R4A.gate_of_sublinear_window,
    fun h1 h2 h3 => gate_iff_no_shadow.mpr (R6A.no_shadow_of_dispatch h1 h2 h3),
    fun hs => gate_iff_no_shadow.mpr (R6A.no_shadow_of_socket hs),
    R1D.gate_of_faces, R1A.gate_of_selector,
    R8A.gate_of_twoadic_ratio, R8C.gate_of_tailF,
    gate_iff_clean_word_equation.mpr⟩

/-! ### Part 2b — the window laws of the separation attack -/

/-- The successor law of the powers of three. -/
theorem three_pow_succ_mul (k : Nat) : 3 ^ (k + 1) = 3 * 3 ^ k :=
  (Nat.pow_succ 3 k).trans (Nat.mul_comm _ _)

/-- Every power of three is odd. -/
theorem three_pow_odd (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hpow := three_pow_succ_mul k
      have hmod : (3 * 3 ^ k) % 2 = (3 % 2 * (3 ^ k % 2)) % 2 := Nat.mul_mod 3 (3 ^ k) 2
      omega

/-- Half of a power of three is exact: `2 * ((3 ^ k − 1) / 2) = 3 ^ k − 1`. -/
theorem three_pow_half (k : Nat) : 2 * ((3 ^ k - 1) / 2) = 3 ^ k - 1 := by
  have hodd : 3 ^ k % 2 = 1 := three_pow_odd k
  omega

/-- THE WINDOW SPLIT.  The window of n at scale k + 1 is its window at scale k plus 3 ^ k times
column k of n (`R1B.mod_split`). -/
theorem mod_pow_split (n k : Nat) : n % 3 ^ (k + 1) = n % 3 ^ k + 3 ^ k * d k n :=
  (R1B.mod_split n k).trans (Nat.add_comm (3 ^ k * d k n) (n % 3 ^ k))

/-- A CLEAN WINDOW LIES IN THE BOTTOM HALF.  If no column below k of n carries the digit 2, then the
window n % 3 ^ k is at most (3 ^ k − 1) / 2 (the number whose k columns are all 1). -/
theorem clean_window_bottom_half (n k : Nat) (hclean : ∀ p : Nat, p < k → d p n ≠ 2) :
    n % 3 ^ k ≤ (3 ^ k - 1) / 2 := by
  induction k with
  | zero =>
      rw [Nat.pow_zero]
      omega
  | succ k ih =>
      have ih' : n % 3 ^ k ≤ (3 ^ k - 1) / 2 := ih (fun p hp => hclean p (by omega))
      have hd : d k n ≤ 1 := by
        have hne := hclean k (by omega)
        have hlt := digit_lt k n
        omega
      have hsplit := mod_pow_split n k
      have hC := three_pow_half k
      have hD := three_pow_half (k + 1)
      have hE := three_pow_succ_mul k
      rcases Nat.lt_or_ge (d k n) 1 with hlt1 | hge1
      · have hd0 : d k n = 0 := by omega
        have hz : 3 ^ k * d k n = 0 := by
          calc 3 ^ k * d k n = 3 ^ k * 0 := by rw [hd0]
            _ = 0 := Nat.mul_zero _
        omega
      · have hd1 : d k n = 1 := by omega
        have ho : 3 ^ k * d k n = 3 ^ k := by
          calc 3 ^ k * d k n = 3 ^ k * 1 := by rw [hd1]
            _ = 3 ^ k := Nat.mul_one _
        omega

/-- A DIRTY COLUMN FORCES ITS WINDOW INTO THE TOP HALF.  If column p of n is the digit 2, then the
window at scale p + 1 exceeds (3 ^ (p + 1) − 1) / 2. -/
theorem dirty_digit_top_escape (n p : Nat) (hdirty : d p n = 2) :
    (3 ^ (p + 1) - 1) / 2 < n % 3 ^ (p + 1) := by
  have hsplit := mod_pow_split n p
  rw [hdirty] at hsplit
  have hC := three_pow_half (p + 1)
  have hE := three_pow_succ_mul p
  omega

/-- THE BOTTOM-HALF LAW.  An exponent m is a shadow exactly when every window of its power lies in
the bottom half: `4 ^ m % 3 ^ k ≤ (3 ^ k − 1) / 2` for every scale k. -/
theorem shadow_iff_bottom_half (m : Nat) :
    R4D.Shadow m ↔ (∀ k : Nat, 4 ^ m % 3 ^ k ≤ (3 ^ k - 1) / 2) := by
  constructor
  · intro h k
    exact clean_window_bottom_half (4 ^ m) k (fun p _ => h p)
  · intro hbottom
    show ∀ p, d p (4 ^ m) ≠ 2
    intro p hpdirty
    have hesc := dirty_digit_top_escape (4 ^ m) p hpdirty
    have hbot := hbottom (p + 1)
    omega

/-- ESCAPE CERTIFICATE: A LEADING DIGIT 2.  If the power 4 ^ m has its leading digit 2 (its window at
scale ℓ + 1 is the whole number and lies above the half line `2 * 3 ^ ℓ`), then m is not a shadow. -/
theorem loud_of_leading_digit_two (m ℓ : Nat) (hhi : 4 ^ m < 3 ^ (ℓ + 1))
    (hlead : 2 * 3 ^ ℓ ≤ 4 ^ m) : ¬ R4D.Shadow m := by
  intro hsh
  have hbot := (shadow_iff_bottom_half m).mp hsh (ℓ + 1)
  have hmod : 4 ^ m % 3 ^ (ℓ + 1) = 4 ^ m := Nat.mod_eq_of_lt hhi
  rw [hmod] at hbot
  have hC := three_pow_half (ℓ + 1)
  have hE := three_pow_succ_mul ℓ
  have hpos := three_pow_pos ℓ
  omega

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

/-! ### Part 3b — the 2-adic facts -/

/-- THE SHADOW RATIO.  A shadow m ≥ 1 is a quiet multiple of 2 ^ (2 m) with at most 2 m ternary
digits: its 2-adic valuation is 2 m and 4 ^ m < 3 ^ (2 m) (`R8A.shadow_twoadic`). -/
theorem shadow_twoadic (m : Nat) (hm : 1 ≤ m) (h : R4D.Shadow m) :
    R8A.v2 (4 ^ m) = 2 * m ∧ 4 ^ m < 3 ^ (2 * m) :=
  R8A.shadow_twoadic m h hm

/-- THE DIGIT COUNT OF 4 ^ K.  For every K ≥ 5 the number 4 ^ K has more than 5 K / 4 and at most
2 K − 3 ternary digits (`R8A.digits_four_pow_gt`, `R8A.digits_four_pow_lt_three`); this holds for
every exponent, quiet or not. -/
theorem digits_four_pow_bounds (K : Nat) (hK : 5 ≤ K) :
    5 * K / 4 < R4A.D (4 ^ K) ∧ R4A.D (4 ^ K) ≤ 2 * K - 3 :=
  ⟨R8A.digits_four_pow_gt K (by omega), R8A.digits_four_pow_lt_three K hK⟩

/-- A POSITIVE POWER OF FOUR IS EVEN. -/
theorem four_pow_even (m : Nat) (hm : 1 ≤ m) : 4 ^ m % 2 = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  subst hj
  rw [Nat.pow_succ, Nat.mul_mod]
  omega

/-- AN EVEN NUMBER OF ODD BLOCKS.  A positive shadow has an even number of blocks of digits 1 of odd
length: a quiet number is odd exactly when an odd number of its blocks have valuation 0, that is,
odd length (`R8A.quiet_parity`), and 4 ^ m is even for m ≥ 1. -/
theorem shadow_blocks_even (m : Nat) (hm : 1 ≤ m) (h : R4D.Shadow m) :
    R8A.countEq 0 (R8A.runsOf (4 ^ m)) % 2 = 0 := by
  have hp := R8A.quiet_parity (4 ^ m) h
  have hmod : 4 ^ m % 2 = 0 := four_pow_even m hm
  omega

/-- Every pending block of digits 1 produces a block: `runsFrom (c + 1) t` has a member. -/
theorem runsFrom_succ_mem : ∀ (t : List Bool) (c : Nat), ∃ L, L ∈ R5A.runsFrom (c + 1) t := by
  intro t
  induction t with
  | nil =>
      intro c
      rw [R5A.runsFrom_succ_nil]
      exact ⟨c + 1, List.mem_cons.mpr (Or.inl rfl)⟩
  | cons b t ih =>
      intro c
      cases b with
      | false =>
          rw [R5A.runsFrom_succ_false]
          exact ⟨c + 1, List.mem_cons.mpr (Or.inl rfl)⟩
      | true =>
          rw [R5A.runsFrom_succ_true]
          exact ih (c + 1)

/-- A string that starts with a digit 1 has a block. -/
theorem runsFrom_zero_true_mem (t : List Bool) : ∃ L, L ∈ R5A.runsFrom 0 (true :: t) := by
  rw [R5A.runsFrom_zero_true]
  exact runsFrom_succ_mem t 0

/-- THE BLOCKS OF A POWER OF FOUR.  The list of the maximal blocks of digits 1 of 4 ^ m is not
empty: column 0 of 4 ^ m is the digit 1. -/
theorem runs_pow_four_mem (m : Nat) : ∃ L, L ∈ R8A.runsOf (4 ^ m) := by
  have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow _ 4 (by decide)
  have hD : 1 ≤ R4A.D (4 ^ m) := R4A.digits_pos (4 ^ m) hpos
  obtain ⟨n, hn⟩ : ∃ n, R4A.D (4 ^ m) = n + 1 := ⟨R4A.D (4 ^ m) - 1, by omega⟩
  have hb : R4B.bits (4 ^ m) (n + 1) = decide (d 0 (4 ^ m) = 1) :: R4B.bits ((4 ^ m) / 3) n := rfl
  have hd : d 0 (4 ^ m) = 1 := digit_zero_pow4 m
  have hdec : decide (d 0 (4 ^ m) = 1) = true := (decide_eq_true_iff).mpr hd
  show ∃ L, L ∈ R5A.runsFrom 0 (R4B.bits (4 ^ m) (R4A.D (4 ^ m)))
  rw [hn, hb, hdec]
  exact runsFrom_zero_true_mem _

/-- THE MINIMUM OF THE BLOCK VALUATIONS IS ATTAINED.  A nonempty list of block lengths has an entry
whose valuation `R8A.rho` is at most the valuation of every entry. -/
theorem rho_min_attained : ∀ (l : List Nat), (∃ L0, L0 ∈ l) →
    ∃ M, M ∈ l ∧ ∀ L ∈ l, R8A.rho M ≤ R8A.rho L := by
  intro l
  induction l with
  | nil =>
      intro h
      obtain ⟨L0, h0⟩ := h
      simp at h0
  | cons L t ih =>
      intro _
      cases t with
      | nil =>
          refine ⟨L, List.mem_cons.mpr (Or.inl rfl), fun L' hL' => ?_⟩
          rw [List.mem_singleton.mp hL']
          omega
      | cons L1 t1 =>
          obtain ⟨M1, hM1, hmin1⟩ := ih ⟨L1, List.mem_cons.mpr (Or.inl rfl)⟩
          by_cases hle : R8A.rho L ≤ R8A.rho M1
          · refine ⟨L, List.mem_cons.mpr (Or.inl rfl), fun L' hL' => ?_⟩
            rcases List.mem_cons.mp hL' with h' | h'
            · rw [h']
              omega
            · have h2 := hmin1 L' h'
              omega
          · refine ⟨M1, List.mem_cons.mpr (Or.inr hM1), fun L' hL' => ?_⟩
            rcases List.mem_cons.mp hL' with h' | h'
            · rw [h']
              omega
            · have h2 := hmin1 L' h'
              omega

/-- A SHADOW NEEDS CANCELLATION BETWEEN ITS BLOCKS.  For a shadow m ≥ 2 there is a valuation m0 (the
minimum of the valuations of the blocks of digits 1 of 4 ^ m) such that every block has valuation at
least m0 and at least two blocks have valuation m0: if a single block attained the minimum, the
valuation of 4 ^ m would be that minimum (`R8A.quiet_v2_eq_of_runs`), not 2 m. -/
theorem shadow_block_cancellation (m : Nat) (hm : 2 ≤ m) (h : R4D.Shadow m) :
    ∃ m0, R8A.AllGE m0 (R8A.runsOf (4 ^ m)) ∧ 2 ≤ R8A.countEq m0 (R8A.runsOf (4 ^ m)) := by
  obtain ⟨L0, hL0, hmin⟩ := rho_min_attained (R8A.runsOf (4 ^ m)) (runs_pow_four_mem m)
  have hle : R8A.AllGE (R8A.rho L0) (R8A.runsOf (4 ^ m)) := fun L hL => hmin L hL
  have hex : ∃ L, L ∈ R8A.runsOf (4 ^ m) ∧ R8A.rho L = R8A.rho L0 := ⟨L0, hL0, rfl⟩
  exact ⟨R8A.rho L0, hle, R8A.shadow_cancellation m (R8A.rho L0) hm h hle hex⟩

/-- A SHADOW IS NOT A SINGLE BLOCK.  For a shadow m ≥ 2 the digit string of 4 ^ m is not one block of
digits 1 (`R8A.shadow_not_single_run`). -/
theorem shadow_not_single_block (m : Nat) (hm : 2 ≤ m) (h : R4D.Shadow m) :
    ∀ L, R8A.runsOf (4 ^ m) ≠ [L] :=
  fun L => R8A.shadow_not_single_run m L hm h

/-! ### Part 3c — the cube facts -/

/-- THE CUBE CORE OF A SHADOW DIVISIBLE BY 3.  Let m be a shadow with m ≡ 0 (mod 3), say m = 3 k.
Then 4 ^ m = (4 ^ k) ^ 3: the number y = 4 ^ k is the CORE of the cube, and its cube is quiet.  Hence:
  * k ≢ 2 (mod 3): otherwise column 1 of y would be 2 (`rung_two`) and column 2 of y ^ 3 = 4 ^ m
    would be 2 (`R6C.cube_digit_two`);
  * k ≢ 1 (mod 9): otherwise 4 ^ k ≡ 4 (mod 27) has the digits 1, 1, 0 and column 3 of y ^ 3 would
    be 2 (`R6C.face_zero`);
  * y ^ 3 is quiet (`R6C.F0 y`), column 0 of y is 1, and y is 1 or 4 modulo 9 (`R6C.member_mod_nine`);
  * column 2 of 4 ^ m is column 1 of y, and column 3 of 4 ^ m is (2 · d 1 y + d 2 y) modulo 3
    (`R6C.cube_digit_two`, `R6C.face_zero`), so neither is 2;
  * when y itself is quiet (k is a shadow) and column 1 of y is 1, column 2 of y is 1, and when
    moreover column 3 of y is 1, column 4 of y is 1 (`R6B.cube_force`, `R6B.cube_force`').
The quietness of y is NOT a consequence (see the header); the last item carries it as a hypothesis. -/
theorem shadow_cube_core (m : Nat) (h : R4D.Shadow m) (hm3 : m % 3 = 0) :
    ∃ k, m = 3 * k ∧ k % 3 ≠ 2 ∧ k % 9 ≠ 1 ∧ R6C.F0 (4 ^ k) ∧ d 0 (4 ^ k) = 1 ∧
      (4 ^ k % 9 = 1 ∨ 4 ^ k % 9 = 4) ∧
      d 2 (4 ^ m) = d 1 (4 ^ k) ∧ d 3 (4 ^ m) = (2 * d 1 (4 ^ k) + d 2 (4 ^ k)) % 3 ∧
      (R4D.Shadow k → d 1 (4 ^ k) = 1 → d 2 (4 ^ k) = 1 ∧ (d 3 (4 ^ k) = 1 → d 4 (4 ^ k) = 1)) := by
  obtain ⟨k, hk⟩ : ∃ k, m = 3 * k := ⟨m / 3, by have hdm := Nat.div_add_mod m 3; omega⟩
  have he : (4 ^ k) ^ 3 = 4 ^ m := by
    rw [pow_three, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hF0 : R6C.F0 (4 ^ k) := by
    intro p
    rw [he]
    exact h p
  have hd0 : d 0 (4 ^ k) = 1 := digit_zero_pow4 k
  have hnm : ¬ 3 ∣ 4 ^ k := by
    intro hd
    have hz : 4 ^ k % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [pow4_mod_three k] at hz
    omega
  have h9 := R6C.member_mod_nine (4 ^ k) hF0 hnm
  have hd2 : d 2 (4 ^ m) = d 1 (4 ^ k) := by
    have hx := R6C.cube_digit_two (4 ^ k) hd0
    rw [he] at hx
    exact hx
  have hd1ne : d 1 (4 ^ k) ≠ 2 := fun hv => h 2 (hd2.trans hv)
  have hd3 : d 3 (4 ^ m) = (2 * d 1 (4 ^ k) + d 2 (4 ^ k)) % 3 := by
    have hx := R6C.face_zero (4 ^ k) hd0 hd1ne
    rw [he] at hx
    exact hx
  have hk3 : k % 3 ≠ 2 := by
    intro hv
    exact hd1ne (rung_two k hv)
  have hk9 : k % 9 ≠ 1 := by
    intro h9k
    obtain ⟨t, ht⟩ : ∃ t, k = 1 + 9 * t := ⟨(k - 1) / 9, by omega⟩
    have hmod : 4 ^ (1 + 9 * t) % 27 = 4 % 27 := R5B.four_pow_mod_period_mul 1 2 t
    have h1' : d 1 (4 ^ (1 + 9 * t)) = d 1 4 := digit_eq_of_mod (k := 3) (p := 1) (by decide) hmod
    have h2' : d 2 (4 ^ (1 + 9 * t)) = d 2 4 := digit_eq_of_mod (k := 3) (p := 2) (by decide) hmod
    rw [ht] at hd3
    rw [h1', h2'] at hd3
    have hz1 : d 1 4 = 1 := by decide
    have hz2 : d 2 4 = 0 := by decide
    rw [hz1, hz2] at hd3
    -- the rewrite leaves `(2 * 1 + 0) % 3 = 2`, which `rw` closes by evaluation
    exact h 3 (by rw [hd3])
  refine ⟨k, hk, hk3, hk9, hF0, hd0, h9, hd2, hd3, ?_⟩
  intro hsk hd1k
  have hy : R6B.quiet (4 ^ k) := hsk
  have hy3 : R6B.quiet ((4 ^ k) ^ 3) := hF0
  exact ⟨R6B.cube_force (4 ^ k) hy hy3 hd0 hd1k,
    fun hd3k => R6B.cube_force' (4 ^ k) hy hy3 hd0 hd1k hd3k⟩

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
  * a proper cut of m produces a smaller shadow that is at least 5 (`R1A.roof_descent_mod`);
  * [2-adic] the valuation of 4 ^ m is 2 m and 4 ^ m < 3 ^ (2 m) (`R8A.shadow_twoadic`); 4 ^ m has
    more than 5 m / 4 and fewer than 2 m ternary digits (at most 2 m − 3; `R8A`); the number of
    blocks of digits 1 of odd length is even (`R8A.quiet_parity`); the blocks are not a single block
    (`R8A.shadow_not_single_run`); the least block valuation is attained by at least two blocks
    (`R8A.shadow_cancellation`);
  * [cube] when 3 ∣ m, with m = 3 k: k ≢ 2 (mod 3), k ≢ 1 (mod 9), the cube (4 ^ k) ^ 3 = 4 ^ m is
    quiet, column 0 of 4 ^ k is 1, 4 ^ k ≡ 1 or 4 (mod 9), column 2 of 4 ^ m is column 1 of 4 ^ k and
    column 3 of 4 ^ m is (2 · d 1 + d 2) (mod 3) of 4 ^ k; and if 4 ^ k is quiet with column 1 equal
    to 1, its columns 2 and (when column 3 is 1) 4 are forced to 1 (`R6B.cube_force`);
  * [separation] every window of 4 ^ m lies in the bottom half, 4 ^ m % 3 ^ k ≤ (3 ^ k − 1) / 2 for
    every k; the quotient word cleanQuot m = (4 ^ m − 1) / 3 is quiet; m satisfies the omega tail
    of the monolith (`R8C.shadow_imp_tail`, available since 500 < m).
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
      (∀ L, R1A.ProperCut m L → R4D.Shadow (m % 3 ^ L) ∧ 5 ≤ m % 3 ^ L ∧ m % 3 ^ L < m) ∧
      (R8A.v2 (4 ^ m) = 2 * m ∧ 4 ^ m < 3 ^ (2 * m)) ∧
      (5 * m / 4 < R4A.D (4 ^ m) ∧ R4A.D (4 ^ m) ≤ 2 * m - 3) ∧
      R8A.countEq 0 (R8A.runsOf (4 ^ m)) % 2 = 0 ∧
      (∀ L, R8A.runsOf (4 ^ m) ≠ [L]) ∧
      (∃ m0, R8A.AllGE m0 (R8A.runsOf (4 ^ m)) ∧ 2 ≤ R8A.countEq m0 (R8A.runsOf (4 ^ m))) ∧
      (m % 3 = 0 → ∃ k, m = 3 * k ∧ k % 3 ≠ 2 ∧ k % 9 ≠ 1 ∧ R6C.F0 (4 ^ k) ∧ d 0 (4 ^ k) = 1 ∧
        (4 ^ k % 9 = 1 ∨ 4 ^ k % 9 = 4) ∧
        d 2 (4 ^ m) = d 1 (4 ^ k) ∧ d 3 (4 ^ m) = (2 * d 1 (4 ^ k) + d 2 (4 ^ k)) % 3 ∧
        (R4D.Shadow k → d 1 (4 ^ k) = 1 → d 2 (4 ^ k) = 1 ∧ (d 3 (4 ^ k) = 1 → d 4 (4 ^ k) = 1))) ∧
      (∀ k, 4 ^ m % 3 ^ k ≤ (3 ^ k - 1) / 2) ∧ (∀ q, d q (cleanQuot m) ≠ 2) ∧
      R8C.OmegaTail m := by
  have h2187 : 2187 ≤ m := shadow_ge_2187 m hm h
  exact ⟨shadow_six m hm h, shadow_ge_501 m hm h, h2187, R2B.least_mod_three m hm h,
    (R4D.shadow_iff_levels m).mp h, R4D.shadow_survivor_seven m hm h, shadow_dead_distances m h,
    shadow_succ_three m h, shadow_cube m (by omega) h, shadow_lowest_digit m (by omega) h,
    shadow_next_digit m h, shadow_no_lowest_two m h, shadow_kill_column m (by omega) h,
    shadow_cut_descent m h,
    shadow_twoadic m (by omega) h, digits_four_pow_bounds m hm, shadow_blocks_even m (by omega) h,
    shadow_not_single_block m (by omega) h, shadow_block_cancellation m (by omega) h,
    shadow_cube_core m h, (shadow_iff_bottom_half m).mp h, (shadow_iff_clean_quotient m).mp h,
    R8C.shadow_imp_tail m (by omega) h⟩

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

/-- THE MODULAR TABLE IS THE LEVEL-8 TABLE.  For a residue class r < 2187 the ascending table
`R4C2.level8Up` of r4c2_modpow (the classes kept by the modular test `R4C2.quietMod 8`, evaluated by
the kernel without any power 4 ^ K, `R4C2.range_filter_mod`) is the level-8 table `R4D.level8` of
r4d_element: both are the classes below 3 ^ 7 whose power of four is quiet below column 8. -/
theorem level8Up_iff_level8 (r : Nat) (hr : r < 2187) : r ∈ R4C2.level8Up ↔ r ∈ R4D.level8 := by
  have h37 : (3 : Nat) ^ 7 = 2187 := by decide
  constructor
  · intro hmem
    have hq : quietN 8 r := (R4C2.quietMod_iff 8 r).mp ((R4C2.mem_level8Up_iff r hr).mp hmem)
    rw [← R4D.surv8_eq]
    exact (surv_mem 7 r).mpr ⟨by rw [h37]; exact hr, hq⟩
  · intro hmem
    have hq : quietN 8 r := ((surv_mem 7 r).mp (by rw [R4D.surv8_eq]; exact hmem)).2
    exact (R4C2.mem_level8Up_iff r hr).mpr ((R4C2.quietMod_iff 8 r).mpr hq)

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

/-- ESCAPE CERTIFICATE: A DIRTY COLUMN.  If column p of 4 ^ K is the digit 2, then the window of
4 ^ K at scale p + 1 lies in the top half: (3 ^ (p + 1) − 1) / 2 < 4 ^ K % 3 ^ (p + 1)
(`dirty_digit_top_escape`). -/
theorem dirty_digit_escape (K p : Nat) (hdirty : d p (4 ^ K) = 2) :
    (3 ^ (p + 1) - 1) / 2 < 4 ^ K % 3 ^ (p + 1) :=
  dirty_digit_top_escape (4 ^ K) p hdirty

/-- THE TRIVIAL VALUATION BOUND.  For every positive x the 2-adic valuation is below twice the
number of ternary digits: v2 x < 2 · D x (`R8A.v2_lt_two_digits`). -/
theorem v2_lt_two_digits (x : Nat) (hx : 1 ≤ x) : R8A.v2 x < 2 * R4A.D x :=
  R8A.v2_lt_two_digits x hx

/-- THE LOUD MAJORITY, GATHERED.  What is proved unconditionally about exponents in general:
  * every K ≡ 2 (mod 3) has the digit 2 in column 1 of 4 ^ K;
  * every exponent whose residue modulo 2187 is off the level-8 table has the digit 2 in a column
    between 1 and 7, and the killed classes number 2059;
  * no two shadows sit at distance 2, 6, 10, 13, 17 or 21;
  * every odd n gives a power 2 ^ n with a ternary digit 2;
  * every 5 ≤ K < 501 has the digit 2 in a column at most 3 * D K + 3;
  * every exponent in one of the 19 residue classes modulo 27 of the table has the digit 2 in a
    column at most 6;
  * every K ≥ 5 has more than 5 K / 4 and at most 2 K − 3 ternary digits in 4 ^ K;
  * a digit 2 in column p of 4 ^ K pushes the window at scale p + 1 into the top half;
  * a leading digit 2 of 4 ^ m (the whole number above the half line of its top window) makes m loud;
  * every positive integer has 2-adic valuation below twice its digit count. -/
theorem loud_majority :
    (∀ K, K % 3 = 2 → d 1 (4 ^ K) = 2) ∧
    (∀ r t, r < 2187 → r ∉ R4D.level8 → ∃ p, 1 ≤ p ∧ p ≤ 7 ∧ d p (4 ^ (r + 2187 * t)) = 2) ∧
    ((List.range 2187).filter (fun r => decide (r ∉ R4D.level8))).length = 2059 ∧
    (∀ dd ∈ [2, 6, 10, 13, 17, 21], ∀ K, ¬ (R4D.Shadow K ∧ R4D.Shadow (K + dd))) ∧
    (∀ n, n % 2 = 1 → R1D.noTernaryTwo (2 ^ n) = false) ∧
    (∀ K, 5 ≤ K → K < 501 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2) ∧
    (∀ ρ ∈ [2, 3, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26],
      ∀ t, ∃ p, p ≤ 6 ∧ d p (4 ^ (ρ + 27 * t)) = 2) ∧
    (∀ K, 5 ≤ K → 5 * K / 4 < R4A.D (4 ^ K) ∧ R4A.D (4 ^ K) ≤ 2 * K - 3) ∧
    (∀ K p, d p (4 ^ K) = 2 → (3 ^ (p + 1) - 1) / 2 < 4 ^ K % 3 ^ (p + 1)) ∧
    (∀ m ℓ, 4 ^ m < 3 ^ (ℓ + 1) → 2 * 3 ^ ℓ ≤ 4 ^ m → ¬ R4D.Shadow m) ∧
    (∀ x, 1 ≤ x → R8A.v2 x < 2 * R4A.D x) :=
  ⟨fun K hK => rung_two K hK,
    fun r t hr h => by
      obtain ⟨p, hp1, hp7, _, hp2, _⟩ := loud_off_table r t hr h
      exact ⟨p, hp1, hp7, hp2⟩,
    killed_classes, no_shadow_pair_dead, R1D.odd_loud, kill_bound_receipt_501, residue_table,
    digits_four_pow_bounds, dirty_digit_escape, loud_of_leading_digit_two, v2_lt_two_digits⟩

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms gate_iff_tree_gate
#print axioms gate_iff_erdos_ternary_2
#print axioms gate_iff_no_shadow
#print axioms gate_iff_shadow_set
#print axioms gate_iff_socket
#print axioms gate_iff_tailF
#print axioms gate_iff_eight
#print axioms pow4_eq_succ_three_mul_cleanQuot
#print axioms digit_pow4_succ
#print axioms eternally_shadowed_iff_shadow
#print axioms shadow_iff_clean_quotient
#print axioms gate_iff_clean_word_equation
#print axioms remaining_content_iff_gate
#print axioms gate_iff_all
#print axioms equivalent_forms
#print axioms sufficient_conditions
#print axioms three_pow_succ_mul
#print axioms three_pow_odd
#print axioms three_pow_half
#print axioms mod_pow_split
#print axioms clean_window_bottom_half
#print axioms dirty_digit_top_escape
#print axioms shadow_iff_bottom_half
#print axioms loud_of_leading_digit_two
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
#print axioms shadow_twoadic
#print axioms digits_four_pow_bounds
#print axioms four_pow_even
#print axioms shadow_blocks_even
#print axioms runsFrom_succ_mem
#print axioms runsFrom_zero_true_mem
#print axioms runs_pow_four_mem
#print axioms rho_min_attained
#print axioms shadow_block_cancellation
#print axioms shadow_not_single_block
#print axioms shadow_cube_core
#print axioms shadow_portrait
#print axioms least_counterexample_portrait
#print axioms loud_mod_three
#print axioms loud_off_table
#print axioms killed_classes
#print axioms level8Up_iff_level8
#print axioms no_shadow_pair_dead
#print axioms odd_exponents_loud
#print axioms kill_bound_receipt_501
#print axioms loud_below_501
#print axioms loud_below_2187
#print axioms residue_table
#print axioms dirty_digit_escape
#print axioms v2_lt_two_digits
#print axioms loud_majority

/-!
### THE OPEN PROPOSITION

Everything above is unconditional.  The gate is open.  Below is every hypothesis of the lane that
implies the gate, with its exact Lean statement (copied from the module that proves the implication)
and its status as the theorems of the lane determine it:

  * EQUIVALENT TO THE GATE — the lane proves both directions, so the hypothesis is the open problem
    itself in another vocabulary;
  * STRONGER THAN THE GATE — the lane proves that the hypothesis implies the gate and no converse
    (the hypothesis says more about numbers or exponents than the gate does);
  * FALSE — the hypothesis is refuted by a counterexample theorem, so its implication to the gate is
    vacuous and it is no sufficient condition of the lane.

`quiet` below is `∀ p, d p x ≠ 2` in the namespace of each module (the same expression everywhere).
The equivalences of items 7, 8, 9, 10 and 11 and the refutations of part C are proved in
rA12b_audit.lean (namespace R12B), which sorts after this file and cannot be imported here; they are
collected, with the final ledger of round r14c, in rA14c_crown2.lean (`R14C.ledger_equivalent`,
`R14C.ledger_stronger`, `R14C.ledger_refuted`, `R14C.climb_of_even_iff_gate_imp_climb`).

A. EQUIVALENT TO THE GATE.

1. The socket (r6a_selector.lean, `R6A.ustar_socket_iff`; see `gate_iff_socket`):
   ```lean
   def ustar_socket : Prop :=
     ∀ c k j : Nat, (c = 0 ∨ c = 1 ∨ c = 4) → deg c ≤ k → j % 3 ≠ 0 → 5 ≤ c + 3 ^ k * j →
       ¬ UstarClean c k j
   theorem ustar_socket_iff : ustar_socket ↔ ∀ m : Nat, 5 ≤ m → ¬ R4D.Shadow m
   ```
2. The omega-shadow wave tail of the monolith (r8c_omegatail.lean, `R8C.tailF_iff_gate`; see
   `gate_iff_tailF`):
   ```lean
   def TailF : Prop := ∀ K : Nat, 500 < K → OmegaTail K → ∃ p : Nat, d p (4 ^ K) = 2
   theorem tailF_iff_gate : TailF ↔ R1D.Gate
   ```
3. The clean-word equation (r9c_separation.lean, `R9C.gate_iff_clean_word_equation`; see
   `gate_iff_clean_word_equation`; `cleanQuot m := (4 ^ m - 1) / 3`):
   ```lean
   theorem gate_iff_clean_word_equation :
       R1D.Gate ↔ (∀ m : Nat, 5 ≤ m → ∃ q : Nat, d q (cleanQuot m) = 2)
   ```
4. The remaining content of the monolith (r9c_separation.lean, `R9C.remaining_content_iff_gate`;
   see `remaining_content_iff_gate`; `EternallyShadowed m := ∀ L p : Nat, p < L + 1 → d p (4 ^ m) ≠ 2`):
   ```lean
   def RemainingContent : Prop := ∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m
   theorem remaining_content_iff_gate : RemainingContent ↔ R1D.Gate
   ```
5. The even-exponent form (this file, `gate_iff_eight`):
   ```lean
   R1D.Gate ↔ ∀ K : Nat, 8 ≤ K → ∃ p, d p (4 ^ K) = 2
   ```
6. The tree gate, the monolith's statement and the set form of the shadows (r2b_least.lean,
   r1d_statement.lean, r4d_element.lean; see `equivalent_forms`):
   ```lean
   def TreeGate : Prop := ¬ ∃ K, 5 ≤ K ∧ K ∈ surv (2 * K)
   def ErdosTernary2 : Prop := ∀ n, 9 ≤ n → noTernaryTwo (2 ^ n) = false
   ∀ m, R4D.Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4
   ```
7. The cut selector (r1a_roof.lean, `R1A.gate_of_cut_selector`; the converse is immediate: under the
   gate no exponent m ≥ 5 is quiet, so the hypothesis has no instance — rA12b_audit.lean,
   `R12B.cut_selector_iff_gate`; at every instance the cut selector is refuted by
   `R12B.cut_selector_refuted_at_least`: a least counterexample has no proper cut):
   ```lean
   theorem gate_of_cut_selector
       (hsel : ∀ m, 5 ≤ m → quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) →
         ∃ L, ProperCut m L) :
       ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)
   theorem cut_selector_iff_gate :
       (∀ m, 5 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
         ∃ L, R1A.ProperCut m L) ↔ R1D.Gate
   ```
8. The state selector (r3a_descent.lean, `gate_of_state_selector`; the converse as for the cut
   selector — `R12B.state_selector_iff_gate`; at every instance its conclusion is refuted,
   `R12B.least_not_all_good`):
   ```lean
   theorem gate_of_state_selector
       (hsel : ∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
         ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1) :
       ∀ K, 5 ≤ K → ¬ R1A.quiet (4 ^ K)
   theorem state_selector_iff_gate :
       (∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
         ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1) ↔ R1D.Gate
   ```
9. The general least-counterexample selector (r1a_roof.lean, `R1A.gate_of_selector`; the converse
   is immediate — `R12B.selector_iff_gate`):
   ```lean
   theorem gate_of_selector
       (hsel : ∀ m, 5 ≤ m → (∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) → quiet (4 ^ m) → False) :
       ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)
   theorem selector_iff_gate :
       (∀ m, 5 ≤ m → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) → R1A.quiet (4 ^ m) → False) ↔
         R1D.Gate
   ```
10. The three selector lanes (r6a_selector.lean, `R6A.no_shadow_of_dispatch`): each lane is a
    consequence of the gate (`R12B.lanes_of_gate`), so their conjunction is equivalent to it
    (`R12B.lanes_iff_gate`); whether a single lane implies the gate is not proved (under
    `R12B.NoThinCore` the stratum lane alone is the gate, `R12B.gate_of_ustar_lane_of_no_thin_core`):
    ```lean
    def SixExclusionLane : Prop :=
      ∀ m c k j : Nat, CoveredAnchor m c k j → ∀ s m' : Nat, SixRider s m' → Thin s m' (j * 4 ^ c) →
        ¬ R4D.Shadow m
    def ParityStaircaseLane : Prop :=
      ∀ m c k j : Nat, CoveredAnchor m c k j → ∀ s m' : Nat, PinnedRider s m' → Thin s m' (j * 4 ^ c) →
        ¬ R4D.Shadow m
    def UstarLane : Prop := ∀ m : Nat, 5 ≤ m → UstarStratumCase m → ¬ R4D.Shadow m
    theorem no_shadow_of_dispatch (Hsix : SixExclusionLane) (Hstair : ParityStaircaseLane)
        (Hsocket : UstarLane) : ∀ m : Nat, 5 ≤ m → ¬ R4D.Shadow m
    theorem lanes_iff_gate :
        (R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane) ↔ R1D.Gate
    ```
11. The two faces of the gate (r1d_statement.lean, `R1D.gate_of_faces`): each face is a consequence
    of the gate (`R12B.face_zero_of_gate`, `R12B.face_one_of_gate`), so their conjunction is
    equivalent to it (`R12B.faces_iff_gate`), and so is the form without the exclusion v ≠ 4
    (`R12B.faces_full_iff_gate`; the excluded exponent 13 is loud by the receipt `R1D.kill_K13`):
    ```lean
    theorem gate_of_faces
        (h1 : ∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4 ^ (3 * v + 1)))
        (h0 : ∀ v, 1 ≤ v → ¬ quiet (4 ^ (3 * v))) : Gate
    theorem faces_iff_gate :
        ((∀ v, 2 ≤ v → v ≠ 4 → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧
          (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))) ↔ R1D.Gate
    theorem faces_full_iff_gate :
        ((∀ v, 2 ≤ v → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧ (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))) ↔
          R1D.Gate
    ```
12. The even-exponent statement of the climb (rA10a_climb.lean, `R10A.even_iff_gate`; the
    exponents 5, 6 and 7 are loud by receipt):
    ```lean
    def EvenLoud : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, d p (4 ^ K) = 2
    theorem even_iff_gate : EvenLoud ↔ R1D.Gate
    ```

B. STRONGER THAN THE GATE (each implies the gate; no converse is proved in the lane).

13. The candidate kill bound (r7c_records.lean, `R7C.KillBound5`; kernel receipt for 5 ≤ K < 501 in
    `R7C.kill_bound5_501`, exact arithmetic below 3 ^ 16; the form `R4A.KillBound` of round 4 is
    refuted at K = 1 and K = 4, part C):
    ```lean
    def KillBound5 : Prop := ∀ K, 5 ≤ K → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2
    theorem gate_of_kill_bound5 (h : KillBound5) : R1D.Gate
    ```
14. Any sub-linear window (r4a_kill.lean, `R4A.gate_of_sublinear_window`); the weakest instance is
    the window f = id, `R12B.WindowId := ∀ K, 5 ≤ K → ∃ p, p ≤ K ∧ d p (4 ^ K) = 2`, to which the
    hypothesis is equivalent (`R14C.sublinear_window_iff_window_id`) and which the kill bound implies
    (`R12B.window_id_of_kill_bound5`):
    ```lean
    theorem gate_of_sublinear_window (f : Nat → Nat) (hf : ∀ K, 5 ≤ K → f K ≤ K)
        (h : ∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4 ^ K) = 2) : R1D.Gate
    def WindowId : Prop := ∀ K, 5 ≤ K → ∃ p, p ≤ K ∧ d p (4 ^ K) = 2
    theorem window_id_of_kill_bound5 (h : R7C.KillBound5) : WindowId
    ```
15. The candidate ratio law (r8a_twoadic.lean, `R8A.TwoadicRatio`; no counterexample below 3 ^ 22
    and none through 44 ternary digits; it holds at the counterexample of the linear law,
    `R12B.twoadic_ratio_at_counterexample`):
    ```lean
    def TwoadicRatio : Prop := ∀ x, quiet x → 1 ≤ x → 3 * v2 x ≤ 4 * R4A.D x
    theorem gate_of_twoadic_ratio (h : TwoadicRatio) : R1D.Gate
    ```
16. The climb (rA10a_climb.lean, `R10A.gate_of_climb`; kernel receipt for 8 ≤ K < 200 in
    `R10A.happy_first_two`, exact arithmetic below 3 ^ 16; its converse is the open item 21):
    ```lean
    def Climb : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K))
    theorem gate_of_climb (h : Climb) : R1D.Gate
    ```

C. FALSE (refuted by a counterexample theorem; the implication to the gate is vacuous, so the
   hypothesis is no sufficient condition of the lane).

17. The candidate linear 2-adic law (r8a_twoadic.lean, `R8A.TwoadicLaw`; it held on every quiet
    number below 3 ^ 22): FALSE, smallest counterexample x = 711 830 699 769 856 =
    10110100101100110101001000110011₃, quiet, with 32 ternary digits and the 2-adic valuation 35.
    Removed from `sufficient_conditions` in round r14c.
    ```lean
    def TwoadicLaw : Prop := ∀ x, quiet x → 1 ≤ x → v2 x ≤ R4A.D x + 2
    theorem gate_of_twoadic_law (h : TwoadicLaw) : R1D.Gate
    theorem twoadic_counterexample :
        R8A.quiet 711830699769856 ∧ 1 ≤ 711830699769856 ∧ R8A.v2 711830699769856 = 35 ∧
          R4A.D 711830699769856 = 32
    theorem twoadic_law_refuted : ¬ R8A.TwoadicLaw
    ```
18. The kill bound from K = 1 (r4a_kill.lean, `R4A.KillBound`, `R4A.gate_of_kill_bound`): FALSE at
    K = 1 (and K = 4): 4 ^ 1 = 11₃ and 4 ^ 4 = 100111₃ are quiet (`R7C.kill_bound_refuted`).
    ```lean
    def KillBound : Prop := ∀ K, 1 ≤ K → ∃ p, p ≤ 3 * D K + 3 ∧ d p (4 ^ K) = 2
    theorem kill_bound_refuted : ¬ R4A.KillBound
    ```
19. The climb from K = 5: FALSE at K = 7 (4 ^ 7 = 2111102111₃ owns no Happy cell,
    `R10A.no_happy_seven`; 4 ^ 5 and 4 ^ 6 own one, in column 2 only):
    ```lean
    theorem climb_from_five_refuted :
        ¬ (∀ K, 5 ≤ K → ∃ p, 3 ≤ p ∧ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K)))
    ```
20. The two faces from v = 0 resp. v = 1: FALSE (4 ^ 0 = 1 and 4 ^ 4 = 256 are quiet):
    ```lean
    theorem face_zero_from_zero_refuted : ¬ (∀ v, ¬ R1D.quiet (4 ^ (3 * v)))
    theorem face_one_from_one_refuted : ¬ (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v + 1)))
    ```

D. THE OPEN CONVERSE (it does not imply the gate).

21. `R10A.ClimbOfEven` is the implication from the even-exponent statement to the climb, that is, the
    converse of item 16: it is equivalent to `R1D.Gate → R10A.Climb`
    (`R14C.climb_of_even_iff_gate_imp_climb`) and to `R10A.Climb ↔ R1D.Gate`
    (`R14C.climb_of_even_iff_climb_iff_gate`); under the gate it gives the climb
    (`R12B.climb_of_even_is_converse`).  It does not imply the gate: a shadow K ≥ 5 is a shadow K ≥ 2187,
    which refutes the climb and the even statement together, so `R10A.ClimbOfEven ∨ R1D.Gate` is a
    theorem (`R14C.climb_of_even_or_gate`).  Not proved, not refuted (it holds for every K < 3 ^ 12
    and in the kernel for 8 ≤ K < 200).
    ```lean
    def ClimbOfEven : Prop := EvenLoud → Climb
    theorem climb_of_even_is_converse (hOpen : R10A.ClimbOfEven) (hG : R1D.Gate) : R10A.Climb
    theorem climb_of_even_iff_gate_imp_climb : R10A.ClimbOfEven ↔ (R1D.Gate → R10A.Climb)
    theorem climb_of_even_or_gate : R10A.ClimbOfEven ∨ R1D.Gate
    ```
-/

end R9A

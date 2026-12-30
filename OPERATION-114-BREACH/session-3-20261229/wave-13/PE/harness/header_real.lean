-- Operation 114, seat PE (Division E — Worldtrace witness law): GST-only WORLDTRACE WITNESS LAWS.
-- Repository mathematics only: the monolith (ErdosTernary2.lean), GSTTowerFire, GSTWorldtraceArithmetic
-- (wt_rebase, pair_read_fire_general, pair_residue_mod27, digit3_row_two_of_residue, wt_row_eight_read,
-- one_add_pow_three_term), GSTWorldtraceMahlerRelativePrecision (the witness and its factor/baseline),
-- GSTTailFOneLane (the tail-lane fire laws), GSTClimbInfiniteFamily (the kill chain) and the
-- kernel-checked law module S5WorldtraceTailLaw (the exact dust tail).  Every theorem below is a
-- composition of repository theorems (ingredient line numbers in operation-114/reports/PE.md).
-- Tactics: exact, intro, rw, refine, induction, rcases/obtain, simp only (core rewriting lemmas),
-- omega, decide on closed numerals.
-- No sorry / admit / axiom / native_decide / set_option.
-- The composition proofs were checked at 0 errors in core Lean 4.33.0-rc2 with the harness
-- operation-114/wave-13/PE/harness/PEDivisionEWorldtraceLaw.harness.lean (verbatim definitions + the
-- ingredient statements as stand-ins); this file itself needs the repository's Mathlib build (CI lane).
import ErdosTernary2
import GSTTowerFire
import GSTWorldtraceArithmetic
import GSTWorldtraceMahlerRelativePrecision
import GSTClimbInfiniteFamily
import GSTTailFOneLane
import S5WorldtraceTailLaw

open GSTCanonicalSevenAxisBridge (digit3)
open GSTFourPowerDirectResidue (digit3_eq_of_mod_next)
open GSTClimbInfiniteFamily (no22_of_digit_two)


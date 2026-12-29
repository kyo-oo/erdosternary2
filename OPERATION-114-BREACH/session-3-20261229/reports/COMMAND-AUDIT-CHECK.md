# COMMAND NOTE — VERIFICATION OF THE SEAT I-00 AUDIT

Seat I-00 recomputed the corpus's load-bearing constants with fresh code. Command then re-checked its mismatch
claims independently (`scripts/spotcheck_audit.py`, output `operation-114/spotcheck-audit-output.txt`).

## Confirmed by Command

| # | Corpus claim | Finding | Command's evidence |
|---|---|---|---|
| 1 | Pinned general form of Theorem II: `d_{2(s+v)+2} = (L_{s+2v+1} + 2) mod 3` for all v ≥ 0 | **FALSE for v ≥ 1.** Only the v = 0 case holds. | v=0: 360/360 hold. v=1: 237/360 fail. v=2: 245/360 fail. The correct statement is the two-term-zone formula: digits are those of `c + 3^(s+1)·Q` with `Q = c²/(2·4^a)`; the "+2" is the digit of Q at position 0 only. |
| 2 | Threshold law "clean shift ⟺ j ≥ M+1" for any 3-free core with quiet face | **FALSE for quiet cores.** | c = 28: 28³ is quiet, span M = 9, yet (28·(3^5+1))³ is quiet with j = 5 < 10. Holds for the non-quiet (falsifier) cores. Needs the hypothesis "core non-quiet". |
| — | Boundary of the σ = 1 face | The quiet exception is v = 1 (K = 4); K = 13 is killed at column 10. The corpus's form (v ≥ 2, v ≠ 4 handled by the numeral kill) is correct. (Command's seat brief stated this wrongly; the auditor caught it.) | `certificate.lean` hypotheses match the faces exactly; recompiled, standard axioms. |

Not re-checked by Command (auditor's report stands as the auditor's finding): the tree-count inconsistency
between the briefs (|R_P| = 2^(P−1)) and report V61 (3·2^(P−1)); both counts are right under different
unstated definitions, and V61's face figure fits neither.

## Refuted by Command

| Audit item | Auditor's claim | Command's recomputation |
|---|---|---|
| G2 — "the original Fibonacci adjacency law is false; true values are 1, 1, 2, 4, 8, 16, …" | Not reproduced. | With the corpus's own definition nb(m) := #{e mod 3^m : 4^e and 4^(e+1) both quiet mod 3^(m+1)}, the values for m = 0..9 are 1, 1, 2, 3, 5, 8, 13, 21, 34, 55 = F_{m+1}. **The law holds.** The auditor's powers of two equal the count of single quiet classes, 2^(m−1), a different quantity. |

## Matched (auditor, fresh code)

u* mod 3^20, u*⁻¹ mod 3^60, the 60-digit string, exp₃(3u*) = 4; LTE v₃(4^n − 1) = 1 + v₃(n) to n = 200000 and the
order of 4 mod 3^(t+1) = 3^t to t = 20; odometer law (797,160 assertions); string bijection; cube-tree sizes
|S_ε,t| = 3·2^(t−2); |R_P| = 2^(P−1) to P = 18 (also kernel-verified in `residue_kills.lean` to depth 10);
4^m quiet ⟺ m ∈ {0,1,4} to m = 300001; first2 records 27/28/36; all falsifier constants and the four thresholds
for non-quiet cores; Theorems I and II on fresh charts; tiling iff (1055 cases, 0 violations);
TARGET ⟺ ABSORB-TERMINATE with six finite side checks (K = 6, 7, 9, 10, 12, 13).

## Consequence for the operation

- Do not build on the "all v" form of Theorem II or on the threshold law for quiet cores.
- The V-wave's adjacency law survives; the V-wave's report V01 should still be read for its definition, but the
  law is confirmed under the original definition.

## Session 3 addendum — Command re-checks of the round 1–3 discovery seats
- F02 (T3, T11): direct enumeration (`scripts/spotcheck_f02.py`) over all 4 096 quiet Y < 3^12 gives 377, 233, 0, 144 for
  4Y + c quiet, c = 0..3, and N₁…N₆(20) = 17711, 1, 513, 991, 31, 1 over all 2^20 words. Both match the report exactly.
- B01 (Theorem S): kernel-verified port `lean-tree/separation.lean` (13 theorems, exit 0, axioms propext and Quot.sound
  only); independent check 12 528 pairs of admissible scales for K ≤ 300000, 0 violations, minimum gap 2.
- D02 (champions): `scripts/spotcheck_d02.py` recomputes D(7) = 14, D(679) = 19, D(4111) = 22, D(5215) = 27, D(2729236) = 33,
  D(3495775) = 45, D(94385925) = 48 and n_t for t = 1..16 = 1, 3, 4, then 7 up to t = 14, 21, 63. All match.
- B02 (A, B, H, J): doubling criterion 0 mismatches below 3^10; 4^K quiet iff (4^K−1)/3 quiet for K < 25 (0 mismatches);
  ordered sumset count below 3^8: no integer has zero representations, exactly 256 have a unique one and all are 2T;
  rotation x ↦ 3x mod (3^L−1) preserves quietness for L = 2..8 (0 mismatches). All match the report.
- I04 (audit of the corpus's PROVED claims): its verdicts are consistent with the earlier I-00 audit (threshold law needs a
  non-quiet core); the corpus-internal items (F0/F1 classes, certificates) were not re-derived by Command.
- C01 (Theorem S, quiet squares): direct enumeration of all quiet Y < 3^14 gives exactly 15 with a quiet square, namely
  0 and 3^0 … 3^13. Matches the report (17 below 3^16).

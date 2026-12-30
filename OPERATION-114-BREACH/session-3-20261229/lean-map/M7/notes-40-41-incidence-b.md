# notes 40 (part 2) / 41 — GSTPrefixOnePhaseIncidenceControl.lean lines 561-774, GSTPrefixOneSpacetimeIncidenceControl.lean (606, UNRESOLVED: imports the PhaseIncidence file which imports GSTCanonicalEnergyControl (FAIL); namespace GSTSpacetimeV2; set_options 1e6/1e7)
## 40 PhaseIncidenceControl (continued)
- theorem gpt56_prefix_one_exact_gate_horizontal_phase_crossing (s n) (hs) (hn) (hchild : GSTNavigationWitness (gpt56PhaseT s n)) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : ∃ q, GPT56NullChord s n q ∨ (GPT56PlusChord s n q ∧ (orbit A).parentOffset = (orbit A1).parentOffset + gpt56PhaseA1 s)   (CANONICAL EXACT-GATE DICHOTOMY with cross-subspace offset shift in the GST+ alternative)
- theorem gpt56_prefix_one_zero_phase_forces_next_escape (…) : ∃ q, (NullChord ∨ PlusChord) ∧ ((orbit q).parentOffset % 3 = 0 → (seed ∈ {1,2}) ∧ (orbit (q+1)).parentSeed = 3 ∧ ((orbit (q+1)).parentOffset + gpt56PhaseA s * ((orbit (q+1)).childTail % 3)) % 3 ≠ 2)   (zero phase of parent offset is a restrictive bad-language event; next parent digit forced to escape two)
- 15 #check + 15 #print axioms (L745-774).
## 41 GSTSpacetimeIncidenceControl (imports GSTPrefixOnePhaseIncidenceControl, GSTResidueSpacetimeScratch)
Purpose: physical GST V2 spacetime rectangle — horizontal coordinate = genuine binary generation r, vertical = genuine ternary position p; no same-index child/parent identification; local x2/base3 conservation summed over an arbitrary rectangle (uniform in both depths, no terminal/finite-support hypothesis); refined by the physical signed kernel into a 2-d event divergence; canonical full-energy embedding (four literal columns of one perfect-power binary spacetime).
- def binaryBoundaryWord (a : Nat → Nat → Nat) : Nat → Nat → Nat | 0, _ => 0 | L+1, p => 2 * binaryBoundaryWord a L p + a L p
- def ternaryBoundaryWord (d : Nat → Nat → Nat) (r : Nat) : Nat → Nat | 0 => 0 | K+1 => ternaryBoundaryWord d r K + 3^K * d r K
- def RectangleCells (a d : Nat → Nat → Nat) (L K : Nat) : Prop := ∀ r p, r < L → p < K → a r p + 2 * d r p = d (r+1) p + 3 * a r (p+1)
- theorem rectangle_row_exact (a d) (L p : Nat) (hcell : ∀ r, r < L → …) : 2^L * d 0 p + binaryBoundaryWord a L p = d L p + 3 * binaryBoundaryWord a L (p+1)
- theorem rectangle_cancellation_exact (a d) (L K : Nat) (hgrid : RectangleCells a d L K) : binaryBoundaryWord a L 0 + 2^L * ternaryBoundaryWord d 0 K = ternaryBoundaryWord d L K + 3^K * binaryBoundaryWord a L K   (FULL TWO-DIMENSIONAL CANCELLATION; only four physical boundaries remain)
- theorem physical_binary_quotient_succ (R r p : Nat) : (2^(r+1) * R) / 3^p = GSTPhysicalKernel.binaryColumnCarry R p r + 2 * ((2^r * R) / 3^p)
- theorem physical_ternary_quotient_succ (X p : Nat) : X / 3^p = (X / 3^p) % 3 + 3 * (X / 3^(p+1))
- theorem physical_cell_exact (R r p : Nat) : binaryColumnCarry R p r + 2 * binaryColumnDigit R p r = binaryColumnDigit R p (r+1) + 3 * binaryColumnCarry R (p+1) r
- theorem physical_rectangle_cells (R L K : Nat) : RectangleCells (binaryColumnCarry …) (binaryColumnDigit …) L K
- theorem physical_ternary_boundary_exact (R r K : Nat) : ternaryBoundaryWord (binaryColumnDigit …) r K = (2^r * R) % 3^K
- theorem physical_binary_boundary_exact (R L p : Nat) : binaryBoundaryWord (binaryColumnCarry …) L p = (2^L * (R % 3^p)) / 3^p
- theorem physical_rectangle_exact (R L K : Nat) : 2^L * (R % 3^K) = (2^L * R) % 3^K + 3^K * ((2^L * (R % 3^K)) / 3^K)   (mass rectangle; retains the top wide-carry boundary)
- theorem physical_signed_rectangle_incidence_exact (R L K : Nat) : Σ_{p<K} Σ_{r<L} signedKernelTwice (carry r) (digit r) = 14 * (Σ_p I₂(d_L) - Σ_p I₂(d_0)) + 7 * Σ_p Σ_r I₂(d_r) * I₂(d_{r+1})   (SIGNED GST V2 SPACETIME DIVERGENCE; last double sum = exact interior x2 SURVIVE incidence charge)
- theorem physical_incidence_exists_of_positive (R L K : Nat) (hpos : 0 < Σ_p Σ_r I₂(d_r) * I₂(d_{r+1})) : ∃ p, p < K ∧ ∃ r, r < L ∧ binaryColumnDigit R p r = 2 ∧ binaryColumnDigit R p (r+1) = 2
- theorem seeded_u_jump_flux_exact (D X K : Nat) : Σ_{j<K} 3^j * gstHandwrittenUJumpS (gstAffineCarryS D X j) (gstDigitS X j) = 3^K * gstHandwrittenUChargeS (gstAffineCarryS D X K) - gstHandwrittenUChargeS D - 24 * (X % 3^K)   (all-depth vertical flux of the handwritten U potential)
- def canonicalFullEnergy (s n : Nat) : Nat := 4^(3^(s+1) * n);  def canonicalBinaryWidth (s : Nat) : Nat := 2 * 3^s;  def canonicalChildTail (s n : Nat) : Nat := gstNavigationConstant (s+1) n;  def canonicalParentTail (s n : Nat) : Nat := c s / 3 + 4^(3^s) * canonicalChildTail s n
- theorem physical_column_tail_digit_exact (R r t q P Q : Nat) (hP : P < 3^t) (hdecomp : 2^r * R = P + 3^t * Q) : binaryColumnDigit R (t+q) r = gstDigit Q q
- theorem canonical_full_energy_decomposition (s n : Nat) : canonicalFullEnergy s n = 1 + 3^(s+2) * canonicalChildTail s n
- theorem canonical_phase_multiplier_decomposition (s : Nat) (hs : 1 ≤ s) : 4^(3^s) = 1 + 3^(s+1) + 3^(s+2) * (c s / 3)
- theorem canonical_full_energy_four_column_decompositions (s n : Nat) (hs : 1 ≤ s) : (2^0 * E = 1 + 3^(s+2) * T) ∧ (2^2 * E = 4 + 3^(s+2) * (4*T)) ∧ (2^L * E = (1 + 3^(s+1)) + 3^(s+2) * X) ∧ (2^(L+2) * E = (4 + 3^(s+1)) + 3^(s+2) * (1 + 4*X))
- theorem canonical_full_energy_four_column_digits (s n q : Nat) (hs : 1 ≤ s) : binaryColumnDigit E (s+2+q) 0 = gstDigit T q ∧ … 2 = gstDigit (4*T) q ∧ … L = gstDigit X q ∧ … (L+2) = gstDigit (1+4*X) q   (child Happy pair and phase-one parent pair = stride-two boundary columns (0,2) and (L,L+2) of the same grid)
- theorem canonical_full_energy_boundary_events (s n : Nat) (hs : 1 ≤ s) (hchild : GSTNavigationWitness (canonicalChildTail s n)) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : (∃ q, digit E (s+2+q) 0 = 2 ∧ digit E (s+2+q) 2 = 2) ∧ (∀ q, ¬ (digit E (s+2+q) L = 2 ∧ digit E (s+2+q) (L+2) = 2))   (child stride-two incidence exists, parent incidence excluded on the right boundary of the same grid)
BATCH (b) COMPLETE: 19 files read in full (3,525 lines). ALL 42 FILES READ IN FULL.

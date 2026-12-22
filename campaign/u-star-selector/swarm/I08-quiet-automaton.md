# I08 — QUIET-PASS AUTOMATON MONOID (frame: quiet-pass automaton; Wave I ideator)
Repo /home/z/erdosternary2 @5dba1ba. [PAID] banked Lean; [NEW-minor] proof = finite table + CarryWordScratch
toolkit; [PY] Python-verified: division law, D₄ = 8 bijections, interface, mirror, strip closed form,
bottom-third, quiet m<200 = {0,1,4}, no adjacent quiet pair but (0,1), no quiet triple.

## THE IDEA
Bridge B's division pass IS a finite transducer. Reading a quiet word roof-down, the division cell
(remainder a∈Z/4, digit d, emit ⌊(3a+d)/4⌋, next (3a+d) mod 4) has state at column p equal to the DESCENT
⌊X/3^p⌋ mod 4; and by ⌊4X/3^p⌋ = 4⌊X/3^p⌋ + carry4(X,p), the successor power's division state at p is the
current power's ×4-carry at p. So Bridge-B remainders, R10's transducer states and the horizontal strip
carries are ONE object Z/4 (states = carry residues, literally). The transition monoid is the dihedral group
D₄: δ_d(a) = (d−a) mod 4 are reflections, δ₀δ₁ = τ₊₁, 8 elements, all bijections [PY] — every pass is
state-reversible; the boundary condition (final state 0) is divisibility by 4 (alternating trit sum ≡ 0
mod 4). Live states {0,1}; death 1 --0--> 3; from 3 every quiet input emits 2. The accepting language is the
FREE MONOID {0,11}* (Bridge-B tiles; even 1-runs; pumping length 2). The ×4 map is the inverse MIRROR
automaton (LSB-up, carry states Z/4): on quiet input its quiet-acceptance is exactly the no-adjacent-1s
language, and it maps each isolated 1 to an 11-pair one position up — division and mirror are inverse
transducers between {0,11}* and no-11, tile for tile; ×4/÷4 on carry words = append/delete one base-4
digit (carryWord_eq_stripQuotient + stripQuotient_succ_div4). INTERFERENCE: an eternal shadow is a power
word quiet at every scale; the least shadow m₀ (≥ 8, since 5,6,7 are paid non-shadows) must be REJECTED
by the division automaton (else 4^{m₀−1} is a smaller shadow): its run's first exit from {0,1} is into
state 3 at the first odd-run termination p*, and the first 2 of 4^{m₀−1} is emitted at p*−2 (exact
localization). Meanwhile the ×4 dynamics at each column p is a pure cycle (period 3^{p−1}, LTE) whose
state stream is the base-4 digit stream of ONE Nat W_p = r(4^{3^{p−1}}−1)/3^p, r = 4^m mod 3^p [PY] — so
the death at p* recurs at every exponent m₀ + k·3^{p*+1}: a pumped family, eventually-zero input riding a
periodic cycle. PUMPING LEMMA: {0,11}* ∩ no-11 = {0}* — a quiet word accepted by BOTH readings is
all-zero — but every power word ends in trit 1 (4^m ≡ 1 mod 3), so no power configuration closes the
×4-cycle except the paid pair (4^0, 4^1) where divisibility terminates the descent; assembled corollary:
NO three consecutive powers are all quiet [NEW-minor]. Full rejection = the same pumping on the
stabilized coherence automaton (division × mirror × 128-class origin pin): a FINITE object whose only
eventually-zero accepting paths are the paid ones.

## WHY IT KILLS
1. Least shadow m₀ ≥ 5 exists ⇒ m₀ ≥ 8 (5,6,7 paid non-shadows) ⇒ by minimality ¬EternallyShadowed(m₀−1)
   ⇒ (S5 + window iff) ¬passAccepted(4^{m₀}) ⇒ first death state 3 at p*, all states above p* live,
   first 2 of 4^{m₀−1} at p*−2 [NEW-minor assembly: S1,S2,S5,S12].
2. Pumping prototype [NEW-minor, pure assembly]: quiet + passAccepted + no-adjacent-1s ⇒ word = 0 (S8a);
   applied to a middle power of a quiet triple ⇒ 4^k = 0, absurd. No three consecutive quiet powers.
3. The ×4-cycle closes the rejection into a finite object: at column p the tower states are the periodic
   base-4 stream of W_p (closed form S13); the death at p* pumps to the family m₀ + k·3^{p*+1}, whose
   windows at scales ≤ p*+1 repeat the shadow's quiet windows, while each member's run dies at the same p*.
4. Density law (new sharp constant, sibling of gst_no22_nine_power_boundS): a pass-quiet carry word has
   base-4 digits ≤ 1 ⇒ 3W ≤ 4^N − 1 (extremal = all-ones word, mirror of the 21-tiling). Over one full
   ×4-period: 3r ≤ 3^p, i.e. any fully pass-quiet cycle at scale p pins the residue to the BOTTOM THIRD
   r = 4^m mod 3^p ≤ 3^{p−1} [PY]. Applied at every scale, the pumped families are squeezed into a
   measure-zero intersection with the survivor classes and the 128-class pin.
5. The coherence automaton T* (origin trits → division×mirror updates via 4^{3^k·τ} multiplication;
   forbidden-trit law gives ≤ 2 live children per good-carry cut) is finite; the banked wall (shadow ⇒ m >
   3^997) forces every shadow's origin path through the stabilized zone, where the zero-tail check is a
   finite walk in T*. Only paid cycles survive ⇒ no shadow ≥ 5 ⇒ crown_of_shadow_set closes the comparator.

## NEW LEAN STATEMENTS (skeleton `I08QuietPass.lean`, statements only)
```lean
import GSTCanonicalSevenAxisBridge      -- digit3 carry4 outDigit nextCarry canonical_cell_exact
import GSTFinalPurePowerResidueTransplant -- stripQuotient, carryWord_eq_stripQuotient
import GSTShadowExhibited               -- EternallyShadowed, crown_of_shadow_set
namespace I08QuietPass
def passState (X p : Nat) : Nat := (X / 3^p) % 4
def passStep (a d : Nat) : Nat := (3*a + d) % 4
def passEmit (a d : Nat) : Nat := (3*a + d) / 4
def Quiet (X : Nat) : Prop := ∀ p, digit3 X p ≤ 1
def passAccepted (X : Nat) : Prop := ∀ p, passState X p ≤ 1
def NoAdjOnes (X : Nat) : Prop := ∀ p, ¬ (digit3 X p = 1 ∧ digit3 X (p+1) = 1)
def onesRunDown (X : Nat) : Nat → Nat | 0 => if digit3 X 0 = 1 then 1 else 0
  | j+1 => if digit3 X (j+1) = 1 then onesRunDown X j + 1 else 0
-- S1 vertical cell: the descent lattice IS the automaton [NEW-minor, PAID toolkit]
theorem pass_state_step (X p : Nat) :
    passState X p = passStep (passState X (p+1)) (digit3 X p)
-- S2 the run emits exactly the quotient word (Bridge B cell law) [NEW-minor]
theorem pass_emit_quotient (X p : Nat) (h4 : X % 4 = 0) :
    passEmit (passState X (p+1)) (digit3 X p) = digit3 (X / 4) p
-- S3 dihedral monoid D4: reflections, involutions, translation [NEW-minor, decide]
theorem pass_delta_dihedral (a : Nat) :
    passStep a 0 = (4 - a % 4) % 4 ∧ passStep (passStep a 0) 0 = a ∧
    passStep (passStep a 1) 1 = a ∧ passStep (passStep a 0) 1 = (a + 1) % 4
-- S4 acceptance = even 1-runs = 0/11 tiling (free monoid) [NEW-minor; Bridge B banked]
theorem pass_accept_iff_even_runs (X : Nat) (hQ : Quiet X) (h4 : X % 4 = 0) :
    passAccepted X ↔ ∀ j, digit3 X j = 1 ∧ digit3 X (j+1) ≠ 1 → 2 ∣ onesRunDown X j
-- S5 Bridge B as automaton acceptance [NEW-minor formalization of PAID paper law]
theorem pass_accept_iff_quiet_quotient (X : Nat) (hQ : Quiet X) (h4 : X % 4 = 0) :
    passAccepted X ↔ Quiet (X / 4)
-- S6 INTERFACE: successor's division state = current power's carry (states = carry residues)
theorem pass_state_successor_carry (X p : Nat) : passState (4 * X) p = carry4 X p
-- S7 mirror: ×4 on a quiet word is quiet iff no adjacent 1s [NEW-minor]
theorem mirror_quiet_iff_no_adjacent (X : Nat) (hQ : Quiet X) :
    Quiet (4 * X) ↔ NoAdjOnes X
-- S8 PUMPING LEMMA (prototype): both readings accept only the zero word; no quiet triple
theorem quiet_pass_intersection_zero (X : Nat) (hQ : Quiet X) (hA : passAccepted X)
    (hN : NoAdjOnes X) : X = 0
theorem no_three_consecutive_quiet :
    ¬ ∃ k, 1 ≤ k ∧ Quiet (4^(k-1)) ∧ Quiet (4^k) ∧ Quiet (4^(k+1))
-- S9 REJECTION (pumping target): no eventually-zero input cycle except paid points
theorem quiet_pass_no_eventually_zero_cycle : ∀ m, 2 ≤ m → ¬ passAccepted (4^m)
-- S10 density law + bottom third (sibling of gst_no22_nine_power_boundS; extremal all-ones)
theorem quiet_carry_word_density (W N : Nat) (hW : W < 4^N)
    (h : ∀ j, j < N → (W / 4^j) % 4 ≤ 1) : 3 * W ≤ 4^N - 1
theorem quiet_tower_bottom_third (m p : Nat) (hp : 1 ≤ p)
    (hT : ∀ j, j < 3^(p-1) → passState (4^(m+1+j)) p ≤ 1) :
    (4^m) % 3^p ≤ 3^(p-1)
-- S12 localization: the least shadow's first death is state 3, all states above it live
theorem least_shadow_first_death (m : Nat) (hm : 5 ≤ m)
    (hE : EternallyShadowed m) (hmin : ∀ k, 5 ≤ k → k < m → ¬ EternallyShadowed k) :
    ∃ p, passState (4^m) p = 3 ∧ ∀ q, p < q → passState (4^m) q ≤ 1
-- S13 closed form of the period carry word (via pow4_three_power_lte_exact) [NEW-minor]
theorem strip_period_closed (r p : Nat) (hp : 1 ≤ p) (hr : r % 3 ≠ 0) :
    stripQuotient r (3^p) (3^(p-1)) = r * (4^(3^(p-1)) - 1) / 3^p
end I08QuietPass
```

## BANKED LAWS USED
- Bridge B (ASTRA_HFTAIL_BYPASS_PLAN.md §2): division cell, 0/11 tiling, even-run iff — S2/S4/S5.
- carryWord_eq_stripQuotient (GSTCanonicalBoundaryRigidity.lean:29) + stripQuotient_succ_div4
  (GSTFinalPurePowerResidueTransplant.lean:72): carry stream = one base-4 Nat; ÷4 Lyapunov rank (R08 §8.2).
- gst_strip_quotient_succS / gst_strip_carry_is_information_digitS (CarryWordScratch.lean:38/:114): ×4 =
  append, ÷4 = delete on carry words — S6/S13 toolkit.
- gst_no22_nine_power_boundS (BadLanguageMagnitudeScratch.lean:103): sharp density template — S10
  replicates it for base-4 {0,1} carry words.
- gst_canonical_bad_forbids_cut_shiftS + cut laws (CanonicalOriginCutIntersectionScratch.lean:117,:16,:60):
  origin-side forbidden trit — the ≤2-branching of the coherence automaton T*.
- canonical_cell_exact / carry4_forward_exact / digit3_mul_four_exact
  (GSTCanonicalSevenAxisBridge.lean:85/:52/:67): the 12-cell lattice = the two mirror automata.
- gst_canonical_state_from_origin_prefixS (CanonicalCausalityScratch.lean:57): state determinism.
- EternallyShadowed, crown_of_shadow_set, eternally_shadowed_iff_bounded_window, 128-class pin + element
  law (GSTShadowExhibited.lean:195–223 + BRIEF): S12, the finite-table frame. pow4_three_power_lte_exact
  (GSTCanonicalTailLTE.lean:16): period/closed form S13. Handoff §4 microgate ×2 tiling (0 / 21·0 ↦ 10·1)
  + finalMicroDigit_eq_outDigit (GST2DMixedEmergence.lean:67): ×4 cell = two ×2 layers — halves T*'s
  state space. Seam Law 6 STABILIZATION: T* finite above the wall.

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows: the pumping is whole-word (free-monoid intersection), not a window replay; the
   death at p* recurs on the ×4-cycle at every scale. K_J has 2s (not quiet) — it never enters the
   quiet-pair coherence language.
2. Copied-roof cut from the guard: no cut, no copy — the automaton reads the actual word of the actual
   power roof-down; the descent state ⌊4^m/3^p⌋ mod 4 is authentic (R08's descent coordinate).
3. Signed/centered exponent or quotient: only literal 4^m, 4^{m±1}; no 3-adic inversion appears.
4. Bounded lift tables: the mirror check runs to the true roof, and roofs grow; the 2-trap (mirror state 2,
   input 1, output 0) — the deep-lift engine — is exactly what the paired reading forbids. Caveat: (ii).
5. Classification alone: classification (automaton theory) but the kills are rejections (S8 no-triple, S9 no-cycle, S10 squeeze) produced by paired pumping, not survivor counting.
6. Conclusion renamed: S9 is strictly weaker than the conjecture (no adjacent quiet pair ≠ no quiet power); the full rejection (T* zero-tail) is separate, stated, not assumed.
7. Dust/no-Cantorian wrappers: none — every object is literal digit/carry arithmetic on 4^m.

## WHAT REMAINS
(i) Prove S1–S8, S10a, S12, S13 by assembly (CarryWordScratch toolkit: div/mod + decide on the 4×3 cell tables; all [PY]-verified). S8b is 5 lines from S5+S7+S8a.
(ii) Build T*: product of division (4 states), mirror (4 states) and the 128 survivor classes mod
    2187; origin-trit transitions by 4^{3^k·τ} window multiplication; ×2 microgate split halves the space.
(iii) THE FINITE CHECK: enumerate T*'s zero-tail walks from each pinned class — each dies at bounded
    depth or cycles; kill each cycle by the paired-reading intersection (S8a) + bottom-third squeeze
    (S10b) at its period. One Lean def + finiteness lemma (Law 6); bounded, decidable, auditable.
(iv) Assemble: (iii) + S9 + S12 + banked wall (shadow ⇒ m > 3^997) + crown_of_shadow_set ⇒ comparator. If
    (iii) finds a surviving cycle family, the route dies honestly; report the family as the witness.

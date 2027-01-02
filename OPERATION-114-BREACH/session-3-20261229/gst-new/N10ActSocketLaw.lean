import ErdosTernary2
import GSTHypothesisKill
import GSTTheActConstruction
import MY28CardinalWorldsLaw
import SZ1ResidualFaceLaw

/-!
Operation 114, seat N10 (wave 20): THE ACT, THE SOCKET, THE TOWER AND THE CARDINAL WORLDS — Boss's moves 28, 29, 30
and the crown chain, in the repository's own vocabulary.
Repository mathematics only: the monolith `ErdosTernary2.lean` (`noTernaryTwo`, `hasTernaryTwo`, `d`, `c`, `gstDigit`,
the terminal identity `erdos_even_conjecture_iff_tailF`, the crown `erdos_ternary_2_universal_of_tailF`), Boss's root
files `GSTTheAct.lean` (the act), `GSTClimbInfiniteFamily.lean` (the Cantorian core, THE FINAL SOCKET, the never-firing
tower), `GSTDiagonalRead.lean` (the window-clean dust), `GSTTheActConstruction.lean` (the feedback read), the two slots of
`GSTWorldtraceMahlerRelativePrecision.lean` assembled in `GSTHypothesisKill.lean`, and the law files SZ1 (the target and
the three-way selector) and MY28 (the bridge residue law of the cardinal worlds).
THE TARGET IS NOT PROVED HERE: the act, the climb, tailF, residual termination and the two named slots stay open.
- §1 THE SOCKET: "no Cantorian exponent from eight on" is ONE object with the act, with tailF, with the target
  (`sz1Target`) and with its ledger form (`sz1NoCantorian`) — every stage an iff.
- §2 THE CROWN CHAIN, one theorem per arrow: the socket ⇒ the act ⇒ tailF ⇒ the crown; the act ⇒ the crown through the
  green odd half; the crown ⇒ the act; the climb ⇒ the act; the theory object ⇒ the act. The one arrow that is not
  paid is the entry: `MahlerSharp` and `WorldtraceScaledCompression` are hypotheses of the chain, not theorems of it.
- §3 THE TOWER: a never-firing tower is exactly a tower whose every sheet is Cantorian; no three-free core has one; the
  act implies it; it covers no single exponent (for core 1 it is paid by the exponent 3 alone).
- §4 THE CARDINAL WORLDS, Postulate I: MY28's residue law carried two levels deeper — eight classes `j ≡ … [162]` and
  sixteen classes `j ≡ … [486]` carry the signature; the open classes are exactly thirty-two residues modulo 486.
  Postulate II stays dead (MY28).
- §5 THE CASCADE SIGNATURE: `c j ≡ 7 [9]` for every `j ≥ 1` (the monolith's universal law), restated for `j ≤ 30`.
Tactics: exact, apply, refine, intro, by_cases, rcases, rw, omega, `by decide` on closed numerals (exponents ≤ 243).
No sorry / admit / axiom / native_decide / set_option.
-/

open GSTCanonicalSevenAxisBridge (digit3)
open GSTTheAct (the_act the_act_iff_hTailF the_act_of_full_erdos full_erdos_of_the_act
  the_act_iff_full_erdos climb_gives_the_act)
open GSTClimbInfiniteFamily (CantorianPower NeverFiringTower the_act_iff_no_cantorian
  hTailF_of_no_cantorian tower_dust_empty not_cantorian_three)
open GSTHypothesisKill (the_hypothesis_of_theory full_erdos_of_the_two_slots)
open GSTDiagonalRead (the_act_of_dust_empty hTailF_of_dust_empty, WindowCleanDust)
open GSTTheActConstruction (the_act_iff_feedback hTailF_of_feedback)

/-! ## §1 THE SOCKET — "no Cantorian exponent from eight on" is one object with the act, tailF and the target -/

/-- **THE FINAL SOCKET** (GSTClimbInfiniteFamily L457-463, verbatim): no Cantorian exponent from eight on ⇒ `hTailF`.
LABEL: RESTATEMENT of `hTailF_of_no_cantorian`. -/
theorem op114_n10_socket (h : ¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF :=
  hTailF_of_no_cantorian h

/-- **THE SOCKET IS AN IFF AT ITS FIRST STAGE**: "no Cantorian exponent from eight on" ⇔ the act. The hypothesis of
the socket is exactly its left side — no other hypothesis. LABEL: RESTATEMENT of `the_act_iff_no_cantorian`. -/
theorem op114_n10_socket_iff_act :
    (¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K) ↔ the_act :=
  Iff.symm the_act_iff_no_cantorian

/-- The socket's left side is the terminal input (T). LABEL: NEW (the collapse × the terminal identity). -/
theorem op114_n10_socket_iff_tailF :
    (¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K) ↔
      GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF :=
  Iff.trans (Iff.symm the_act_iff_no_cantorian) the_act_iff_hTailF

/-- The socket's left side is the target `sz1Target` (floor five: the exponents 5, 6, 7 are kernel-decided in SZ1).
LABEL: NEW (the collapse × SZ1 `sz1_target_iff_no_two_eight`). -/
theorem op114_n10_socket_iff_target :
    (¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K) ↔ sz1Target :=
  Iff.trans (Iff.symm the_act_iff_no_cantorian)
    (Iff.symm (sz1_target_iff_no_two_eight : sz1Target ↔ GSTTheAct.the_act))

/-- The socket's left side is the ledger form `sz1NoCantorian`. LABEL: NEW (× SZ1 `sz1_target_iff_not_cantorian`). -/
theorem op114_n10_socket_iff_sz1NoCantorian :
    (¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K) ↔ sz1NoCantorian :=
  Iff.trans op114_n10_socket_iff_target sz1_target_iff_not_cantorian

/-- **ONE OBJECT, SIX FACES**: socket ⇔ act ⇔ tailF ⇔ target ⇔ ledger form ⇔ the three-way selector.
LABEL: NEW (composition). -/
theorem op114_n10_socket_master :
    ((¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K) ↔ the_act) ∧
      (the_act ↔ GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) ∧
      (GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF ↔ sz1Target) ∧
      (sz1Target ↔ sz1NoCantorian) ∧ (sz1Target ↔ sz1Selector) :=
  ⟨op114_n10_socket_iff_act, the_act_iff_hTailF, sz1_tailF_iff_target,
    sz1_target_iff_not_cantorian, Iff.symm sz1_selector_iff_target⟩

/-- Boss's three-way selector (move 30) in the act's vocabulary. LABEL: NEW (× SZ1 `sz1_selector_iff_target`). -/
theorem op114_n10_selector_iff_act : sz1Selector ↔ the_act :=
  Iff.trans sz1_selector_iff_target (sz1_target_iff_no_two_eight : sz1Target ↔ GSTTheAct.the_act)

/-! ## §2 THE CROWN CHAIN — one theorem per arrow, from the socket to the crown -/

/-- Arrow: the socket's left side ⇒ the act. LABEL: RESTATEMENT of `the_act_iff_no_cantorian` (`.mpr`). -/
theorem op114_n10_act_of_no_cantorian (h : ¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K) : the_act :=
  the_act_iff_no_cantorian.mpr h

/-- Arrow: the act ⇒ no Cantorian exponent from eight on. LABEL: RESTATEMENT of `the_act_iff_no_cantorian` (`.mp`). -/
theorem op114_n10_no_cantorian_of_act (h : the_act) : ¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K :=
  the_act_iff_no_cantorian.mp h

/-- **Arrow: the act ⇒ tailF** — the terminal identity of the monolith (L18425), through Boss's `the_act_iff_hTailF`.
LABEL: RESTATEMENT of `GSTTheAct.the_act_iff_hTailF` = `erdos_even_conjecture_iff_tailF`. -/
theorem op114_n10_tailF_of_act (h : the_act) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF :=
  the_act_iff_hTailF.mp h

/-- Arrow: tailF ⇒ the act (the same identity, read from the other side). LABEL: RESTATEMENT. -/
theorem op114_n10_act_of_tailF (h : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) : the_act :=
  the_act_iff_hTailF.mpr h

/-- **Arrow: tailF ⇒ THE CROWN** — the live tailF crown of the monolith (L18344). LABEL: RESTATEMENT of
`erdos_ternary_2_universal_of_tailF`. -/
theorem op114_n10_crown_of_tailF (h : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) :
    ∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false :=
  erdos_ternary_2_universal_of_tailF h

/-- **Arrow: the act ⇒ the crown** — through the green odd half and the kernel-decided exponents 5, 6, 7.
LABEL: RESTATEMENT of `GSTTheAct.full_erdos_of_the_act`. -/
theorem op114_n10_crown_of_act (h : the_act) : ∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false :=
  full_erdos_of_the_act h

/-- Arrow: the crown ⇒ the act (the even exponents of the crown). LABEL: RESTATEMENT of `the_act_of_full_erdos`. -/
theorem op114_n10_act_of_crown (h : ∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false) : the_act :=
  the_act_of_full_erdos h

/-- The act and the crown are one object (the odd half is green). LABEL: RESTATEMENT of `the_act_iff_full_erdos`. -/
theorem op114_n10_act_iff_crown : the_act ↔ (∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false) :=
  the_act_iff_full_erdos

/-- **Arrow: the climb ⇒ the act** (the pair demand subsumes the digit). LABEL: RESTATEMENT of `climb_gives_the_act`. -/
theorem op114_n10_act_of_climb (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) : the_act :=
  climb_gives_the_act hClimb

/-- **Arrow: the theory object ⇒ the act** — GSTHypothesisKill's chain, as far as it is live: a theorem.
LABEL: RESTATEMENT of `GSTHypothesisKill.the_hypothesis_of_theory`. -/
theorem op114_n10_act_of_theory (T : GSTWorldtraceMahler.WorldtraceMahlerTheory) : the_act :=
  the_hypothesis_of_theory T

/-- **Arrow: the two slots ⇒ the crown.** LABEL: RESTATEMENT of `full_erdos_of_the_two_slots`. -/
theorem op114_n10_crown_of_two_slots (H : GSTWorldtraceMahler.MahlerSharp)
    (HC : GSTWorldtraceMahler.WorldtraceScaledCompression) :
    ∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false :=
  full_erdos_of_the_two_slots H HC

/-- **THE ENTRY OF THE CHAIN IS THE TWO SLOTS, NOTHING LESS**: the theory object is exactly the pair
`MahlerSharp ∧ WorldtraceScaledCompression`. LABEL: NEW. -/
theorem op114_n10_theory_iff_two_slots :
    GSTWorldtraceMahler.WorldtraceMahlerTheory ↔
      GSTWorldtraceMahler.MahlerSharp ∧ GSTWorldtraceMahler.WorldtraceScaledCompression :=
  ⟨fun T => ⟨T.mahler, T.compression⟩, fun H => ⟨H.1, H.2⟩⟩

/-- **THE CHAIN, ASSEMBLED FROM THE TWO SLOTS**: sockets's left side ∧ act ∧ tailF ∧ crown, from `MahlerSharp` and
`WorldtraceScaledCompression`. Every arrow after the entry is a theorem; the entry is a hypothesis. LABEL: NEW. -/
theorem op114_n10_crown_chain (H : GSTWorldtraceMahler.MahlerSharp)
    (HC : GSTWorldtraceMahler.WorldtraceScaledCompression) :
    (¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K) ∧ the_act ∧
      GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF ∧
      (∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false) := by
  have hA := op114_n10_act_of_theory ⟨H, HC⟩
  exact ⟨op114_n10_no_cantorian_of_act hA, hA, op114_n10_tailF_of_act hA, op114_n10_crown_of_act hA⟩

/-- **The first-stage socket of the diagonal read**: the window-clean dust empty ⇒ the act ⇒ tailF.
LABEL: RESTATEMENT of `GSTDiagonalRead.the_act_of_dust_empty` and `hTailF_of_dust_empty`. -/
theorem op114_n10_socket_of_dust (h : ∀ K : Nat, 8 ≤ K → ¬ WindowCleanDust K) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF :=
  hTailF_of_dust_empty h

/-- **The socket of the feedback read**: tree-escape ⇒ the act (an iff) ⇒ tailF.
LABEL: RESTATEMENT of `GSTTheActConstruction.the_act_iff_feedback`. -/
theorem op114_n10_act_iff_feedback :
    the_act ↔ ∀ K : Nat, 8 ≤ K → ∃ j : Nat,
      (digit3 (4^(K % 3^j)) (j + 1) + digit3 K j) % 3 = 2 :=
  the_act_iff_feedback

/-- **The socket of the feedback read, complete**: tree-escape ⇒ tailF.
LABEL: RESTATEMENT of `GSTTheActConstruction.hTailF_of_feedback`. -/
theorem op114_n10_socket_of_feedback (h : ∀ K : Nat, 8 ≤ K → ∃ j : Nat,
    (digit3 (4^(K % 3^j)) (j + 1) + digit3 K j) % 3 = 2) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF :=
  hTailF_of_feedback h

/-! ## §3 THE TOWER — "no three-free core has a never-firing tower" -/

/-- Rows `1 .. S` of the sheet `4^(3^S * core)` vanish: the sheet is `1 + 3^(S+1) * gstNavigationConstant S core`.
LABEL: NEW (monolith `gst_navigation_decomposition` L5220). -/
theorem op114_n10_sheet_row_vanish (S core q : Nat) (h1 : 1 ≤ q) (hS : q ≤ S) :
    digit3 (4^(3^S * core)) q = 0 := by
  have hq : 0 < 3^q := Nat.pow_pos (by decide)
  have hle : q ≤ S + 1 := by omega
  have h1q : 1 < 3^q := by
    have hpow : 3^q = 3 * 3^(q-1) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
      exact congrArg (fun n => 3^n) (by omega)
    rw [hpow]
    omega
  have hsplit : 3^(S+1) * gstNavigationConstant S core
      = 3^q * (3^(S+1-q) * gstNavigationConstant S core) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (3^q) (3^(S+1-q)), ← Nat.pow_sub_mul_pow 3 hle]
  have hd : 3 ∣ 3^(S+1-q) * gstNavigationConstant S core := by
    have hp : 3^(S+1-q) = 3 * 3^(S-q) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
      exact congrArg (fun n => 3^n) (by omega)
    rw [hp]
    exact Nat.dvd_trans (Nat.dvd_mul_right 3 (3^(S-q))) (Nat.dvd_mul_right _ _)
  unfold digit3
  rw [gst_navigation_decomposition _ _ (by omega : 1 ≤ S), hsplit, Nat.add_mul_div_left _ _ hq,
    Nat.div_eq_of_lt h1q, Nat.zero_add]
  exact Nat.mod_eq_zero_of_dvd hd

/-- **A NEVER-FIRING TOWER IS EXACTLY A TOWER OF CANTORIAN SHEETS**: `NeverFiringTower core` holds iff every sheet
`3^S * core` is a Cantorian exponent (rows `1..S` of the sheet vanish, so "no digit two from row `S+1` up" is
"no digit two from row 1 up"). LABEL: NEW. -/
theorem op114_n10_tower_iff_all_sheets (core : Nat) :
    NeverFiringTower core ↔ ∀ S, CantorianPower (3^S * core) := by
  constructor
  · intro h S p hp
    by_cases hS : S + 1 ≤ p
    · have hv := h S (p - (S + 1))
      rwa [Nat.add_comm, Nat.sub_add_cancel hS] at hv
    · rw [op114_n10_sheet_row_vanish S core p hp (by omega)]
      try exact (by decide : (0:Nat) ≠ 2)
  · intro h S p
    exact h S (S + 1 + p) (by omega)

/-- **NO THREE-FREE CORE HAS A NEVER-FIRING TOWER** — the exact live form (GSTClimbInfiniteFamily L1090-1091).
LABEL: RESTATEMENT of `tower_dust_empty`. -/
theorem op114_n10_tower_dust_empty (core : Nat) (hfree : ¬ 3 ∣ core) : ¬ NeverFiringTower core :=
  tower_dust_empty core hfree

/-- **WHAT THE TOWER SAYS ABOUT EXPONENTS**: for every three-free core SOME sheet of its tower is not Cantorian —
one sheet, not named, and nothing about the others. LABEL: NEW. -/
theorem op114_n10_tower_says (core : Nat) (hfree : ¬ 3 ∣ core) :
    ∃ S, ¬ CantorianPower (3^S * core) := by
  have h := op114_n10_tower_dust_empty core hfree
  rw [op114_n10_tower_iff_all_sheets] at h
  exact (Classical.not_forall.1 h).imp (fun _ hS => hS)

/-- **THE TOWER STATEMENT IS PAID BY NO SINGLE EXPONENT**: for the core `1` it is paid by the exponent `3` alone
(`3 = 3^1 * 1` is not Cantorian; `0` and `1` are). LABEL: NEW (`not_cantorian_three`). -/
theorem op114_n10_tower_one_paid_below_floor : ¬ NeverFiringTower 1 := by
  rw [op114_n10_tower_iff_all_sheets]
  intro h
  have h3 := h 1
  rw [Nat.pow_one, Nat.mul_one] at h3
  exact not_cantorian_three h3

/-- **THE ACT IMPLIES THE TOWER STATEMENT** (no three-free hypothesis, but the core must be nonzero: the zero core
is a never-firing tower, every sheet being `4^0 = 1`): sheet `S = 3` of a nonzero core is `27 * core`, from eight on.
LABEL: NEW. -/
theorem op114_n10_tower_dust_empty_of_act (hA : the_act) : ∀ core, 1 ≤ core → ¬ NeverFiringTower core := by
  intro core h1 h
  rw [op114_n10_tower_iff_all_sheets] at h
  have h27 : 8 ≤ 3^3 * core := by
    have hp : (3:Nat)^3 = 27 := by decide
    rw [hp]
    omega
  exact op114_n10_no_cantorian_of_act hA ⟨3^3 * core, h27, h 3⟩

/-! ## §4 THE CARDINAL WORLDS — Postulate I carried two levels deeper (MY28's residue law) -/

/-- The period of the 2-world inside the 3-world at depth six: `2^486 ≡ 1 [3^6]`, split as `243 * 2` so that
every exponent decided is at most 243. LABEL: NEW (ET L1009 pattern, split with `Nat.pow_mul`). -/
theorem op114_n10_two_pow_486_mod_729 : (2:Nat)^486 % 3^6 = 1 := by
  have h1 : (2:Nat)^(243 * 2) % 3^6 = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod, show (2:Nat)^243 % 3^6 = 728 from by decide]
    try decide
  rw [show (243 * 2 : Nat) = 486 from rfl] at h1
  exact h1

/-- One period beyond the limit: `2^(243 + s) ≡ 728 * (2^s % 3^6) [3^6]`. LABEL: NEW. -/
theorem op114_n10_two_pow_243_add (s : Nat) : (2:Nat)^(243 + s) % 3^6 = (728 * (2^s % 3^6)) % 3^6 := by
  rw [Nat.pow_add, Nat.mul_mod, show (2:Nat)^243 % 3^6 = 728 from by decide]

/-! ### Level 5: the eight classes `j ≡ 37, 61, 107, 109, 113, 125, 131, 133 [162]` (digit 4) -/

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 37 [162]`): the signature is digit 4 of `d j`.
theorem op114_n10_bridge_sig_j_mod162_37 (j : Nat) (hmod : j % 162 = 37) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 5 4
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 116 44
    ((op114_my28_two_pow_of_class j 162 39 (3^5) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 61 [162]`): the signature is digit 4 of `d j`.
theorem op114_n10_bridge_sig_j_mod162_61 (j : Nat) (hmod : j % 162 = 61) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 5 4
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 188 53
    ((op114_my28_two_pow_of_class j 162 63 (3^5) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 107 [162]`): the signature is digit 4 of `d j`.
theorem op114_n10_bridge_sig_j_mod162_107 (j : Nat) (hmod : j % 162 = 107) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 5 4
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 83 41
    ((op114_my28_two_pow_of_class j 162 109 (3^5) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 109 [162]`): the signature is digit 4 of `d j`.
theorem op114_n10_bridge_sig_j_mod162_109 (j : Nat) (hmod : j % 162 = 109) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 5 4
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 89 71
    ((op114_my28_two_pow_of_class j 162 111 (3^5) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 113 [162]`): the signature is digit 4 of `d j`.
theorem op114_n10_bridge_sig_j_mod162_113 (j : Nat) (hmod : j % 162 = 113) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 5 4
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 209 50
    ((op114_my28_two_pow_of_class j 162 115 (3^5) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 125 [162]`): the signature is digit 4 of `d j`.
theorem op114_n10_bridge_sig_j_mod162_125 (j : Nat) (hmod : j % 162 = 125) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 5 4
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 218 68
    ((op114_my28_two_pow_of_class j 162 127 (3^5) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 131 [162]`): the signature is digit 4 of `d j`.
theorem op114_n10_bridge_sig_j_mod162_131 (j : Nat) (hmod : j % 162 = 131) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 5 4
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 101 77
    ((op114_my28_two_pow_of_class j 162 133 (3^5) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 133 [162]`): the signature is digit 4 of `d j`.
theorem op114_n10_bridge_sig_j_mod162_133 (j : Nat) (hmod : j % 162 = 133) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 5 4
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 161 80
    ((op114_my28_two_pow_of_class j 162 135 (3^5) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

/-! ### Level 6: the sixteen classes `j ≡ 5, 7, 17, 59, 71, 145, 163, 187, 277, 323, 347, 377, 379, 401, 403, 415 [486]` (digit 5) -/

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 5 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_5 (j : Nat) (hmod : j % 486 = 5) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 128 131
    ((op114_my28_two_pow_of_class j 486 7 (3^6) (by omega) op114_n10_two_pow_486_mod_729 (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 7 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_7 (j : Nat) (hmod : j % 486 = 7) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 512 215
    ((op114_my28_two_pow_of_class j 486 9 (3^6) (by omega) op114_n10_two_pow_486_mod_729 (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 17 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_17 (j : Nat) (hmod : j % 486 = 17) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 137 149
    ((op114_my28_two_pow_of_class j 486 19 (3^6) (by omega) op114_n10_two_pow_486_mod_729 (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 59 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_59 (j : Nat) (hmod : j % 486 = 59) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 533 212
    ((op114_my28_two_pow_of_class j 486 61 (3^6) (by omega) op114_n10_two_pow_486_mod_729 (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 71 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_71 (j : Nat) (hmod : j % 486 = 71) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 542 230
    ((op114_my28_two_pow_of_class j 486 73 (3^6) (by omega) op114_n10_two_pow_486_mod_729 (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 145 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_145 (j : Nat) (hmod : j % 486 = 145) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 683 206
    ((op114_my28_two_pow_of_class j 486 147 (3^6) (by omega) op114_n10_two_pow_486_mod_729 (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 163 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_163 (j : Nat) (hmod : j % 486 = 163) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 494 152
    ((op114_my28_two_pow_of_class j 486 165 (3^6) (by omega) op114_n10_two_pow_486_mod_729 (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 187 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_187 (j : Nat) (hmod : j % 486 = 187) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 566 161
    ((op114_my28_two_pow_of_class j 486 189 (3^6) (by omega) op114_n10_two_pow_486_mod_729 (by rw [Nat.add_mod, hmod] <;> decide)).trans (by decide))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 277 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_277 (j : Nat) (hmod : j % 486 = 277) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 593 134
    (show (2:Nat)^(j+2) % 3^6 = 593 from
      ((op114_my28_two_pow_of_class j 486 279 (3^6) (by omega) op114_n10_two_pow_486_mod_729
        (by rw [Nat.add_mod, hmod] <;> decide)).trans (show (2:Nat)^279 % 3^6 = 593 from by
          rw [show (279:Nat) = 243 + 36 from by decide, op114_n10_two_pow_243_add]; try decide)))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 323 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_323 (j : Nat) (hmod : j % 486 = 323) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 245 122
    (show (2:Nat)^(j+2) % 3^6 = 245 from
      ((op114_my28_two_pow_of_class j 486 325 (3^6) (by omega) op114_n10_two_pow_486_mod_729
        (by rw [Nat.add_mod, hmod] <;> decide)).trans (show (2:Nat)^325 % 3^6 = 245 from by
          rw [show (325:Nat) = 243 + 82 from by decide, op114_n10_two_pow_243_add]; try decide)))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 347 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_347 (j : Nat) (hmod : j % 486 = 347) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 263 158
    (show (2:Nat)^(j+2) % 3^6 = 263 from
      ((op114_my28_two_pow_of_class j 486 349 (3^6) (by omega) op114_n10_two_pow_486_mod_729
        (by rw [Nat.add_mod, hmod] <;> decide)).trans (show (2:Nat)^349 % 3^6 = 263 from by
          rw [show (349:Nat) = 243 + 106 from by decide, op114_n10_two_pow_243_add]; try decide)))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 377 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_377 (j : Nat) (hmod : j % 486 = 377) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 650 203
    (show (2:Nat)^(j+2) % 3^6 = 650 from
      ((op114_my28_two_pow_of_class j 486 379 (3^6) (by omega) op114_n10_two_pow_486_mod_729
        (by rw [Nat.add_mod, hmod] <;> decide)).trans (show (2:Nat)^379 % 3^6 = 650 from by
          rw [show (379:Nat) = 243 + 136 from by decide, op114_n10_two_pow_243_add]; try decide)))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 379 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_379 (j : Nat) (hmod : j % 486 = 379) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 413 233
    (show (2:Nat)^(j+2) % 3^6 = 413 from
      ((op114_my28_two_pow_of_class j 486 381 (3^6) (by omega) op114_n10_two_pow_486_mod_729
        (by rw [Nat.add_mod, hmod] <;> decide)).trans (show (2:Nat)^381 % 3^6 = 413 from by
          rw [show (381:Nat) = 243 + 138 from by decide, op114_n10_two_pow_243_add]; try decide)))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 401 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_401 (j : Nat) (hmod : j % 486 = 401) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 668 239
    (show (2:Nat)^(j+2) % 3^6 = 668 from
      ((op114_my28_two_pow_of_class j 486 403 (3^6) (by omega) op114_n10_two_pow_486_mod_729
        (by rw [Nat.add_mod, hmod] <;> decide)).trans (show (2:Nat)^403 % 3^6 = 668 from by
          rw [show (403:Nat) = 243 + 160 from by decide, op114_n10_two_pow_243_add]; try decide)))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 403 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_403 (j : Nat) (hmod : j % 486 = 403) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 485 242
    (show (2:Nat)^(j+2) % 3^6 = 485 from
      ((op114_my28_two_pow_of_class j 486 405 (3^6) (by omega) op114_n10_two_pow_486_mod_729
        (by rw [Nat.add_mod, hmod] <;> decide)).trans (show (2:Nat)^405 % 3^6 = 485 from by
          rw [show (405:Nat) = 243 + 162 from by decide, op114_n10_two_pow_243_add]; try decide)))
    (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 415 [486]`): the signature is digit 5 of `d j`.
theorem op114_n10_bridge_sig_j_mod486_415 (j : Nat) (hmod : j % 486 = 415) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 6 5
    (by have h2 : (2:Nat)^5 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 5 ≤ j by omega); omega)
    (by decide) 35 125
    (show (2:Nat)^(j+2) % 3^6 = 35 from
      ((op114_my28_two_pow_of_class j 486 417 (3^6) (by omega) op114_n10_two_pow_486_mod_729
        (by rw [Nat.add_mod, hmod] <;> decide)).trans (show (2:Nat)^417 % 3^6 = 35 from by
          rw [show (417:Nat) = 243 + 174 from by decide, op114_n10_two_pow_243_add]; try decide)))
    (by decide) (by decide)



-- FRAGMENT_OPEN_HERE

/-! ## §5 THE CASCADE SIGNATURE `c j ≡ 7 [9]` — universal, restated for `j ≤ 30` -/

/-- The monolith's universal bridge signature of the cascade, for every `1 ≤ j ≤ 30`.
LABEL: RESTATEMENT of `c_mod9_all` (ErdosTernary2.lean L413). -/
theorem op114_n10_cascade_signature_to_thirty : ∀ j : Nat, 1 ≤ j → j ≤ 30 → c j % 9 = 7 := by
  intro j hj _
  have h : j = (j - 1) + 1 := by omega
  rw [h]
  exact c_mod9_all (j - 1)

#print axioms op114_n10_socket
#print axioms op114_n10_socket_iff_act
#print axioms op114_n10_socket_iff_tailF
#print axioms op114_n10_socket_iff_target
#print axioms op114_n10_socket_iff_sz1NoCantorian
#print axioms op114_n10_socket_master
#print axioms op114_n10_selector_iff_act
#print axioms op114_n10_act_of_no_cantorian
#print axioms op114_n10_no_cantorian_of_act
#print axioms op114_n10_tailF_of_act
#print axioms op114_n10_act_of_tailF
#print axioms op114_n10_crown_of_tailF
#print axioms op114_n10_crown_of_act
#print axioms op114_n10_act_of_crown
#print axioms op114_n10_act_iff_crown
#print axioms op114_n10_act_of_climb
#print axioms op114_n10_act_of_theory
#print axioms op114_n10_crown_of_two_slots
#print axioms op114_n10_theory_iff_two_slots
#print axioms op114_n10_crown_chain
#print axioms op114_n10_socket_of_dust
#print axioms op114_n10_act_iff_feedback
#print axioms op114_n10_socket_of_feedback
#print axioms op114_n10_sheet_row_vanish
#print axioms op114_n10_tower_iff_all_sheets
#print axioms op114_n10_tower_dust_empty
#print axioms op114_n10_tower_says
#print axioms op114_n10_tower_one_paid_below_floor
#print axioms op114_n10_tower_dust_empty_of_act
#print axioms op114_n10_two_pow_486_mod_729
#print axioms op114_n10_two_pow_243_add
#print axioms op114_n10_bridge_sig_j_mod162_37
#print axioms op114_n10_bridge_sig_j_mod162_61
#print axioms op114_n10_bridge_sig_j_mod162_107
#print axioms op114_n10_bridge_sig_j_mod162_109
#print axioms op114_n10_bridge_sig_j_mod162_113
#print axioms op114_n10_bridge_sig_j_mod162_125
#print axioms op114_n10_bridge_sig_j_mod162_131
#print axioms op114_n10_bridge_sig_j_mod162_133
#print axioms op114_n10_bridge_sig_j_mod486_5
#print axioms op114_n10_bridge_sig_j_mod486_7
#print axioms op114_n10_bridge_sig_j_mod486_17
#print axioms op114_n10_bridge_sig_j_mod486_59
#print axioms op114_n10_bridge_sig_j_mod486_71
#print axioms op114_n10_bridge_sig_j_mod486_145
#print axioms op114_n10_bridge_sig_j_mod486_163
#print axioms op114_n10_bridge_sig_j_mod486_187
#print axioms op114_n10_bridge_sig_j_mod486_277
#print axioms op114_n10_bridge_sig_j_mod486_323
#print axioms op114_n10_bridge_sig_j_mod486_347
#print axioms op114_n10_bridge_sig_j_mod486_377
#print axioms op114_n10_bridge_sig_j_mod486_379
#print axioms op114_n10_bridge_sig_j_mod486_401
#print axioms op114_n10_bridge_sig_j_mod486_403
#print axioms op114_n10_bridge_sig_j_mod486_415
#print axioms op114_n10_cascade_signature_to_thirty

-- Operation 114, seat N3 (wave 20): THE REGENERATION LAW FILE -- Boss's unexecuted moves 26, 27, 31, 35, 9 of
-- BOSS-PALETTE §5, on the actual GST graph, in Boss's vocabulary (HFTAIL_HANDOFF.md L44-L50):
--   packet, life, deficit (HH:46 "an actual packet of contiguous 2s ... delta = 3^a - (2^t mod 3^a)"),
--   SURVIVE / DESTROY (the x2 microgate HH:44 "2d+c=e+3c'", the repository's binary bridge L14266-L14360),
--   the witness of a child zero (REGEN, QW4), the descent order of the descent certificate
--   (`gst_residual_origin_descent_certificate` L7256) and whole-roof descent by minimality (AS:13), the exact
--   guard / forbidden remainder / physical position (HH:20), and INFINITY (DIR:38-39) against residual
--   termination (`GSTResidualOmegaTermination` L7058 -- NOT proved; its status is made exact in §5).
-- Repository mathematics only: ErdosTernary2.lean, QW4RegenerationLaw, MY49QuietTilingLaw (the packet law,
-- proved there in `digit3`; here in the repository's `gstDigit`, with the event form and the all-times reading),
-- R7DescentLaw, MY9InfinityLaw.  Every theorem carries a `-- LABEL:` line (RESTATEMENT of which theorem, or NEW).
-- Tactics: exact, intro, refine, obtain, rcases, rw, unfold (own and repository definitions), omega, decide on
-- closed numerals (<= 2^13).  No sorry / admit / axiom / native_decide / set_option / simp_all / aesop.
import ErdosTernary2
import QW4RegenerationLaw
import MY49QuietTilingLaw
import R7DescentLaw
import MY9InfinityLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## §0 The dictionary made executable: the repository's digit IS the seven-axis digit -/
-- LABEL: RESTATEMENT (definitional; SZ1 L148 `sz1_gstDigit_eq_digit3`)
theorem op114_n3_gstDigit_eq_digit3 (x p : Nat) : gstDigit x p = digit3 x p := rfl

/-- The repository's digit coordinate `gstDigit` is literally `digit3` (GSTCanonicalSevenAxisBridge L22). -/
-- LABEL: NEW (definitional bridge between Boss's packet rows and MY49's rows)
theorem op114_n3_packet_iff_my49 (x a b : Nat) :
    (a ≤ b ∧ ∀ r, a ≤ r → r ≤ b → gstDigit x r = 2) ↔
      (a ≤ b ∧ ∀ r, a ≤ r → r ≤ b → digit3 x r = 2) := Iff.rfl

/-- HH:46 "an actual packet of contiguous 2s occupy rows (a…b)": at time `t` the number `x = 2^t` carries the
repository's digit two on every row of `[a, b]`. -/
-- LABEL: NEW (definition, transparent in repository objects)
def op114_n3_packet (x a b : Nat) : Prop :=
  a ≤ b ∧ ∀ r, a ≤ r → r ≤ b → gstDigit x r = 2

/-- HH:46 "delta = 3^a - (2^t mod 3^a)": the lower deficit of the packet — MY49's `defc`. -/
-- LABEL: NEW (definition; equal to MY49 `defc` by `rfl`)
def op114_n3_deficit (x a : Nat) : Nat := 3^a - x % 3^a

-- LABEL: NEW (definitional)
theorem op114_n3_deficit_eq_defc (x a : Nat) : op114_n3_deficit x a = defc x a := rfl

/-- The residue pairing used throughout: if `u` and `e` are residues below `3^p`, `e` is nonzero and their
sum is a multiple of `3^p`, then the sum is exactly `3^p` (the two residues are complementary). -/
-- LABEL: NEW (core arithmetic)
theorem op114_n3_mod_pair (u e p : Nat) (hu : u < 3^p) (he : e < 3^p) (h : (u + e) % 3^p = 0) (he0 : e ≠ 0) :
    u + e = 3^p := by
  rcases Nat.lt_or_ge (u + e) (3^p) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · obtain ⟨s, hs⟩ : ∃ s, u + e = 3^p + s := ⟨u + e - 3^p, by omega⟩
    have hslt : s < 3^p := by omega
    rw [hs, Nat.add_mod_left, Nat.mod_eq_of_lt hslt] at h
    omega

/-- HH:46 "Every original packet row has this same deficit": a packet of contiguous twos on rows `a..b`
of `x` has ONE deficit `δ = defc x a` (MY49), and the residue of `x` below every packet row `r + 1`
stops exactly `δ` short of the full house. -/
-- LABEL: NEW (the shared deficit; MY49 `my49_all_twos` + core arithmetic)
theorem op114_n3_packet_shared_deficit (x a b : Nat) (hab : a ≤ b)
    (hpb : ∀ r, a ≤ r → r ≤ b → gstDigit x r = 2) (r : Nat) (hra : a ≤ r) (hrb : r ≤ b) :
    x % 3^(r+1) + defc x a = 3^(r+1) := by
  have hpos : 0 < 3^a := Nat.pow_pos (by decide)
  have hall : ∀ i, i ≤ b - a → digit3 (x / 3^a) i = 2 := by
    intro i hi
    rw [my49_digit3_div_shift]
    show gstDigit x (a + i) = 2
    exact hpb (a + i) (by omega) (by omega)
  have hmod := my49_all_twos (x / 3^a) (b - a) hall
  have hN : b - a + 1 = b + 1 - a := by omega
  rw [hN] at hmod
  -- W := x / 3^a + 1 is a multiple of 3^(b+1-a)
  have hW : (x / 3^a + 1) % 3^(b+1-a) = 0 := by
    have h1lt : 1 < 3^(b+1-a) := Nat.one_lt_pow (by omega) (by decide : 1 < 3)
    rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt h1lt, Nat.sub_add_cancel (Nat.le_of_lt h1lt), Nat.mod_self]
  have hd := Nat.div_add_mod (x / 3^a + 1) (3^(b+1-a))
  rw [hW, Nat.add_zero] at hd
  have hdx := Nat.div_add_mod x (3^a)
  have hm : x % 3^a < 3^a := Nat.mod_lt _ hpos
  have hb := my49_defc_bounds x a
  have hx : x + defc x a = 3^a * (x / 3^a + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    unfold defc
    omega
  have hkey : 3^a * (x / 3^a + 1) = 3^(b+1) * ((x / 3^a + 1) / 3^(b+1-a)) := by
    have hpow : 3^(b+1) = 3^a * 3^(b+1-a) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow, Nat.mul_assoc, hd]

  have hsum : x + defc x a = 3^(b+1) * ((x / 3^a + 1) / 3^(b+1-a)) := hx.trans hkey
  -- reduce modulo 3^(r+1), which divides 3^(b+1)
  have hdvd : 3^(r+1) ∣ 3^(b+1) := Nat.pow_dvd_pow 3 (by omega)
  have hmul : (3^(b+1) * ((x / 3^a + 1) / 3^(b+1-a))) % 3^(r+1) = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.mul_assoc, Nat.mul_mod_right]
  have hu : x % 3^(r+1) < 3^(r+1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hlt : 3^a < 3^(r+1) := Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega)
  have he : defc x a < 3^(r+1) := by omega
  have hpair : (x % 3^(r+1) + defc x a) % 3^(r+1) = 0 := by
    rw [← Nat.mod_eq_of_lt he, ← Nat.add_mod, hsum, hmul]
  exact op114_n3_mod_pair _ _ _ hu he hpair (by omega)

/-- Three divides every positive power of three. -/
-- LABEL: NEW (core arithmetic)
theorem op114_n3_three_dvd_pow (p : Nat) (hp : 1 ≤ p) : 3 ∣ 3^p := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hp
  rw [hq, Nat.add_comm, Nat.pow_succ]
  exact ⟨3^q, Nat.mul_comm (3^q) 3⟩

/-- The residue below a packet row `r` carries the same deficit at level `r`: `x mod 3^r + δ = 3^r`. -/
-- LABEL: NEW (the shared deficit at level `r`; `op114_n3_packet_shared_deficit` + core arithmetic)
theorem op114_n3_packet_row_residue (x a b : Nat) (hab : a ≤ b)
    (hpb : ∀ r, a ≤ r → r ≤ b → gstDigit x r = 2) (r : Nat) (hra : a ≤ r) (hrb : r ≤ b) :
    x % 3^r + defc x a = 3^r := by
  have hsub := op114_n3_packet_shared_deficit x a b hab hpb r hra hrb
  have hb := my49_defc_bounds x a
  have hpos : 0 < 3^r := Nat.pow_pos (by decide)
  have hu : x % 3^r = x % 3^(r+1) % 3^r :=
    (Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 3 (show r ≤ r + 1 by omega))).symm
  have hpair : (x % 3^r + defc x a) % 3^r = 0 := by
    rw [hu, Nat.mod_add_mod, hsub, Nat.pow_succ, Nat.mul_mod_right]
  have hu' : x % 3^r < 3^r := Nat.mod_lt _ hpos
  have he : defc x a ≤ 3^r := by
    have hle : 3^a ≤ 3^r := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega
  have hpow : 3^(r+1) = 3^r * 3 := Nat.pow_succ 3 r
  rcases Nat.eq_or_lt_of_le he with heq | hlt
  · -- δ = 3^r: then x mod 3^(r+1) = 2 · 3^r and x mod 3^r = 0
    have h0 : x % 3^(r+1) = 2 * 3^r := by rw [heq] at hsub; omega
    rw [hu, h0, Nat.mul_comm, Nat.mul_mod_right]
    omega
  · exact op114_n3_mod_pair _ _ _ hu' hlt hpair (by omega)

/-- No power of two is divisible by three (core induction; the two residues alternate). -/
-- LABEL: NEW (core arithmetic)
theorem op114_n3_two_pow_mod_three (t : Nat) : 2^t % 3 = 1 ∨ 2^t % 3 = 2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
      rw [Nat.pow_succ, Nat.mul_mod, Nat.mod_eq_of_lt (by decide : 2 < 3)]
      rcases ih with h | h
      · rw [h]; exact Or.inr (by decide)
      · rw [h]; exact Or.inl (by decide)

/-- A doubled deficit stays coprime to three. -/
-- LABEL: NEW (core arithmetic)
theorem op114_n3_mul_not_div_three (t n : Nat) (hn : n % 3 ≠ 0) : (2^t * n) % 3 ≠ 0 := by
  intro h0
  rw [Nat.mul_mod] at h0
  have hB : n % 3 = 1 ∨ n % 3 = 2 := by
    have := Nat.mod_lt n (by decide : 0 < 3)
    omega
  rcases op114_n3_two_pow_mod_three t with h2 | h2 <;> rcases hB with hB | hB <;>
    rw [h2, hB] at h0 <;> exact absurd h0 (by decide)

/-- The deficit of a number coprime to three is coprime to three. -/
-- LABEL: NEW (core arithmetic)
theorem op114_n3_deficit_not_div_three (x a : Nat) (hx : x % 3 ≠ 0) : defc x a % 3 ≠ 0 := by
  have hpos : 0 < 3^a := Nat.pow_pos (by decide)
  have hlt : x % 3^a < 3^a := Nat.mod_lt _ hpos
  rcases Nat.eq_zero_or_pos a with ha0 | ha1
  · subst ha0
    unfold defc
    rw [Nat.pow_zero, Nat.mod_one, Nat.sub_zero]
    decide
  · have hm : x % 3^a % 3 = x % 3 :=
      Nat.mod_mod_of_dvd x (op114_n3_three_dvd_pow a ha1)
    have hxB : x % 3^a % 3 = 1 ∨ x % 3^a % 3 = 2 := by
      have := Nat.mod_lt (x % 3^a) (by decide : 0 < 3)
      omega
    have h3a : 3^a % 3 = 0 := Nat.mod_eq_zero_of_dvd (op114_n3_three_dvd_pow a ha1)
    have hsum : ((3^a - x % 3^a) % 3 + x % 3^a) % 3 = 0 := by
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt hlt), h3a]
    unfold defc
    have hD : (3^a - x % 3^a) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hD0 : (3^a - x % 3^a) % 3 = 0 ∨ (3^a - x % 3^a) % 3 = 1 ∨ (3^a - x % 3^a) % 3 = 2 := by omega
    rcases hD0 with h0 | h1 | h2
    · exfalso
      rw [h0, Nat.zero_add] at hsum
      exact hx (hm.symm.trans hsum)
    · intro hc
      rw [h1] at hc
      exact absurd hc (by decide)
    · intro hc
      rw [h2] at hc
      exact absurd hc (by decide)

/-- **THE RESIDUE PAIR AT EVERY TIME.**  If `x mod 3^p + n = 3^p` with `n` coprime to three and `p ≥ 1`,
then after any number `t` of doublings the doubled number and the doubled deficit are still complementary
below `3^p`. -/
-- LABEL: NEW (core modular arithmetic)
theorem op114_n3_residue_pair (x p n : Nat) (hp : 1 ≤ p) (h : x % 3^p + n = 3^p) (hn : n % 3 ≠ 0)
    (t : Nat) : (2^t * x) % 3^p + (2^t * n) % 3^p = 3^p := by
  have hppos : 0 < 3^p := Nat.pow_pos (by decide)
  have hn3 : 3^p % 3 = 0 := Nat.mod_eq_zero_of_dvd (op114_n3_three_dvd_pow p hp)
  have hnlt : n < 3^p := by
    have hle : n ≤ 3^p := by omega
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · exfalso
      rw [heq] at hn
      exact hn hn3
    · exact hlt
  have hn' : n % 3^p = n := Nat.mod_eq_of_lt hnlt
  have hu : (2^t * x) % 3^p < 3^p := Nat.mod_lt _ hppos
  have he : (2^t * n) % 3^p < 3^p := Nat.mod_lt _ hppos
  have hxn : (x + n) % 3^p = 0 := by
    rw [Nat.add_mod, hn', h, Nat.mod_self]
  have hpair : ((2^t * x) % 3^p + (2^t * n) % 3^p) % 3^p = 0 := by
    rw [← Nat.add_mod, ← Nat.mul_add, Nat.mul_mod, hxn, Nat.mul_zero, Nat.zero_mod]
  have he0 : (2^t * n) % 3^p ≠ 0 := by
    intro h0
    have hmod := Nat.mod_mod_of_dvd (2^t * n) (op114_n3_three_dvd_pow p hp)
    rw [h0, Nat.zero_mod] at hmod
    exact op114_n3_mul_not_div_three t n hn hmod.symm
  exact op114_n3_mod_pair _ _ _ hu he hpair he0

/-- **THE EXACT READING OF A PACKET ROW AT EVERY TIME.**  Row `r` of the `t`-fold doubling of `x` is a two
exactly when the doubled deficit `2^t · δ`, read below `3^(r+1)`, has not passed row `r` (it may have wrapped
the whole house below `r + 1`: that reading is a NEW life, not the original one). -/
-- LABEL: NEW (the shared deficit at all times; `op114_n3_residue_pair` + MY49 `my49_digit3_of_mod`)
theorem op114_n3_packet_row_all_times (x a b : Nat) (hab : a ≤ b)
    (hpb : ∀ r, a ≤ r → r ≤ b → gstDigit x r = 2) (r : Nat) (hra : a ≤ r) (hrb : r ≤ b) (t : Nat)
    (hx : x % 3 ≠ 0) :
    gstDigit (2^t * x) r = 2 ↔ (2^t * defc x a) % 3^(r+1) ≤ 3^r := by
  have hres := op114_n3_packet_shared_deficit x a b hab hpb r hra hrb
  have hhn := op114_n3_deficit_not_div_three x a hx
  have hpair := op114_n3_residue_pair x (r+1) (defc x a) (by omega) hres hhn t
  have hpow : 3^(r+1) = 3^r * 3 := Nat.pow_succ 3 r
  rw [op114_n3_gstDigit_eq_digit3, ← my49_digit3_of_mod]
  have hpos : 0 < 3^r := Nat.pow_pos (by decide)
  have hu : (2^t * x) % 3^(r+1) < 3^(r+1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  constructor
  · intro hd
    have h2 : 2 * 3^r ≤ (2^t * x) % 3^(r+1) := by
      have := (Nat.le_div_iff_mul_le hpos).1 (by omega : (2 : Nat) ≤ (2^t * x) % 3^(r+1) / 3^r)
      simpa using this
    omega
  · intro hle
    have hge : 2 * 3^r ≤ (2^t * x) % 3^(r+1) := by omega
    have hlt : (2^t * x) % 3^(r+1) < 3 * 3^r := by omega
    have h1 : (2 : Nat) ≤ (2^t * x) % 3^(r+1) / 3^r := by
      have := (Nat.le_div_iff_mul_le hpos).2 hge
      simpa using this
    have h2 : (2^t * x) % 3^(r+1) / 3^r < 3 := (Nat.div_lt_iff_lt_mul hpos).2 (by simpa using hlt)
    omega

/-- **THE PHYSICAL PACKET LAW** (HH:46, Boss's strict form): at a packet row `r ≥ 1` the life — the two —
survives `h` more edges (doublings) exactly while `2^h · δ < 3^r`. -/
-- LABEL: RESTATEMENT of MY49 `my49_packet_survival_strict` (L1275) in the repository's digit and Boss's time
theorem op114_n3_packet_law (x a b : Nat) (hab : a ≤ b) (hpb : ∀ r, a ≤ r → r ≤ b → gstDigit x r = 2)
    (hx : x % 3 ≠ 0) (r : Nat) (hra : a ≤ r) (hrb : r ≤ b) (hr1 : 1 ≤ r) (h : Nat) :
    (∀ h', h' ≤ h → gstDigit (2^h' * x) r = 2) ↔ 2^h * defc x a < 3^r :=
  my49_packet_survival_strict x a b hab
    (fun r' hr' hr2' => (op114_n3_gstDigit_eq_digit3 x r').symm.trans (hpb r' hr' hr2')) hx r hra hrb hr1 h

/-- Before the doubled deficit wraps the house below row `r + 1`, the all-times reading IS the original life:
row `r` reads two exactly while `2^t · δ < 3^r`. -/
-- LABEL: NEW (`op114_n3_packet_row_all_times` + coprimality of the deficit)
theorem op114_n3_packet_row_before_wrap (x a b : Nat) (hab : a ≤ b)
    (hpb : ∀ r, a ≤ r → r ≤ b → gstDigit x r = 2) (hx : x % 3 ≠ 0) (r : Nat) (hra : a ≤ r)
    (hrb : r ≤ b) (hr1 : 1 ≤ r) (t : Nat) (hwrap : 2^t * defc x a < 3^(r+1)) :
    gstDigit (2^t * x) r = 2 ↔ 2^t * defc x a < 3^r := by
  have hhn := op114_n3_deficit_not_div_three x a hx
  have hE3 : (2^t * defc x a) % 3 ≠ 0 := op114_n3_mul_not_div_three t (defc x a) hhn
  rw [op114_n3_packet_row_all_times x a b hab hpb r hra hrb t hx, Nat.mod_eq_of_lt hwrap]
  constructor
  · intro hle
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · have h0 : (2^t * defc x a) % 3 = 0 := by
        rw [heq]
        exact Nat.mod_eq_zero_of_dvd (op114_n3_three_dvd_pow r hr1)
      exact absurd h0 hE3
    · exact hlt
  · intro hlt
    exact Nat.le_of_lt hlt

/-- The ×2 carry entering row `p` is MY49's `carry2`, the input of the repository's binary bridge. -/
-- LABEL: RESTATEMENT (definitional): MY49 `carry2` (L29)
theorem op114_n3_carry2_eq (R p : Nat) : carry2 R p = (2 * (R % 3^p)) / 3^p := rfl

/-- The ×2 carry is `0` or `1`. -/
-- LABEL: NEW (core arithmetic)
theorem op114_n3_carry2_lt_two (R p : Nat) : carry2 R p < 2 := by
  unfold carry2
  have hp : 0 < 3^p := Nat.pow_pos (by decide)
  have hlt : R % 3^p < 3^p := Nat.mod_lt _ hp
  exact (Nat.div_lt_iff_lt_mul hp).2 (by omega)

/-- HH:44 "True microgate (2d+c=e+3c')": the ×2 event at row `r` of `Y` is the repository's bridge event
`gstBinaryBridgeEventS` read on the entering carry and the input digit.  SURVIVE (symbol 8) is a two with
entering carry one. -/
-- LABEL: NEW (repository `gst_binary_bridge_survive_iff_event8S` L14357 + core arithmetic)
theorem op114_n3_event_survive_iff (Y r : Nat) :
    gstBinaryBridgeEventS (carry2 Y r) (gstDigit Y r) = 8 ↔ gstDigit Y r = 2 ∧ carry2 Y r = 1 := by
  have hc := op114_n3_carry2_lt_two Y r
  have hd : gstDigit Y r < 3 := Nat.mod_lt _ (by decide)
  rw [← gst_binary_bridge_survive_iff_event8S (carry2 Y r) (gstDigit Y r) (by omega) hd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    unfold gstBinaryBridgeOutputS at h2
    rw [h1] at h2
    rcases Nat.eq_zero_or_pos (carry2 Y r) with h0 | h1'
    · rw [h0] at h2
      exact absurd h2 (by decide)
    · omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    unfold gstBinaryBridgeOutputS
    rw [h1, h2]

/-- DESTROY (symbol 5) is a two whose entering carry is not one, i.e. zero. -/
-- LABEL: NEW (repository `gst_binary_bridge_destroy_iff_event5S` L14345 + core arithmetic)
theorem op114_n3_event_destroy_iff (Y r : Nat) :
    gstBinaryBridgeEventS (carry2 Y r) (gstDigit Y r) = 5 ↔ gstDigit Y r = 2 ∧ carry2 Y r ≠ 1 := by
  have hc := op114_n3_carry2_lt_two Y r
  have hd : gstDigit Y r < 3 := Nat.mod_lt _ (by decide)
  rw [← gst_binary_bridge_destroy_iff_event5S (carry2 Y r) (gstDigit Y r) (by omega) hd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro hc1
    unfold gstBinaryBridgeOutputS at h2
    rw [hc1, h1] at h2
    exact absurd h2 (by decide)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    unfold gstBinaryBridgeOutputS
    rcases Nat.eq_zero_or_pos (carry2 Y r) with h0 | h1'
    · rw [h0, h1]
      decide
    · exact absurd (by omega : carry2 Y r = 1) h2

/-- At a live row the event is active: SURVIVE or DESTROY, never CREATE or NEITHER. -/
-- LABEL: NEW (`op114_n3_event_survive_iff` + `op114_n3_event_destroy_iff`)
theorem op114_n3_live_event (Y r : Nat) (hlive : gstDigit Y r = 2) :
    gstBinaryBridgeEventS (carry2 Y r) (gstDigit Y r) = 8 ∨
      gstBinaryBridgeEventS (carry2 Y r) (gstDigit Y r) = 5 := by
  have hc := op114_n3_carry2_lt_two Y r
  rcases Nat.eq_zero_or_pos (carry2 Y r) with h0 | h1
  · right
    rw [op114_n3_event_destroy_iff]
    exact ⟨hlive, by omega⟩
  · left
    rw [op114_n3_event_survive_iff]
    exact ⟨hlive, by omega⟩

/-- The doubled deficit at time `t + 1` is twice the one at time `t`. -/
-- LABEL: NEW (core arithmetic)
theorem op114_n3_pow_succ_mul (t d : Nat) : 2^(t+1) * d = 2 * (2^t * d) := by
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]

/-- **A LIFE SURVIVES AN EDGE EXACTLY WHILE `2^(t+1) · δ < 3^r`.**  At a packet row `r` alive through time
`t`, the ×2 edge from time `t` to time `t + 1` is SURVIVE exactly when the doubled deficit is still below
`3^r` — by the packet law, exactly when the life is alive at time `t + 1`. -/
-- LABEL: NEW (the packet law + the residue pair + the repository's bridge event)
theorem op114_n3_life_survives_edge (x a b : Nat) (hab : a ≤ b)
    (hpb : ∀ r, a ≤ r → r ≤ b → gstDigit x r = 2) (hx : x % 3 ≠ 0) (r : Nat) (hra : a ≤ r)
    (hrb : r ≤ b) (hr1 : 1 ≤ r) (t : Nat) (hlive : ∀ t' ≤ t, gstDigit (2^t' * x) r = 2) :
    gstBinaryBridgeEventS (carry2 (2^t * x) r) (gstDigit (2^t * x) r) = 8 ↔ 2^(t+1) * defc x a < 3^r := by
  have hl' := (op114_n3_packet_law x a b hab hpb hx r hra hrb hr1 t).1 hlive
  have hk : 2^(t+1) * defc x a = 2 * (2^t * defc x a) := op114_n3_pow_succ_mul t (defc x a)
  have hhn := op114_n3_deficit_not_div_three x a hx
  have hres := op114_n3_packet_row_residue x a b hab hpb r hra hrb
  have hpair := op114_n3_residue_pair x r (defc x a) hr1 hres hhn t
  rw [Nat.mod_eq_of_lt hl'] at hpair
  have hpos : 0 < 3^r := Nat.pow_pos (by decide)
  rw [op114_n3_event_survive_iff]
  constructor
  · rintro ⟨-, hc1⟩
    have hge : (3^r) ≤ 2 * ((2^t * x) % 3^r) := by
      unfold carry2 at hc1
      have h : (1 : Nat) * 3^r ≤ 2 * ((2^t * x) % 3^r) :=
        (Nat.le_div_iff_mul_le hpos).1 (Nat.le_of_eq hc1.symm)
      simpa using h
    have hodd : 3^r % 2 = 1 := my49_three_pow_odd r
    omega
  · intro hnext
    refine ⟨hlive t (Nat.le_refl t), ?_⟩
    unfold carry2
    have hge : (3^r) ≤ 2 * ((2^t * x) % 3^r) := by omega
    have hlt : 2 * ((2^t * x) % 3^r) < 2 * 3^r := by omega
    have h1 : (1 : Nat) ≤ (2 * ((2^t * x) % 3^r)) / 3^r :=
      (Nat.le_div_iff_mul_le hpos).2 (by omega)
    have h2 : (2 * ((2^t * x) % 3^r)) / 3^r < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
    omega

/-- **THE FIRST DESTROY** (HH:46 "At its first DESTROY it sends horizontal carry to a same-column absorber; it
never turns back into a vertical life").  The edge from time `t` is DESTROY exactly when the doubled deficit
has passed row `r` (`3^r < 2^(t+1) · δ`); then at time `t + 1` the row reads ONE and its event is neither
SURVIVE nor DESTROY: the original life is gone. -/
-- LABEL: NEW (`op114_n3_life_survives_edge` + the bridge event table + the all-times reading)
theorem op114_n3_life_first_destroy (x a b : Nat) (hab : a ≤ b)
    (hpb : ∀ r, a ≤ r → r ≤ b → gstDigit x r = 2) (hx : x % 3 ≠ 0) (r : Nat) (hra : a ≤ r)
    (hrb : r ≤ b) (hr1 : 1 ≤ r) (t : Nat) (hlive : ∀ t' ≤ t, gstDigit (2^t' * x) r = 2) :
    gstBinaryBridgeEventS (carry2 (2^t * x) r) (gstDigit (2^t * x) r) = 5 ↔
      3^r < 2^(t+1) * defc x a ∧ gstDigit (2^(t+1) * x) r = 1 ∧
      gstBinaryBridgeEventS (carry2 (2^(t+1) * x) r) (gstDigit (2^(t+1) * x) r) ≠ 8 ∧
      gstBinaryBridgeEventS (carry2 (2^(t+1) * x) r) (gstDigit (2^(t+1) * x) r) ≠ 5 := by
  have hl' := (op114_n3_packet_law x a b hab hpb hx r hra hrb hr1 t).1 hlive
  have hk : 2^(t+1) * defc x a = 2 * (2^t * defc x a) := op114_n3_pow_succ_mul t (defc x a)
  have hhn := op114_n3_deficit_not_div_three x a hx
  have hE3 : (2^(t+1) * defc x a) % 3 ≠ 0 := op114_n3_mul_not_div_three (t+1) (defc x a) hhn
  have hpow3 : 3^(r+1) = 3^r * 3 := Nat.pow_succ 3 r
  have hwrap : 2^(t+1) * defc x a < 3^(r+1) := by omega
  have hsurv := op114_n3_life_survives_edge x a b hab hpb hx r hra hrb hr1 t hlive
  have hd2 := hlive t (Nat.le_refl t)
  have hbw := op114_n3_packet_row_before_wrap x a b hab hpb hx r hra hrb hr1 (t+1) hwrap
  have hnotlt : ¬ 2^(t+1) * defc x a < 3^r → 3^r < 2^(t+1) * defc x a := by
    intro hne
    rcases Nat.eq_or_lt_of_le (Nat.not_lt.1 hne) with heq | hgt
    · have h0 : (2^(t+1) * defc x a) % 3 = 0 := by
        rw [← heq]
        exact Nat.mod_eq_zero_of_dvd (op114_n3_three_dvd_pow r hr1)
      exact absurd h0 hE3
    · exact hgt
  constructor
  · intro h5
    rw [op114_n3_event_destroy_iff] at h5
    have hc0 := h5.2
    have hgt : 3^r < 2^(t+1) * defc x a := by
      apply hnotlt
      intro hlt
      exact hc0 ((op114_n3_event_survive_iff (2^t * x) r).1 (hsurv.2 hlt)).2
    have hdne : gstDigit (2^(t+1) * x) r ≠ 2 := fun hd => absurd (hbw.1 hd) (Nat.not_lt.mpr (Nat.le_of_lt hgt))
    refine ⟨hgt, ?_, ?_, ?_⟩
    · rw [op114_n3_gstDigit_eq_digit3, ← my49_digit3_of_mod]
      have hres := op114_n3_packet_shared_deficit x a b hab hpb r hra hrb
      have hpair := op114_n3_residue_pair x (r+1) (defc x a) (by omega) hres hhn (t+1)
      rw [Nat.mod_eq_of_lt hwrap] at hpair
      have hpos : 0 < 3^r := Nat.pow_pos (by decide)
      have h1 : (1 : Nat) ≤ (2^(t+1) * x) % 3^(r+1) / 3^r :=
        (Nat.le_div_iff_mul_le hpos).2 (by omega)
      have h2 : (2^(t+1) * x) % 3^(r+1) / 3^r < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
      omega
    · intro h8
      exact hdne ((op114_n3_event_survive_iff (2^(t+1) * x) r).1 h8).1
    · intro h5'
      exact hdne ((op114_n3_event_destroy_iff (2^(t+1) * x) r).1 h5').1
  · rintro ⟨hgt, -, -, -⟩
    rw [op114_n3_event_destroy_iff]
    refine ⟨hd2, fun hc1 => ?_⟩
    exact absurd (hsurv.1 ((op114_n3_event_survive_iff (2^t * x) r).2 ⟨hd2, hc1⟩))
      (Nat.not_lt.mpr (Nat.le_of_lt hgt))

/-- HH:46 "The original packet peels bottom-first at no more than one row per doubling." -/
-- LABEL: RESTATEMENT of MY49 `my49_packet_peeling` (L1319) in the repository's digit
theorem op114_n3_packet_peeling (x a b : Nat) (hab : a ≤ b)
    (hpb : ∀ r, a ≤ r → r ≤ b → gstDigit x r = 2) (r : Nat) (hra : a ≤ r) (hrb1 : r + 1 ≤ b) (h : Nat)
    (halive : ∀ h', h' ≤ h → gstDigit (2^h' * x) r = 2) :
    ∀ h', h' ≤ h + 1 → gstDigit (2^h' * x) (r + 1) = 2 :=
  my49_packet_peeling x a b hab
    (fun r' hr' hr2' => (op114_n3_gstDigit_eq_digit3 x r').symm.trans (hpb r' hr' hr2')) r hra hrb1 h halive

/-- The packet law on an actual power of two (kernel `decide`): `2^10 = 1024 = 1101221₃` carries the packet
`[1, 2]` with deficit `δ = 2`.  Row 1 lives through no further edge (`2 · 2 ≥ 3`): its edge is DESTROY (5).
Row 2 lives through two more edges (`4 < 9`, `8 < 9`): its edge is SURVIVE (8) at times 10 and 11 and
DESTROY (5) at time 12 (`16 ≥ 9`); at time 13 row 2 reads one. -/
-- LABEL: NEW (kernel `decide` on closed numerals ≤ 2^13; an instance of the theorems above)
theorem op114_n3_exhibit_1024 :
    gstDigit (2^10) 1 = 2 ∧ gstDigit (2^10) 2 = 2 ∧ defc (2^10) 1 = 2 ∧
    gstBinaryBridgeEventS (carry2 (2^10) 1) (gstDigit (2^10) 1) = 5 ∧
    gstBinaryBridgeEventS (carry2 (2^10) 2) (gstDigit (2^10) 2) = 8 ∧
    gstBinaryBridgeEventS (carry2 (2^11) 2) (gstDigit (2^11) 2) = 8 ∧
    gstBinaryBridgeEventS (carry2 (2^12) 2) (gstDigit (2^12) 2) = 5 ∧
    gstDigit (2^13) 2 = 1 := by decide

/-! ## §2 REGEN: the witness of a child zero and the hypotheses it needs -/

/-- The child zero set, unfolded: a Happy-Gate row of the CHILD word `Nav (s+k, m)`. -/
-- LABEL: NEW (definitional unfolding of `gstOmega` L6870)
theorem op114_n3_child_zero_iff (s k m j : Nat) :
    j ∈ GSTOmegaChildZeroSet s k m ↔
      gstDigit (gstNavigationConstant (s+k) m) j = 2 ∧
        (gstCarry (gstNavigationConstant (s+k) m) j = 0 ∨ gstCarry (gstNavigationConstant (s+k) m) j = 3) := by
  unfold GSTOmegaChildZeroSet
  exact Iff.rfl

/-- **REGEN'S WITNESS STATEMENT**: a child zero IS a Navigation witness of the child word.  Hypotheses needed:
the membership `j ∈ GSTOmegaChildZeroSet s k m` alone (no `1 ≤ s`, no boundary, no open origin). -/
-- LABEL: RESTATEMENT of QW4 `op114_qw4_witness_of_child_zero` (L30)
theorem op114_n3_witness_of_child_zero (s k m j : Nat) (hjc : GSTOmegaChildZeroSet s k m j) :
    GSTNavigationWitness (gstNavigationConstant (s + k) m) :=
  op114_qw4_witness_of_child_zero s k m j hjc

/-- **WITNESS REGENERATION AT EVERY RESIDUE-TWO CHART**: for `m ≡ 2 (mod 3)` the child has a Happy-Gate row
(at index 0, L5209), hence a Navigation witness.  Hypotheses: `1 ≤ s`, `1 ≤ m`, `m % 3 = 2`. -/
-- LABEL: NEW (R7 `op114_r7_base_child_gate` L216 × QW4 L30)
theorem op114_n3_witness_of_residue_two (s k m : Nat) (hs : 1 ≤ s) (hm : 1 ≤ m) (hm2 : m % 3 = 2) :
    GSTNavigationWitness (gstNavigationConstant (s + k) m) := by
  obtain ⟨j, hj⟩ := op114_r7_base_child_gate s k m hs hm hm2
  exact op114_qw4_witness_of_child_zero s k m j hj

/-- **THE TRIT-ONE BRANCH IS PAID BY TERMINATION**: the child witness of `(s, 1, 3u+1)` is exactly the exit of
the NEXT orbit `(s+1, 1, u)` (QW4); under residual termination the orbit at `(s, 1, 3u+1)` is not bad. -/
-- LABEL: RESTATEMENT of QW4 `op114_qw4_omega_next_iff_no_child_witness` (L155)
theorem op114_n3_next_exit_iff_child_witness (s u : Nat) (hs : 1 ≤ s) :
    GSTOmegaInfiniteBadTrace (s + 1) 1 u ↔ ¬ GSTNavigationWitness (gstNavigationConstant (s + 1) (3 * u + 1)) :=
  op114_qw4_omega_next_iff_no_child_witness s u hs

-- LABEL: NEW (R × QW4 `op114_qw4_origin_not_closed_k_one` L164; the right side of `op114_qw4_regen_iff_trit_one_branch`)
theorem op114_n3_regen_branch_of_termination (hT : GSTResidualOmegaTermination) (s u : Nat) (hs : 1 ≤ s)
    (hu : 1 ≤ u) (hw : GSTNavigationWitness (gstNavigationConstant (s + 1) (3 * u + 1))) :
    ¬ GSTOmegaInfiniteBadTrace s 1 (3 * u + 1) := by
  have hm3 : (3 * u + 1) % 3 ≠ 0 := by
    have h : (3 * u + 1) % 3 = 1 := by omega
    omega
  exact hT s 1 (3 * u + 1) hs (by omega) (by omega) hm3 (op114_qw4_origin_not_closed_k_one s (3 * u + 1)) hw

/-! ## §3 Descent by minimality on the residual charts (the order of the descent certificate) -/

/-- **THE DESCENT ORDER** of `gst_residual_origin_descent_certificate` (L7256): `(s', k', m')` is a
DESCENDANT of the chart `(s, k, m)` when its scale is `s + k` (the child's scale) and its origin is the
child's parameter: `m = 1 + 3^k' · m'` with `3 ∤ m'`. -/
-- LABEL: NEW (definition)
def op114_n3_descent (s k m s' k' m' : Nat) : Prop :=
  s' = s + k ∧ 1 ≤ k' ∧ m = 1 + 3^k' * m' ∧ 1 ≤ m' ∧ m' % 3 ≠ 0

/-- The origin strictly decreases along the descent: `m' < m` (the certificate's `m < 1 + 3^k · m`). -/
-- LABEL: NEW (core arithmetic)
theorem op114_n3_descent_lt {s k m s' k' m' : Nat} (hd : op114_n3_descent s k m s' k' m') : m' < m := by
  obtain ⟨-, -, hm, hm', -⟩ := hd
  have h4 : m' ≤ 3^k' * m' := Nat.le_mul_of_pos_left m' (Nat.pow_pos (by decide : 0 < 3))
  omega

/-- **A DESCENT STEP IS THE COMPOSITION OF TWO CERTIFICATES**: the CHILD of the upper chart is the PARENT of the
lower chart, and the origins nest `m' < m < 1 + 3^k · m`. -/
-- LABEL: NEW (`gst_residual_origin_descent_certificate` L7256 at both ends)
theorem op114_n3_descent_certificate {s k m s' k' m' : Nat} (hd : op114_n3_descent s k m s' k' m')
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    gstNavigationConstant (s + k) m = gstNavigationConstant s' (1 + 3^k' * m') ∧
    m' < m ∧ m < 1 + 3^k * m ∧
    gstNavigationConstant s (1 + 3^k * m) = c s + 3^k * 4^(3^s) * gstNavigationConstant s' (1 + 3^k' * m') ∧
    gstNavigationConstant s' (1 + 3^k' * m') = c s' + 3^k' * 4^(3^s') * gstNavigationConstant (s' + k') m' := by
  have hlt := op114_n3_descent_lt hd
  obtain ⟨rfl, hk', hm', hm'1, hm'3⟩ := hd
  have hs' : 1 ≤ s + k := by omega
  have cert1 := gst_residual_origin_descent_certificate s k m hs hk hm
  have cert2 := gst_residual_origin_descent_certificate (s + k) k' m' hs' hk' hm'1
  have hnav : gstNavigationConstant (s + k) m = gstNavigationConstant (s + k) (1 + 3^k' * m') := by
    rw [hm']
  refine ⟨hnav, hlt, cert1.2, ?_, cert2.1⟩
  rw [← hnav]
  exact cert1.1

/-- A COUNTEREXAMPLE CHART to residual termination: open origin, child witnessed, complete-bad orbit. -/
-- LABEL: NEW (definition: the negation of `GSTResidualOmegaTermination` at one chart)
def op114_n3_bad_chart (s k m : Nat) : Prop :=
  1 ≤ s ∧ 1 ≤ k ∧ 1 ≤ m ∧ m % 3 ≠ 0 ∧ ¬ GSTOriginClosed s k (m % 3) ∧
    GSTNavigationWitness (gstNavigationConstant (s + k) m) ∧ GSTOmegaInfiniteBadTrace s k m

/-- Least element of a nonempty predicate on the naturals (strong induction). -/
-- LABEL: NEW (core arithmetic)
theorem op114_n3_least_of_exists (P : Nat → Prop) : ∀ n, P n → ∃ n₀, P n₀ ∧ ∀ q < n₀, ¬ P q := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      by_cases hex : ∃ q, q < n ∧ P q
      · obtain ⟨q, hq, hPq⟩ := hex
        exact ih q hq hPq
      · exact ⟨n, hn, fun q hq hPq => hex ⟨q, hq, hPq⟩⟩

/-- **THE MINIMALITY TRANSFER**: if some counterexample chart exists, there is one with a minimal origin —
least `m`, then least scale `s + k` among those — and no counterexample chart is a descendant of it. -/
-- LABEL: NEW (well-foundedness of `Nat.lt` on the origin; the order of the descent certificate)
theorem op114_n3_minimal_bad_chart (h : ∃ s k m, op114_n3_bad_chart s k m) :
    ∃ s k m, op114_n3_bad_chart s k m ∧
      (∀ s' k' m', op114_n3_descent s k m s' k' m' → ¬ op114_n3_bad_chart s' k' m') ∧
      (∀ s₂ k₂ m₂, op114_n3_bad_chart s₂ k₂ m₂ → m ≤ m₂) ∧
      (∀ s₂ k₂ m₂, op114_n3_bad_chart s₂ k₂ m₂ → m₂ = m → s + k ≤ s₂ + k₂) := by
  obtain ⟨s, k, m, hb⟩ := h
  obtain ⟨m₀, ⟨s₀, k₀, hb₀⟩, hmin⟩ :=
    op114_n3_least_of_exists (fun n => ∃ s k, op114_n3_bad_chart s k n) m ⟨s, k, hb⟩
  obtain ⟨n₀, ⟨s₁, k₁, hn₁, hb₁⟩, hmin₂⟩ :=
    op114_n3_least_of_exists (fun n => ∃ s k, s + k = n ∧ op114_n3_bad_chart s k m₀) (s₀ + k₀)
      ⟨s₀, k₀, rfl, hb₀⟩
  have hleast : ∀ s₂ k₂ m₂, op114_n3_bad_chart s₂ k₂ m₂ → m₀ ≤ m₂ := by
    intro s₂ k₂ m₂ hb₂
    exact Nat.not_lt.1 (fun hlt => hmin m₂ hlt ⟨s₂, k₂, hb₂⟩)
  have hscale : ∀ s₂ k₂ m₂, op114_n3_bad_chart s₂ k₂ m₂ → m₂ = m₀ → s₁ + k₁ ≤ s₂ + k₂ := by
    intro s₂ k₂ m₂ hb₂ heq
    rw [heq] at hb₂
    rcases Nat.lt_or_ge (s₂ + k₂) (s₁ + k₁) with hlt | hge
    · exact absurd ⟨s₂, k₂, rfl, hb₂⟩ (hmin₂ (s₂ + k₂) (by omega))
    · exact hge
  refine ⟨s₁, k₁, m₀, hb₁, ?_, hleast, hscale⟩
  intro s' k' m' hd hb'
  exact hmin m' (op114_n3_descent_lt hd) ⟨s', k', hb'⟩

/-- **DESCENT BY MINIMALITY IS EXACTLY RESIDUAL TERMINATION**: "every counterexample chart has a counterexample
descendant" (with the well-foundedness above) excludes every counterexample chart, and conversely. -/
-- LABEL: NEW (`op114_n3_minimal_bad_chart`)
theorem op114_n3_termination_iff_every_bad_chart_descends :
    GSTResidualOmegaTermination ↔
      ∀ s k m, op114_n3_bad_chart s k m →
        ∃ s' k' m', op114_n3_descent s k m s' k' m' ∧ op114_n3_bad_chart s' k' m' := by
  constructor
  · intro hT s k m hb
    exact absurd hb.2.2.2.2.2.2
      (hT s k m hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1)
  · intro hdesc s k m hs hk hm hm3 hnc hw hbad
    obtain ⟨s₀, k₀, m₀, hb₀, hmin, -, -⟩ :=
      op114_n3_minimal_bad_chart ⟨s, k, m, hs, hk, hm, hm3, hnc, hw, hbad⟩
    obtain ⟨s', k', m', hd, hb'⟩ := hdesc s₀ k₀ m₀ hb₀
    exact hmin s' k' m' hd hb'

/-- **A DESCENT STEP KILLS THE LOWER ORBIT WHEN THE CHILD GATE IS VISIBLE**: if the upper chart's child gate
sits at index `j ≥ k'`, the lower chart's orbit (cut `k'`) reads it and is not complete-bad. -/
-- LABEL: NEW (`gst_omega_parent_projection` L6925 × `gst_omega_gate_polynomial_zero_iff` L6943 × the descent order)
theorem op114_n3_descent_visible_gate {s k m s' k' m' j : Nat} (hd : op114_n3_descent s k m s' k' m')
    (hs : 1 ≤ s) (hj : j ∈ GSTOmegaChildZeroSet s k m) (hkj : k' ≤ j) :
    ¬ GSTOmegaInfiniteBadTrace s' k' m' := by
  obtain ⟨rfl, hk', hm', hm'1, hm'3⟩ := hd
  have hs' : 1 ≤ s + k := by omega
  have hjc := (op114_n3_child_zero_iff s k m j).1 hj
  have hnav : gstNavigationConstant (s + k) m = gstNavigationConstant (s + k) (1 + 3^k' * m') := by rw [hm']
  have hproj := gst_omega_parent_projection (s + k) k' m' (j - k') hs'
  have hadd : k' + (j - k') = j := by omega
  rw [hadd, ← hnav, hjc.1] at hproj
  rcases hjc.2 with hc | hc <;> rw [hc] at hproj
  · intro hbad
    exact hbad (j - k') ((gst_omega_gate_polynomial_zero_iff _).2 ⟨hproj.1.symm, Or.inl hproj.2.symm⟩)
  · intro hbad
    exact hbad (j - k') ((gst_omega_gate_polynomial_zero_iff _).2 ⟨hproj.1.symm, Or.inr hproj.2.symm⟩)

/-! ## §4 The exact guard, the forbidden remainder and its physical position -/

/-- **THE EXACT GUARD** Navigation returns at depth `j`: the Ω∞ zero-set membership (L7009). -/
-- LABEL: NEW (definition)
def op114_n3_guard (s k m j : Nat) : Prop := GSTOmegaGatePolynomial (gstOmega s k m j) = 0

-- LABEL: RESTATEMENT of `gst_omega_gate_polynomial_zero_iff` (L6943)
theorem op114_n3_guard_iff_happy (s k m j : Nat) :
    op114_n3_guard s k m j ↔
      (gstOmega s k m j).parentDigit = 2 ∧
        ((gstOmega s k m j).parentCarry = 0 ∨ (gstOmega s k m j).parentCarry = 3) :=
  gst_omega_gate_polynomial_zero_iff _

/-- The parent carry of a residual orbit is a genuine carry (`< 4`). -/
-- LABEL: NEW (`gst_omega_parent_projection` × `gstCarry_lt_four` L4889)
theorem op114_n3_parentCarry_lt_four (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (gstOmega s k m j).parentCarry < 4 := by
  rw [← (gst_omega_parent_projection s k m j hs).2]
  exact gstCarry_lt_four _ _ (by omega)

/-- **THE GUARD IS THE SURVIVE EVENT** of the orbit at depth `j` (the microgate `C + 4·d`, L4874). -/
-- LABEL: NEW (`gst_omega_event_survive_iff_raw` L8044 + the carry bound)
theorem op114_n3_guard_iff_survive (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    op114_n3_guard s k m j ↔ gstOmegaEvent s k m j = GSTOmegaEvent.survive := by
  have hcar := op114_n3_parentCarry_lt_four s k m j hs hk
  rw [op114_n3_guard_iff_happy, gstOmegaEvent, gst_omega_event_survive_iff_raw]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    unfold gstOmegaParentOutputDigit gstOutputDigit
    rcases h2 with h | h <;> rw [h1, h] <;> rfl
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    unfold gstOmegaParentOutputDigit gstOutputDigit at h2
    rw [h1] at h2
    omega

/-- **THE PHYSICAL POSITION**: the guard at depth `j` is the Happy cell of the actual parent Navigation Constant
at row `k + j`; rows below `k` are not read by the orbit. -/
-- LABEL: NEW (`gst_omega_parent_projection` L6925)
theorem op114_n3_guard_iff_parent_row (s k m j : Nat) (hs : 1 ≤ s) :
    op114_n3_guard s k m j ↔
      gstDigit (gstNavigationConstant s (1 + 3^k * m)) (k + j) = 2 ∧
        (gstCarry (gstNavigationConstant s (1 + 3^k * m)) (k + j) = 0 ∨
          gstCarry (gstNavigationConstant s (1 + 3^k * m)) (k + j) = 3) := by
  have hproj := gst_omega_parent_projection s k m j hs
  rw [op114_n3_guard_iff_happy]
  exact ⟨fun h => ⟨hproj.1.trans h.1,
           h.2.elim (fun e => Or.inl (hproj.2.trans e)) (fun e => Or.inr (hproj.2.trans e))⟩,
         fun h => ⟨hproj.1.symm.trans h.1,
           h.2.elim (fun e => Or.inl (hproj.2.symm.trans e)) (fun e => Or.inr (hproj.2.symm.trans e))⟩⟩

/-- **THE GUARD IS A READOUT, NOT A SOURCE** (HH:20): it fires at some depth iff the orbit is not complete-bad,
iff the parent has a Navigation witness at or above the cut. -/
-- LABEL: RESTATEMENT of `gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty` (L7040) and `gst_omega_gate_zero_closes_parent` (L6973)
theorem op114_n3_guard_is_readout (s k m : Nat) :
    (∃ j, op114_n3_guard s k m j) ↔ ¬ GSTOmegaInfiniteBadTrace s k m := by
  rw [gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, hj⟩⟩

-- LABEL: RESTATEMENT of `gst_omega_gate_zero_closes_parent` (L6973)
theorem op114_n3_guard_fires_closes_parent (s k m : Nat) (hs : 1 ≤ s) (h : ∃ j, op114_n3_guard s k m j) :
    GSTNavigationWitness (gstNavigationConstant s (1 + 3^k * m)) :=
  gst_omega_gate_zero_closes_parent s k m hs h

/-- Proving that the guard fires on every open chart with a child witness IS residual termination. -/
-- LABEL: NEW (`op114_n3_guard_is_readout`)
theorem op114_n3_termination_iff_guard_fires :
    GSTResidualOmegaTermination ↔
      ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
        GSTNavigationWitness (gstNavigationConstant (s+k) m) → ∃ j, op114_n3_guard s k m j := by
  constructor
  · intro hT s k m hs hk hm hm3 hnc hw
    exact (op114_n3_guard_is_readout s k m).2 (hT s k m hs hk hm hm3 hnc hw)
  · intro h s k m hs hk hm hm3 hnc hw hbad
    exact (op114_n3_guard_is_readout s k m).1 (h s k m hs hk hm hm3 hnc hw) hbad

/-- The seed the remainder injects at the cut row is the orbit's parent carry at depth 0. -/
-- LABEL: NEW (definitional: `gstAffineMulCarry 4 δ X 0 = δ`)
theorem op114_n3_cut_carry (s k m : Nat) : (gstOmega s k m 0).parentCarry = (4 * (c s % 3^k)) / 3^k := by
  show gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s + k) m) 0 = _
  unfold gstAffineMulCarry
  rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero, Nat.div_one]

/-- **THE FORBIDDEN REMAINDER AT ITS PHYSICAL POSITION**: the remainder `c s % 3^k` enters the parent at the
cut row `k` as the seed `(4 · remainder) / 3^k`; when that seed is `1` or `2` (an ALT− row) the cut row is
never a Happy cell, whatever the origin `m`. -/
-- LABEL: NEW (`op114_n3_guard_iff_happy` + `op114_n3_cut_carry`)
theorem op114_n3_cut_row_forbidden (s k m : Nat)
    (hseed : (4 * (c s % 3^k)) / 3^k = 1 ∨ (4 * (c s % 3^k)) / 3^k = 2) :
    ¬ op114_n3_guard s k m 0 := by
  rw [op114_n3_guard_iff_happy]
  rintro ⟨-, h | h⟩ <;> rw [op114_n3_cut_carry] at h <;>
    rcases hseed with hs | hs <;> rw [hs] at h <;> exact absurd h (by decide)

/-- **THE `s = 1` TABLE**: the remainder is `1` at `k = 1` and `7` at `k ∈ {2, 3}`; its seed is `1, 3, 1`
at `k = 1, 2, 3` and `0` for `k ≥ 4`.  Hence the cut-row guard is FORBIDDEN at `(s = 1, k ∈ {1, 3})` for
every origin, and at `k = 2` it reduces to "the first tail digit is two". -/
-- LABEL: NEW (QW4 `op114_qw4_seed_k_one` L251, `op114_qw4_seed_k_two` L255, `op114_qw4_s1_offset_seed_k_ge_four` L260; `c 1 % 3^3 = 7` by decide)
theorem op114_n3_s1_cut_row_table (k m : Nat) :
    ¬ op114_n3_guard 1 1 m 0 ∧ ¬ op114_n3_guard 1 3 m 0 ∧
    (op114_n3_guard 1 2 m 0 ↔ (gstOmega 1 2 m 0).parentDigit = 2) ∧
    ∀ _hk : 4 ≤ k, (gstOmega 1 k m 0).parentCarry = 0 := by
  refine ⟨op114_n3_cut_row_forbidden 1 1 m (Or.inl (op114_qw4_seed_k_one 1 (by omega))), ?_, ?_, ?_⟩
  ·     exact op114_n3_cut_row_forbidden 1 3 m (Or.inl (by decide))
  · rw [op114_n3_guard_iff_happy, op114_n3_cut_carry, op114_qw4_seed_k_two 1 (by omega)]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inr rfl⟩⟩
  · intro _hk
    rw [op114_n3_cut_carry, (op114_qw4_s1_offset_seed_k_ge_four k _hk).2]

/-! ## §5 INFINITY and residual termination: the exact ledger -/

/-- **THE MISSING LINK**: no closed origin carries a complete-bad orbit. -/
-- LABEL: NEW (definition; SZ1 L91 `sz1ClosedBad`)
def op114_n3_closed_bad : Prop :=
  ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → GSTOriginClosed s k (m % 3) → ¬ GSTOmegaInfiniteBadTrace s k m

-- LABEL: RESTATEMENT of MY9 `my9_infinity_iff_not_bad` (L175)
theorem op114_n3_infinity_iff_not_bad (s k m : Nat) : my9INFINITY s k m ↔ ¬ GSTOmegaInfiniteBadTrace s k m :=
  my9_infinity_iff_not_bad s k m

/-- **THE CHILD WITNESS IS A THEOREM OF TERMINATION** (monolith L7066 × L6013): on every residual chart the
child `Nav (s+k, m)` has a Navigation witness. -/
-- LABEL: RESTATEMENT of SZ1 `sz1_termination_to_child_witness` (L274), re-proved from L7066 × L6013
theorem op114_n3_child_witness_of_termination (hT : GSTResidualOmegaTermination) (s k m : Nat) (hs : 1 ≤ s)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) : GSTNavigationWitness (gstNavigationConstant (s + k) m) :=
  gst_navigation_witness_all_of_residual (gst_residual_navigation_lift_of_omega_termination hT) (s + k) m
    (by omega) hm hm3 (Or.inl (by omega))

/-- **INFINITY FOR ALL CHARTS IS UNCONDITIONAL TERMINATION**, which is the named law plus the closed origins. -/
-- LABEL: NEW (MY9 `my9_infinity_all_iff_URT` L261 × the definitions; SZ1 L287 `sz1_urt_iff_termination_and_closed`)
theorem op114_n3_infinity_all_iff_termination_and_closed :
    (∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → my9INFINITY s k m) ↔
      GSTResidualOmegaTermination ∧ op114_n3_closed_bad := by
  rw [my9_infinity_all_iff_URT]
  constructor
  · intro h
    exact ⟨my9_URT_implies_termination h, fun s k m _ _ _ _ _ => h s k m (by omega) (by omega) (by omega) (by omega)⟩
  · rintro ⟨hT, hC⟩ s k m hs hk hm hm3
    by_cases hc : GSTOriginClosed s k (m % 3)
    · exact hC s k m hs hk hm hm3 hc
    · exact hT s k m hs hk hm hm3 hc (op114_n3_child_witness_of_termination hT s k m hs hk hm hm3)

/-- **INFINITY ON EVERY OPEN CHART FOLLOWS FROM THE NAMED LAW ALONE** (no child witness needed). -/
-- LABEL: NEW (`op114_n3_child_witness_of_termination` × MY9 `my9_infinity_of_termination` L343)
theorem op114_n3_infinity_of_termination_open (hT : GSTResidualOmegaTermination) (s k m : Nat) (hs : 1 ≤ s)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) (hnc : ¬ GSTOriginClosed s k (m % 3)) :
    my9INFINITY s k m :=
  my9_infinity_of_termination hT s k m hs hk hm hm3 hnc (op114_n3_child_witness_of_termination hT s k m hs hk hm hm3)

/-- **THE SHARP LEDGER**: INFINITY on all open charts ⟺ residual termination; the step from there to INFINITY
on ALL charts is exactly `op114_n3_closed_bad`, which nothing in the repository proves. -/
-- LABEL: NEW
theorem op114_n3_infinity_open_iff_termination :
    (∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) → my9INFINITY s k m) ↔
      GSTResidualOmegaTermination := by
  constructor
  · intro h s k m hs hk hm hm3 hnc hw hbad
    exact (op114_n3_infinity_iff_not_bad s k m).1 (h s k m hs hk hm hm3 hnc) hbad
  · intro hT s k m hs hk hm hm3 hnc
    exact op114_n3_infinity_of_termination_open hT s k m hs hk hm hm3 hnc

/-- The paid direction: INFINITY on all charts gives the named law and the closed origins. -/
-- LABEL: NEW
theorem op114_n3_termination_of_infinity_all (h : ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → my9INFINITY s k m) :
    GSTResidualOmegaTermination ∧ op114_n3_closed_bad :=
  (op114_n3_infinity_all_iff_termination_and_closed).1 h
#print axioms op114_n3_gstDigit_eq_digit3
#print axioms op114_n3_packet_iff_my49
#print axioms op114_n3_deficit_eq_defc
#print axioms op114_n3_mod_pair
#print axioms op114_n3_packet_shared_deficit
#print axioms op114_n3_three_dvd_pow
#print axioms op114_n3_packet_row_residue
#print axioms op114_n3_two_pow_mod_three
#print axioms op114_n3_mul_not_div_three
#print axioms op114_n3_deficit_not_div_three
#print axioms op114_n3_residue_pair
#print axioms op114_n3_packet_row_all_times
#print axioms op114_n3_packet_law
#print axioms op114_n3_packet_row_before_wrap
#print axioms op114_n3_carry2_eq
#print axioms op114_n3_carry2_lt_two
#print axioms op114_n3_event_survive_iff
#print axioms op114_n3_event_destroy_iff
#print axioms op114_n3_live_event
#print axioms op114_n3_pow_succ_mul
#print axioms op114_n3_life_survives_edge
#print axioms op114_n3_life_first_destroy
#print axioms op114_n3_packet_peeling
#print axioms op114_n3_exhibit_1024
#print axioms op114_n3_child_zero_iff
#print axioms op114_n3_witness_of_child_zero
#print axioms op114_n3_witness_of_residue_two
#print axioms op114_n3_next_exit_iff_child_witness
#print axioms op114_n3_regen_branch_of_termination
#print axioms op114_n3_descent_lt
#print axioms op114_n3_descent_certificate
#print axioms op114_n3_least_of_exists
#print axioms op114_n3_minimal_bad_chart
#print axioms op114_n3_termination_iff_every_bad_chart_descends
#print axioms op114_n3_descent_visible_gate
#print axioms op114_n3_guard_iff_happy
#print axioms op114_n3_parentCarry_lt_four
#print axioms op114_n3_guard_iff_survive
#print axioms op114_n3_guard_iff_parent_row
#print axioms op114_n3_guard_is_readout
#print axioms op114_n3_guard_fires_closes_parent
#print axioms op114_n3_termination_iff_guard_fires
#print axioms op114_n3_cut_carry
#print axioms op114_n3_cut_row_forbidden
#print axioms op114_n3_s1_cut_row_table
#print axioms op114_n3_infinity_iff_not_bad
#print axioms op114_n3_child_witness_of_termination
#print axioms op114_n3_infinity_all_iff_termination_and_closed
#print axioms op114_n3_infinity_of_termination_open
#print axioms op114_n3_infinity_open_iff_termination
#print axioms op114_n3_termination_of_infinity_all

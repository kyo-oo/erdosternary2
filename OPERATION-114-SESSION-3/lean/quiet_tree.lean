import spine

/-!
quiet_tree.lean — the quiet-exponent tree at EVERY depth (Operation 114, Command).

Lean 4.33.0-rc2 core only (plus `spine.lean`, same toolchain). No sorry, no admit, no new axiom,
no native_decide.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.
`quietN n r` : the low n ternary digits of `4 ^ r` contain no 2.

Level n + 1 of the tree is the set of residue classes r mod 3 ^ n with `quietN (n + 1) r`.
This file proves, for every n:
  * lifting r by t * 3 ^ n (t = 0, 1, 2) leaves columns 0..n unchanged and advances column n + 1
    by exactly t (the odometer law), so exactly two of the three lifts stay quiet (branching law);
  * exactly 2 ^ n residue classes mod 3 ^ n survive below column n + 1, and they are pairwise
    distinct — the quiet tree is a full binary tree.
`residue_kills.lean` verifies this by kernel evaluation only for depths 5..10; here it is a theorem
for every depth.
-/

set_option maxHeartbeats 1000000

/-! ### Lifts of a residue class -/

/-- Lift a residue class r mod 3 ^ n to level n + 2 by the digit t. -/
def lift (n r t : Nat) : Nat := r + t * 3 ^ n

/-- The low n ternary digits of `4 ^ r` contain no 2. -/
def quietN (n r : Nat) : Prop := ∀ q, q < n → d q (4 ^ r) ≠ 2

/-- How a lift of r is written as a power: 4 ^ (r + t * 3 ^ n) = 4 ^ r * (1 + 3 ^ (n+1) * e n) ^ t. -/
theorem lift_eq (n r t : Nat) : 4 ^ (lift n r t) = 4 ^ r * (1 + 3 ^ (n + 1) * e n) ^ t := by
  rw [lift, Nat.pow_add, Nat.mul_comm t (3 ^ n), Nat.pow_mul, pow4_3s_eq]

/-- The three lifts of r, kept when column n + 1 stays free of 2. -/
def lifts (n r : Nat) : List Nat :=
  (List.range 3).filter (fun t => d (n + 1) (4 ^ (lift n r t)) != 2)

/-- Column p of a number plus a multiple of 3 ^ p. -/
theorem digit_add_shift (p a m : Nat) : d p (a + 3 ^ p * m) = (d p a + m) % 3 := by
  unfold d
  rw [Nat.add_mul_div_left _ _ (three_pow_pos p)]
  omega

theorem digit_lt (p x : Nat) : d p x < 3 := by
  unfold d
  exact Nat.mod_lt _ (by decide)

/-! ### The two lift laws -/

/-- Column 0 of a power of 4 is always 1. -/
theorem digit_zero_pow4 (r : Nat) : d 0 (4 ^ r) = 1 := by
  unfold d
  rw [Nat.pow_zero, Nat.div_one, pow4_mod_three]

/-- Lifting leaves columns 0..n unchanged. -/
theorem digits_lift (n r t : Nat) {p : Nat} (hp : p ≤ n) :
    d p (4 ^ (lift n r t)) = d p (4 ^ r) := by
  obtain ⟨c, hc⟩ := binom_quad (3 ^ (n + 1) * e n) t
  have hsplit : 4 ^ r * (1 + t * (3 ^ (n + 1) * e n) + (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * q t
        + (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * c)
      = 4 ^ r + 3 ^ (n + 1) * (4 ^ r * (t * e n + e n * (3 ^ (n + 1) * e n) * q t
          + e n * ((3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n)) * c)) := by
    nring
  apply digit_eq_of_mod (k := n + 1) (p := p) (by omega)
  rw [lift_eq, hc, hsplit, Nat.add_mul_mod_self_left]

/-- The odometer law: lifting r by t advances column n + 1 by exactly t (mod 3). -/
theorem odometer (n r t : Nat) :
    d (n + 1) (4 ^ (lift n r t)) = (d (n + 1) (4 ^ r) + t) % 3 := by
  obtain ⟨c, hc⟩ := binom_quad (3 ^ (n + 1) * e n) t
  -- the terms of order at least 2 in x = 3 ^ (n+1) * e n are multiples of 3 ^ (n + 2)
  have hxx : 3 ^ (n + 2) ∣ (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) := by
    have hpow : (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) = 3 ^ (n + 1) * 3 ^ (n + 1) * (e n * e n) := by
      nring
    rw [hpow, ← Nat.pow_add]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega)) _
  have hxxx : 3 ^ (n + 2) ∣ (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) := by
    have hpow : (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n)
        = 3 ^ (n + 1) * 3 ^ (n + 1) * 3 ^ (n + 1) * (e n * e n * e n) := by
      nring
    have hpow2 : 3 ^ (n + 1) * 3 ^ (n + 1) * 3 ^ (n + 1) = 3 ^ ((n + 1) + (n + 1) + (n + 1)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
    rw [hpow, hpow2]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega)) _
  have hq : 3 ^ (n + 2) ∣ 4 ^ r * ((3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * q t
      + (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * c) :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_add (Nat.dvd_mul_right_of_dvd hxx _)
      (Nat.dvd_mul_right_of_dvd hxxx _)) _
  obtain ⟨z, hz⟩ := hq
  have hid : 4 ^ r * (1 + t * (3 ^ (n + 1) * e n) + (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * q t
        + (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * c)
      = (4 ^ r + 3 ^ (n + 1) * (4 ^ r * t * e n))
        + 4 ^ r * ((3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * q t
          + (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * (3 ^ (n + 1) * e n) * c) := by
    nring
  have h1 : d (n + 1) (4 ^ (lift n r t))
      = d (n + 1) (4 ^ r + 3 ^ (n + 1) * (4 ^ r * t * e n)) := by
    apply digit_eq_of_mod (k := n + 2) (p := n + 1) (by omega)
    rw [lift_eq, hc, hid, hz, Nat.add_mul_mod_self_left]
  rw [h1, digit_add_shift]
  have hmod : 4 ^ r * t * e n % 3 = t % 3 := by
    rw [Nat.mul_mod (4 ^ r * t) (e n) 3, Nat.mul_mod (4 ^ r) t 3, pow4_mod_three, e_mod_three]
    simp
  omega

/-! ### The branching law -/

/-- For any c < 3, exactly two of c, c + 1, c + 2 (mod 3) differ from 2. -/
theorem filter_two_of_three (c : Nat) (hc : c < 3) :
    ((List.range 3).filter (fun t => (c + t) % 3 != 2)).length = 2 := by
  match c, hc with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide

/-- Exactly two of the three lifts of any class keep column n + 1 free of 2. -/
theorem lifts_length (n r : Nat) : (lifts n r).length = 2 := by
  unfold lifts
  have h : (fun t => d (n + 1) (4 ^ (lift n r t)) != 2) = (fun t => (d (n + 1) (4 ^ r) + t) % 3 != 2) :=
    funext fun t => by rw [odometer]
  rw [h]
  exact filter_two_of_three _ (digit_lt _ _)

/-! ### Membership of a lift -/

/-- The lifted residues of r (mod 3 ^ n) that stay quiet at column n + 1. -/
def liftRes (n r : Nat) : List Nat := (lifts n r).map (lift n r)

theorem liftRes_length (n r : Nat) : (liftRes n r).length = 2 := by
  unfold liftRes
  rw [List.length_map]
  exact lifts_length n r

theorem liftRes_mem (n r x : Nat) :
    x ∈ liftRes n r ↔ ∃ t, t < 3 ∧ x = lift n r t ∧ d (n + 1) (4 ^ x) ≠ 2 := by
  unfold liftRes
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨ht3, htest⟩ := List.mem_filter.mp ht
    refine ⟨t, List.mem_range.mp ht3, hx.symm, ?_⟩
    rw [← hx]
    simpa using htest
  · rintro ⟨t, ht3, hx, htest⟩
    refine ⟨t, List.mem_filter.mpr ⟨List.mem_range.mpr ht3, ?_⟩, hx.symm⟩
    rw [← hx]
    simpa using htest

/-- Quietness of a lift splits into quietness of the class and the new column. -/
theorem quiet_lift_iff (n r t : Nat) :
    quietN (n + 2) (lift n r t) ↔ quietN (n + 1) r ∧ d (n + 1) (4 ^ (lift n r t)) ≠ 2 := by
  constructor
  · intro h
    refine ⟨?_, h (n + 1) (by omega)⟩
    intro q hq
    rw [← digits_lift n r t (show q ≤ n by omega)]
    exact h q (by omega)
  · rintro ⟨h1, h2⟩ q hq
    by_cases hqn : q = n + 1
    · subst hqn; exact h2
    · rw [digits_lift n r t (show q ≤ n by omega)]
      exact h1 q (by omega)

/-- A lift determines its class and its digit. -/
theorem lift_inj (n r t r' t' : Nat) (hr : r < 3 ^ n) (hr' : r' < 3 ^ n)
    (h : lift n r t = lift n r' t') : r = r' ∧ t = t' := by
  have hmod : r % 3 ^ n = r' % 3 ^ n := by
    have hh := congrArg (fun z => z % 3 ^ n) h
    dsimp [lift] at hh
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hh
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at hmod
  refine ⟨hmod, ?_⟩
  have ht2 : t * 3 ^ n = t' * 3 ^ n := by dsimp [lift] at h; omega
  exact Nat.eq_of_mul_eq_mul_right (three_pow_pos n) ht2

/-! ### Generic list lemmas -/

theorem nodup_filter {α : Type} (p : α → Bool) : ∀ (l : List α), l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    rw [List.filter_cons]
    by_cases hp : p a = true
    · rw [if_pos hp, List.nodup_cons]
      exact ⟨fun hmem => (List.nodup_cons.mp h).1 (List.mem_filter.mp hmem).1, ih (List.nodup_cons.mp h).2⟩
    · rw [if_neg hp]
      exact ih (List.nodup_cons.mp h).2

theorem nodup_flatMap {α β : Type} (f : α → List β) : ∀ (l : List α), l.Nodup →
    (∀ a ∈ l, (f a).Nodup) →
    (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, ∀ y ∈ f b, x ≠ y) →
    (l.flatMap f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a l ih =>
    intro hl hf hd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ?_, ?_⟩
    · refine ih (List.nodup_cons.mp hl).2 (fun b hb => hf b (by simp [hb])) ?_
      intro b hb c hc hbc x hx y hy
      exact hd b (by simp [hb]) c (by simp [hc]) hbc x hx y hy
    · intro x hx y hy
      obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy
      refine hd a (by simp) b (by simp [hb]) (fun h => (List.nodup_cons.mp hl).1 (h ▸ hb)) x hx y hyb

theorem sum_map_const {α : Type} (f : α → Nat) (c : Nat) : ∀ (l : List α), (∀ a ∈ l, f a = c) →
    (List.map f l).sum = l.length * c := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    rw [List.map_cons, List.sum_cons, List.length_cons, h a (by simp),
      ih (fun b hb => h b (by simp [hb])), Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _

/-- Two duplicate-free lists with the same members have the same length. -/
theorem length_eq_of_mem {α : Type} (l₁ : List α) : ∀ l₂ : List α, l₁.Nodup → l₂.Nodup →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.length = l₂.length := by
  induction l₁ with
  | nil =>
    intro l₂ _ h₂ h
    cases l₂ with
    | nil => rfl
    | cons a l => exact absurd ((h a).mpr (by simp)) (by simp)
  | cons a l ih =>
    intro l₂ h₁ h₂ h
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ((h a).mp (by simp))
    obtain ⟨hs, hat, hdisj⟩ := List.nodup_append.mp h₂
    have hst : (s ++ t).Nodup := by
      rw [List.nodup_append]
      exact ⟨hs, (List.nodup_cons.mp hat).2, fun x hx y hy => hdisj x hx y (by simp [hy])⟩
    have hmem : ∀ x, x ∈ l ↔ x ∈ s ++ t := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        constructor
        · intro hxl
          exact absurd hxl (List.nodup_cons.mp h₁).1
        · intro hxs
          rcases List.mem_append.mp hxs with h | h
          · exact ((hdisj x h) x (by simp) rfl).elim
          · exact ((List.nodup_cons.mp hat).1 h).elim
      · have hx := h x
        rw [List.mem_cons, List.mem_append, List.mem_cons] at hx
        rw [List.mem_append]
        simp only [hxa, false_or] at hx
        exact hx
    rw [List.length_cons, List.length_append, List.length_cons]
    have hlen := ih (s ++ t) (List.nodup_cons.mp h₁).2 hst hmem
    rw [List.length_append] at hlen
    omega

theorem nodup_map_of_inj {α β : Type} (f : α → β) : ∀ (l : List α), l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
    intro hl hinj
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.nodup_cons.mp hl).2 (fun b hb c hc => hinj b (by simp [hb]) c (by simp [hc]))⟩
    intro hmem
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hmem
    exact (List.nodup_cons.mp hl).1 (hinj a (by simp) b (by simp [hb]) hba.symm ▸ hb)

/-! ### The survivor tree -/

/-- The residue classes mod 3 ^ n that stay quiet below column n + 1 (index n + 1); index 0 is unused. -/
def surv : Nat → List Nat
  | 0 => [0]
  | 1 => [0]
  | n + 2 => (surv (n + 1)).flatMap (liftRes n)

theorem surv_succ (n : Nat) : surv (n + 2) = (surv (n + 1)).flatMap (liftRes n) := rfl

theorem surv_mem (n : Nat) : ∀ x, x ∈ surv (n + 1) ↔ x < 3 ^ n ∧ quietN (n + 1) x := by
  induction n with
  | zero =>
    intro x
    rw [show surv 1 = [0] from rfl, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨by simp, fun q hq => by rw [Nat.lt_one_iff.mp hq, digit_zero_pow4]; decide⟩
    · rintro ⟨hx, _⟩
      rw [Nat.pow_zero, Nat.lt_one_iff] at hx
      exact hx
  | succ n ih =>
    have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    intro x
    rw [surv_succ]
    constructor
    · intro hx
      obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hx
      obtain ⟨t, ht, rfl, hne⟩ := (liftRes_mem n r x).mp hxr
      obtain ⟨hr_lt, hr_q⟩ := (ih r).mp hr
      refine ⟨?_, ?_⟩
      · rw [hpow]
        dsimp [lift]
        have hmul : 3 ^ n * t < 3 ^ n * 3 := Nat.mul_lt_mul_of_pos_left ht (three_pow_pos n)
        rw [Nat.mul_comm t (3 ^ n)]
        have hle : 3 ^ n * t ≤ 3 ^ n * 2 := Nat.mul_le_mul_left _ (show t ≤ 2 by omega)
        omega
      · rw [quiet_lift_iff]
        exact ⟨hr_q, hne⟩
    · rintro ⟨hx, hq⟩
      rw [hpow] at hx
      have hsplit : 3 ^ n * (x / 3 ^ n) + x % 3 ^ n = x := Nat.div_add_mod x (3 ^ n)
      have hrlt : x % 3 ^ n < 3 ^ n := Nat.mod_lt x (three_pow_pos n)
      have htl : x / 3 ^ n < 3 := by
        rcases Nat.lt_or_ge (x / 3 ^ n) 3 with h | h
        · exact h
        · exfalso
          have hle : 3 ^ n * 3 ≤ 3 ^ n * (x / 3 ^ n) := Nat.mul_le_mul_left _ h
          omega
      have hlift : x = lift n (x % 3 ^ n) (x / 3 ^ n) := by
        dsimp [lift]
        have hsplit' : x / 3 ^ n * 3 ^ n + x % 3 ^ n = x := by
          rw [Nat.mul_comm]
          exact hsplit
        omega
      revert hsplit hrlt htl hlift
      generalize hxr : x % 3 ^ n = r
      generalize hxt : x / 3 ^ n = t
      intro hsplit hrlt htl hlift
      subst hlift
      have hrq : quietN (n + 1) r := by
        intro q hq'
        rw [← digits_lift n r t (show q ≤ n by omega)]
        exact hq q (by omega)
      exact List.mem_flatMap.mpr ⟨r, (ih r).mpr ⟨hrlt, hrq⟩,
        (liftRes_mem n r (lift n r t)).mpr ⟨t, htl, rfl, hq (n + 1) (by omega)⟩⟩


theorem surv_length (n : Nat) : (surv (n + 1)).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [surv_succ, List.length_flatMap, sum_map_const _ 2 _ (fun a _ => liftRes_length n a), ih,
      Nat.pow_succ]

theorem surv_nodup (n : Nat) : (surv (n + 1)).Nodup := by
  induction n with
  | zero => rw [show surv 1 = [0] from rfl]; decide
  | succ n ih =>
    rw [surv_succ]
    refine nodup_flatMap _ _ ih (fun a ha => ?_) ?_
    · unfold liftRes
      apply nodup_map_of_inj
      · exact nodup_filter _ _ List.nodup_range
      · intro t _ t' _ h
        obtain ⟨ha_lt, -⟩ := (surv_mem n a).mp ha
        exact (lift_inj n a t a t' ha_lt ha_lt h).2
    intro a ha b hb hab x hx y hy
    obtain ⟨t, ht, rfl, -⟩ := (liftRes_mem n a x).mp hx
    obtain ⟨t', ht', hy', -⟩ := (liftRes_mem n b y).mp hy
    obtain ⟨ha_lt, -⟩ := (surv_mem n a).mp ha
    obtain ⟨hb_lt, -⟩ := (surv_mem n b).mp hb
    intro hxy
    obtain ⟨rfl, rfl⟩ := lift_inj n a t b t' ha_lt hb_lt (hxy.trans hy')
    exact hab rfl

/-! ### The count of quiet classes at every depth -/

/-- Boolean form of `quietN`. -/
def quietB (n r : Nat) : Bool := (List.range n).all (fun q => d q (4 ^ r) != 2)

theorem quietB_iff (n r : Nat) : quietB n r = true ↔ quietN n r := by
  simp [quietB, quietN, List.all_eq_true]

/-- THEOREM (all depths): exactly 2 ^ n residue classes mod 3 ^ n have no digit 2 in the low n + 1
columns of their power of 4. -/
theorem quiet_classes_count (n : Nat) :
    ((List.range (3 ^ n)).filter (fun r => quietB (n + 1) r)).length = 2 ^ n := by
  refine Eq.trans (?_ : _ = (surv (n + 1)).length) (surv_length n)
  apply length_eq_of_mem
  · exact nodup_filter _ _ List.nodup_range
  · exact surv_nodup n
  · intro x
    rw [List.mem_filter, List.mem_range, quietB_iff]
    exact (surv_mem n x).symm

/-! ### Audit -/

#print axioms digits_lift
#print axioms odometer
#print axioms lifts_length
#print axioms surv_mem
#print axioms surv_length
#print axioms surv_nodup
#print axioms quiet_classes_count

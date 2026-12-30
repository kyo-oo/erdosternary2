/-! ## 10. The number of surviving classes at a level: 2^n -/

/-- Generic list lemmas (core Lean; the same statements as the Command's quiet_tree.lean). -/
theorem op114_pc_nodup_filterS {α : Type} (p : α → Bool) : ∀ (l : List α), l.Nodup → (l.filter p).Nodup := by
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

theorem op114_pc_nodup_flatMapS {α β : Type} (f : α → List β) : ∀ (l : List α), l.Nodup →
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
      exact hd a (by simp) b (by simp [hb]) (fun h => (List.nodup_cons.mp hl).1 (h ▸ hb)) x hx y hyb

theorem op114_pc_sum_map_constS {α : Type} (f : α → Nat) (c : Nat) : ∀ (l : List α), (∀ a ∈ l, f a = c) →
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
theorem op114_pc_length_eq_of_memS {α : Type} (l₁ : List α) : ∀ l₂ : List α, l₁.Nodup → l₂.Nodup →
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

theorem op114_pc_nodup_map_of_injS {α β : Type} (f : α → β) : ∀ (l : List α), l.Nodup →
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

/-- The exponent of a lifted class, in odometer form. -/
theorem op114_pc_lift_exponentS (a s n β t : Nat) :
    a + 3^s * (β + t * 3^n) = (a + 3^s * β) + 3^(s + n) * t := by
  have h : 3^s * (t * 3^n) = 3^(s + n) * t := by
    rw [Nat.mul_comm t (3^n), ← Nat.mul_assoc, ← Nat.pow_add]
  rw [Nat.mul_add, h, Nat.add_assoc]

/-- The trits `t` of the class `β` whose lift keeps rows `0..s+n+1` quiet. -/
def op114_pc_liftsS (a s n β : Nat) : List Nat :=
  (List.range 3).filter (fun t => op114_pc_quietB (s + n + 2) (a + 3^s * (β + t * 3^n)))

/-- The lifted classes `β + t * 3^n` that survive. -/
def op114_pc_liftResS (a s n β : Nat) : List Nat :=
  (op114_pc_liftsS a s n β).map (fun t => β + t * 3^n)

theorem op114_pc_liftRes_memS (a s n β x : Nat) :
    x ∈ op114_pc_liftResS a s n β ↔
      ∃ t, t < 3 ∧ x = β + t * 3^n ∧ op114_pc_quiet_rowsS (s + n + 2) (a + 3^s * x) := by
  unfold op114_pc_liftResS op114_pc_liftsS
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨ht3, htest⟩ := List.mem_filter.mp ht
    refine ⟨t, List.mem_range.mp ht3, hx.symm, ?_⟩
    rw [← hx]
    exact (op114_pc_quietB_iffS _ _).mp htest
  · rintro ⟨t, ht3, hx, htest⟩
    refine ⟨t, List.mem_filter.mpr ⟨List.mem_range.mpr ht3, ?_⟩, hx.symm⟩
    refine (op114_pc_quietB_iffS _ _).mpr ?_
    rw [← hx]
    exact htest

/-- **The classes of level `s` below row `s+n+1` for the anchor `a`.** -/
def op114_pc_classesS (a s : Nat) : Nat → List Nat
  | 0 => [0]
  | n+1 => (op114_pc_classesS a s n).flatMap (op114_pc_liftResS a s n)

/-- **MEMBERSHIP.**  `x` is a class of level `s` below row `s+n+1` iff `x < 3^n` and the
level-`s` family member `a + 3^s * x` is quiet in rows `0..s+n`. -/
theorem op114_pc_classes_memS (a s : Nat) (ha : op114_pc_survivingS s a) (n : Nat) (x : Nat) :
    x ∈ op114_pc_classesS a s n ↔
      x < 3^n ∧ op114_pc_quiet_rowsS (s + n + 1) (a + 3^s * x) := by
  induction n generalizing x with
  | zero =>
    show x ∈ [0] ↔ x < 3^0 ∧ op114_pc_quiet_rowsS (s + 0 + 1) (a + 3^s * x)
    rw [List.mem_singleton]
    constructor
    · intro hx
      subst hx
      refine ⟨by simp, fun p hp => ?_⟩
      rw [Nat.mul_zero, Nat.add_zero]
      exact ha p hp
    · rintro ⟨hx, -⟩
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)
  | succ n ih =>
    show x ∈ (op114_pc_classesS a s n).flatMap (op114_pc_liftResS a s n) ↔ _
    constructor
    · intro hx
      obtain ⟨β, hβ, hxβ⟩ := List.mem_flatMap.mp hx
      obtain ⟨t, ht3, hxt, hq⟩ := (op114_pc_liftRes_memS a s n β x).mp hxβ
      obtain ⟨hβlt, hβq⟩ := (ih β).mp hβ
      refine ⟨?_, ?_⟩
      · have hpow : 3^(n+1) = 3^n * 3 := Nat.pow_succ 3 n
        rw [hpow, hxt, Nat.mul_comm t (3^n)]
        calc β + 3^n * t ≤ β + 3^n * 2 :=
              Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ ht3))
          _ < 3^n + 3^n * 2 := Nat.add_lt_add_right hβlt _
          _ = 3^n * 3 := by
              rw [show 3^n * 3 = 3^n * 2 + 3^n from Nat.mul_succ (3^n) 2]
              exact Nat.add_comm _ _
      · have hexp : a + 3^s * x = (a + 3^s * β) + 3^(s + n) * t := by
          rw [hxt]
          exact op114_pc_lift_exponentS a s n β t
        rw [hexp] at hq
        rw [hexp]
        refine (op114_pc_quiet_lift_iffS (s + n) (a + 3^s * β) t ht3).mpr ⟨hβq, ?_⟩
        intro hdead
        have h2 := hq (s + n + 1) (by omega)
        rw [op114_pc_anchor_odometerS (s + n) (a + 3^s * β) t] at h2
        have hd : gstDigitS (4^(a + 3^s * β)) (s + n + 1) < 3 := op114_pc_digit_ltS _ _
        omega
    · rintro ⟨hx, hq⟩
      have hrlt : x % 3^n < 3^n := Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 3))
      have hdm : 3^n * (x / 3^n) + x % 3^n = x := Nat.div_add_mod x (3^n)
      have htl : x / 3^n < 3 := by
        rcases Nat.lt_or_ge (x / 3^n) 3 with h | h
        · exact h
        · exfalso
          have hle : 3^n * 3 ≤ 3^n * (x / 3^n) := Nat.mul_le_mul_left _ h
          rw [Nat.pow_succ 3 n] at hx
          omega
      have hxt : x = x % 3^n + x / 3^n * 3^n := by
        have h' : x / 3^n * 3^n + x % 3^n = x := by rw [Nat.mul_comm]; exact hdm
        omega
      have hexp : a + 3^s * x = (a + 3^s * (x % 3^n)) + 3^(s + n) * (x / 3^n) := by
        calc a + 3^s * x = a + 3^s * (x % 3^n + x / 3^n * 3^n) :=
              congrArg (fun z => a + 3^s * z) hxt
          _ = (a + 3^s * (x % 3^n)) + 3^(s + n) * (x / 3^n) :=
              op114_pc_lift_exponentS a s n (x % 3^n) (x / 3^n)
      have hβq : op114_pc_quiet_rowsS (s + n + 1) (a + 3^s * (x % 3^n)) := by
        rw [hexp] at hq
        exact ((op114_pc_quiet_lift_iffS (s + n) (a + 3^s * (x % 3^n)) (x / 3^n) htl).mp hq).1
      refine List.mem_flatMap.mpr ⟨x % 3^n, (ih _).mpr ⟨hrlt, hβq⟩, ?_⟩
      exact (op114_pc_liftRes_memS a s n _ _).mpr ⟨x / 3^n, htl, hxt, hq⟩

theorem op114_pc_liftRes_lengthS (a s n β : Nat)
    (hβ : op114_pc_quiet_rowsS (s + n + 1) (a + 3^s * β)) :
    (op114_pc_liftResS a s n β).length = 2 := by
  unfold op114_pc_liftResS op114_pc_liftsS
  rw [List.length_map]
  have hfun : (fun t => op114_pc_quietB (s + n + 2) (a + 3^s * (β + t * 3^n)))
      = fun t => op114_pc_quietB (s + n + 2) ((a + 3^s * β) + 3^(s + n) * t) := by
    funext t
    rw [op114_pc_lift_exponentS]
  rw [hfun, op114_pc_lift_countS, if_pos]
  exact (op114_pc_quietB_iffS _ _).mpr hβ

/-- **COUNT.**  Exactly `2^n` classes of level `s` survive below row `s+n+1`. -/
theorem op114_pc_classes_lengthS (a s : Nat) (ha : op114_pc_survivingS s a) (n : Nat) :
    (op114_pc_classesS a s n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((op114_pc_classesS a s n).flatMap (op114_pc_liftResS a s n)).length = 2^(n+1)
    rw [List.length_flatMap, op114_pc_sum_map_constS _ 2 _ (fun β hβ => op114_pc_liftRes_lengthS a s n β
        ((op114_pc_classes_memS a s ha n β).mp hβ).2), ih, Nat.pow_succ]

theorem op114_pc_classes_nodupS (a s : Nat) (ha : op114_pc_survivingS s a) (n : Nat) :
    (op114_pc_classesS a s n).Nodup := by
  induction n with
  | zero => show ([0] : List Nat).Nodup; decide
  | succ n ih =>
    show ((op114_pc_classesS a s n).flatMap (op114_pc_liftResS a s n)).Nodup
    refine op114_pc_nodup_flatMapS _ _ ih (fun β hβ => ?_) ?_
    · unfold op114_pc_liftResS
      apply op114_pc_nodup_map_of_injS
      · exact op114_pc_nodup_filterS _ _ List.nodup_range
      · intro t _ t' _ h
        have hmul : t * 3^n = t' * 3^n := by omega
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3)) hmul
    · intro β hβ γ hγ hβγ x hx y hy
      obtain ⟨t, ht3, hxt, -⟩ := (op114_pc_liftRes_memS a s n β x).mp hx
      obtain ⟨t', ht3', hyt, -⟩ := (op114_pc_liftRes_memS a s n γ y).mp hy
      obtain ⟨hβlt, -⟩ := (op114_pc_classes_memS a s ha n β).mp hβ
      obtain ⟨hγlt, -⟩ := (op114_pc_classes_memS a s ha n γ).mp hγ
      intro hxy
      have heq : β + t * 3^n = γ + t' * 3^n := by rw [← hxt, ← hyt, hxy]
      have hmod := congrArg (fun z => z % 3^n) heq
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hβlt,
        Nat.mod_eq_of_lt hγlt] at hmod
      exact hβγ hmod

/-- **THE AMPLIFICATION COUNT.**  For an anchor quiet in rows `0..s`, exactly `2^n` classes
`β` modulo `3^n` of the level-`s` family `a + 3^s * β` keep rows `0..s+n` free of digit 2. -/
theorem op114_pc_amplification_countS (a s : Nat) (ha : op114_pc_survivingS s a) (n : Nat) :
    ((List.range (3^n)).filter (fun β => op114_pc_quietB (s + n + 1) (a + 3^s * β))).length = 2^n := by
  refine Eq.trans (?_ : _ = (op114_pc_classesS a s n).length) (op114_pc_classes_lengthS a s ha n)
  apply op114_pc_length_eq_of_memS
  · exact op114_pc_nodup_filterS _ _ List.nodup_range
  · exact op114_pc_classes_nodupS a s ha n
  · intro x
    rw [List.mem_filter, List.mem_range, op114_pc_quietB_iffS]
    exact (op114_pc_classes_memS a s ha n x).symm

#print axioms op114_pc_nodup_filterS
#print axioms op114_pc_nodup_flatMapS
#print axioms op114_pc_sum_map_constS
#print axioms op114_pc_length_eq_of_memS
#print axioms op114_pc_nodup_map_of_injS
#print axioms op114_pc_lift_exponentS
#print axioms op114_pc_liftRes_memS
#print axioms op114_pc_classes_memS
#print axioms op114_pc_liftRes_lengthS
#print axioms op114_pc_classes_lengthS
#print axioms op114_pc_classes_nodupS
#print axioms op114_pc_amplification_countS

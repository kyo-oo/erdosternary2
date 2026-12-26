/-
  KF-04 — THE CONDITIONAL CERTIFICATE, FULL LEAN MODULE (master file)
  Operation 114 / K-WAVE. Charter KF-04. Lean 4 core only (verified on
  leanprover/lean4:v4.37.1; zero imports, zero Mathlib/Batteries).

  TARGET (Erdos ternary, powers of 4): ∀ K ≥ 5, ∃ p, d p (4^K) = 2,
  where d p x = (x / 3^p) % 3 (p = 0 = units) and quiet x := all ternary
  digits of x lie in {0,1}.

  THE TWO CERTIFICATES (KB-12 §3.3 / §3.4, statements frozen):
    CERTIFICATE A (residue-class form, the charter's main theorem):
      [L1_EXCL ∧ L0_EXCL] ⟹ ∀ K ≥ 5, ∃ p, d p (4^K) = 2.      (erdos_ternary_pow4)
    CERTIFICATE B (descent form, weaker hypotheses, the skeleton):
      [L1_POWER ∧ L0r_POWER] ⟹ ∀ K ≥ 5, ∃ p, d p (4^K) = 2.    (certificate_B)
    BRIDGE (§9 below): L1_EXCL + ¬quiet(4^13) ⟹ L1_POWER, and L0_EXCL ⟹
      L0r_POWER — so Certificate A's hypotheses also discharge Certificate
      B's sockets, and A follows through B's strong-induction skeleton
      (erdos_ternary_pow4'). This makes precise "B = weaker hypotheses".

  MODULE MAP (KB-12 §3.7 rows covered INLINE here — this file is
  self-contained, monolith-friendly; the sibling KF-01/02/03 modules are
  NOT imported and NOT needed by either certificate):
    row 1  defs d / quiet / F0 / F1 ............... §1
    row 2  Theorem1 (r=2 rung, unconditional) ..... §3   (KF-01's module, re-implemented inline)
    row 5  FaceArith .............................. §4
    row 6  Pow2Face (F0/F1 membership, both faces)  §4
    row 7  LadderSmall content (as base block) .... §5   (direct-block formulation)
    row 8  LadderKills (kill_12, kill_13) ......... §5
    row 9  BaseCases K ∈ [5,13] ................... §5
    row 18 StrongInduction skeleton ............... §6 + §7
    row 19 MainTheorem-A .......................... §8
    row 20 MainTheorem-B .......................... §7
  NOT dependencies of these certificates (KB-12 §3.7): Odd2, Mod8Lemma
  (KF-02), the KF-03 GT/descent machinery, window machine, censuses,
  HFTAIL (forbidden). All of those live strictly behind the pending
  sockets L1/L0 (they matter only for PRIM-EXCL → POWER routes).

  SOCKET POINTS (where the unproved weight enters): exactly TWO places —
  the hypothesis invocations `h1 m ...` (rung R1) and `h0 m ...` (rung
  R0) inside certificate_B (§7), and their EXCL-form counterparts in
  erdos_ternary_pow4 (§8). Everything else in this file is proved
  unconditionally from the Lean core prelude.

  COMPILE DISCIPLINE (charter Task 3): arithmetic is closed ONLY by
  `decide` (kernel-checked; every numeral < 2^30 — the largest value in
  play is 4^13 = 67,108,864) or `omega` (linear div/mod bookkeeping).
  Power identities by rewriting core lemmas only (Nat.pow_add,
  Nat.pow_mul, Nat.pow_succ, Nat.pow_one, Nat.mul_mod, Nat.mul_comm).
  Strong induction: MANUAL double-Nat trick (§6) — the safest form, zero
  dependence on core API names; the `Nat.strongRecOn` variant (confirmed
  present in core 4.37.1) is kept as a comment, as is the Mathlib-only
  `Nat.strongInductionOn`. No `sorry`, no `axiom`; the only axioms in
  the final theorems are Lean's standard classical foundation (see
  `#print axioms` receipts at the end of the file).
-/

-- =========================================================================
-- §1 DEFINITIONS (frozen: K-WAVE-BRIEF §1, KB-12 §1 / §3.6)
-- =========================================================================

/-- Ternary digit: d p x = (x / 3^p) % 3 (p = 0 is the units trit). -/
def d (p x : Nat) : Nat := (x / 3^p) % 3

/-- quiet x := every ternary digit of x lies in {0,1}. -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-- F0 face membership: n^3 quiet. -/
def F0 (n : Nat) : Prop := quiet (n^3)

/-- F1 face membership: 4n^3 quiet. -/
def F1 (n : Nat) : Prop := quiet (4 * n^3)

/-- SOCKET #1, exclusion form (KB-12 §3.6): no v ≥ 2 other than v = 4
    has 4^(3v+1) quiet. The `v ≠ 4` exception is architectural, not
    truth-functional: v = 4 is the K = 13 stall (4^13 is NOT quiet), but
    the descent cannot supply that instance, so it is handed to the
    certificate as the direct kill `kill_13` (§5). Hence L1-EXCL is
    invoked only at m ≥ 2, m ≠ 4 — exactly its frozen shape. -/
def L1_EXCL : Prop := ∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4^(3*v+1))

/-- SOCKET #2, exclusion form (KB-12 §3.6): no v ≥ 1 has 4^(3v) quiet.
    (No `v ≠ 4` exception on this face: the v = 4 instance, K = 12, is
    both a banked kill and an instance of this very hypothesis.) -/
def L0_EXCL : Prop := ∀ v, 1 ≤ v → ¬ quiet (4^(3*v))

/-- SOCKET #1, descent form (Certificate B's weaker hypothesis):
    quietness propagates DOWN the F1 face 4^(3m+1) = 4·(4^m)^3. -/
def L1_POWER : Prop := ∀ m, 2 ≤ m → quiet (4^(3*m+1)) → quiet (4^m)

/-- SOCKET #2, descent form: quietness propagates DOWN the F0 face
    4^(3m) = (4^m)^3. -/
def L0r_POWER : Prop := ∀ m, 2 ≤ m → quiet (4^(3*m)) → quiet (4^m)

-- =========================================================================
-- §2 CONVERSIONS between ¬quiet and the ∃-digit form
-- =========================================================================

/-- ¬quiet x is exactly "x has a ternary 2" (classical). -/
theorem exists_of_not_quiet {x : Nat} (h : ¬ quiet x) : ∃ p, d p x = 2 :=
  Classical.byContradiction fun hc => h fun p hp => hc ⟨p, hp⟩

/-- An exhibited 2-digit is a proof of ¬quiet x (constructive). -/
theorem not_quiet_of_exists {x : Nat} (h : ∃ p, d p x = 2) : ¬ quiet x := by
  intro hq
  obtain ⟨p, hp⟩ := h
  exact hq p hp

-- =========================================================================
-- §3 THEOREM 1 — the r = 2 rung (UNCONDITIONAL, all m ≥ 0)
--    [KF-01's module, re-implemented inline per charter Task 1]
--    ∀ m ≥ 0: 4^(3m+2) = 16·u^3 with u = 4^m ≡ 1 (mod 3), so u^3 ≡ 1
--    (mod 9) and 4^(3m+2) ≡ 16 ≡ 7 = 21₃ (mod 9): d 0 = 1, d 1 = 2.
--    (Trap respected: u^3 ≡ 1 (mod 9) needs u ≡ 1 (mod 3) — true here
--    precisely because 4 ≡ 1 (mod 3); KB-12 §5.1.)
-- =========================================================================

/-- 64 ≡ 1 (mod 9), hence 64^m ≡ 1 (mod 9) for every m. -/
theorem pow64_mod9 (m : Nat) : (64^m) % 9 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Theorem 1, mod-9 form: 4^(3m+2) ≡ 7 (mod 9) for every m ≥ 0.
    Route: 4^(3m+2) = 4^(3m)·4^2 = (4^3)^m·16 = 64^m·16 ≡ 1·16 = 16 ≡ 7. -/
theorem thm1_mod (m : Nat) : (4^(3*m+2)) % 9 = 7 := by
  have h2 : (4:Nat)^2 = 16 := by decide
  have h3 : (4:Nat)^3 = 64 := by decide
  have e : (4:Nat)^(3*m+2) = 16 * 64^m := by
    rw [Nat.pow_add, Nat.pow_mul, h3, h2, Nat.mul_comm]
  rw [e, Nat.mul_mod, pow64_mod9]

/-- x ≡ 7 (mod 9) forces the second ternary digit: d 1 x = 2 (7 = 21₃). -/
theorem d1_of_mod9 {x : Nat} (h : x % 9 = 7) : d 1 x = 2 := by
  have h1 : (x / 3) % 3 = 2 := by omega
  show (x / 3^1) % 3 = 2
  rw [Nat.pow_one]
  exact h1

/-- THEOREM 1 (r = 2 rung, unconditional): every exponent K ≡ 2 (mod 3)
    is dead — the digit at column 1 is a 2, for every m ≥ 0. This rung
    never consults the induction hypothesis or any pending lemma. -/
theorem thm1 (m : Nat) : d 1 (4^(3*m+2)) = 2 :=
  d1_of_mod9 (thm1_mod m)

-- =========================================================================
-- §4 FACE ARITHMETIC + POW2FACE (KB-12 module map rows 5, 6)
-- =========================================================================

/-- FaceArith, F1 face: 4^(3m+1) = 4·(4^m)^3. -/
theorem face_arith1 (m : Nat) : 4^(3*m+1) = 4 * (4^m)^3 := by
  rw [Nat.pow_add, Nat.pow_one, ← Nat.pow_mul, Nat.mul_comm 3 m]
  exact Nat.mul_comm _ _

/-- FaceArith, F0 face: 4^(3m) = (4^m)^3. -/
theorem face_arith0 (m : Nat) : 4^(3*m) = (4^m)^3 := by
  rw [Nat.mul_comm 3 m]
  exact Nat.pow_mul 4 m 3

/-- Pow2Face, F1: 4^m ∈ F1 ⟺ quiet(4^(3m+1)) (definitional + FaceArith). -/
theorem pow4_F1_iff (m : Nat) : F1 (4^m) ↔ quiet (4^(3*m+1)) := by
  constructor
  · intro h
    rw [face_arith1]
    exact h
  · intro h
    show quiet (4 * (4^m)^3)
    rw [← face_arith1]
    exact h

/-- Pow2Face, F0: 4^m ∈ F0 ⟺ quiet(4^(3m)) (definitional + FaceArith). -/
theorem pow4_F0_iff (m : Nat) : F0 (4^m) ↔ quiet (4^(3*m)) := by
  constructor
  · intro h
    rw [face_arith0]
    exact h
  · intro h
    show quiet ((4^m)^3)
    rw [← face_arith0]
    exact h

-- =========================================================================
-- §5 THE DIRECT KILLS + THE BASE BLOCK (numeral lemmas; all values < 2^30)
--
--    4^12 = 16,777,216 = 1011120101000101₃  (single 2 at column 10:
--      16,777,216 / 59,049 = 284, and 284 % 3 = 2)
--    4^13 = 67,108,864 = 11200021111001111₃ (2s at columns 10 and 14:
--      67,108,864 / 59,049 = 1136, and 1136 % 3 = 2)
--    Both `decide`s are kernel-checked on closed Nat literals.
-- =========================================================================

/-- LadderKill, K = 12 — the stall point m = 4 on the F0 face.
    Unconditional: the descent can never close K = 12 from below, since
    its descent target 4^4 = 100111₃ is quiet (the stall). -/
theorem kill_12 : ∃ p, d p (4^12) = 2 := ⟨10, by decide⟩

/-- LadderKill, K = 13 — the stall point m = 4 on the F1 face. -/
theorem kill_13 : ∃ p, d p (4^13) = 2 := ⟨10, by decide⟩

theorem not_quiet_pow12 : ¬ quiet (4^12) := not_quiet_of_exists kill_12
theorem not_quiet_pow13 : ¬ quiet (4^13) := not_quiet_of_exists kill_13

/-- THE BASE BLOCK K ∈ [5,13] (KB-12 §3.4 remark 1's direct-block
    formulation): every exponent below the descent threshold K = 14 is
    killed by an explicit digit witness, kernel-`decide`d on numerals.
    Witness table (verified by two independent machine methods + the
    Lean kernel's own `decide`; KF-04 report §4; first2 = column of the
    first 2, matching KB-12's banked strings byte-exactly):
      K : p  : 4^K in ternary
      5 : 1  : 1101221₃          (first2 = 1)
      6 : 2  : 12121201₃         (first2 = 2)
      7 : 2  : 211110211₃       (first2 = 2)
      8 : 1  : 10022220021₃     (first2 = 1)
      9 : 4  : 111022121001₃   (first2 = 4)
      10 : 7 : 1222021101011₃ (first2 = 7)
      11 : 1 : 21220002111121₃ (first2 = 1)
      12 : 10 : 1011120101000101₃ (kill_12; single 2, first2 = 10)
      13 : 10 : 11200021111001111₃ (kill_13; 2s at cols 10, 14)
    These nine instances subsume LadderSmall (its m ∈ {2,3} content is
    the K = 7, 10 rows reached from the R1 rung) and the two kills. -/
theorem base_5_13 (K : Nat) (h5 : 5 ≤ K) (h13 : K ≤ 13) :
    ∃ p, d p (4^K) = 2 := by
  -- `omega` derives the 9-way case split from the bounds; `rcases`
  -- (upstreamed into Lean core; verified on 4.37.1) discharges the
  -- disjunction. A rcases-free fallback is a `cases ... with | inl | inr`
  -- chain — kept out for readability; the arithmetic in every branch is
  -- closed by `decide` on numerals only.
  have hdis : K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 ∨ K = 10 ∨ K = 11
              ∨ K = 12 ∨ K = 13 := by omega
  rcases hdis with h | h | h | h | h | h | h | h | h
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨2, by rw [h]; decide⟩
  · exact ⟨2, by rw [h]; decide⟩
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨4, by rw [h]; decide⟩
  · exact ⟨7, by rw [h]; decide⟩
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨10, by rw [h]; decide⟩
  · exact ⟨10, by rw [h]; decide⟩

-- =========================================================================
-- §6 STRONG INDUCTION, core-safe (the manual double-Nat trick)
--
--    Termination: the descent maps K ↦ ⌊K/3⌋ (resp. ⌊(K-1)/3⌋) < K for
--    K ≥ 1 — but we do NOT rely on a WF recursion or on any core API
--    name; we package strong induction as an ordinary induction on an
--    explicit upper bound n, then specialize n := K.
--
--    Alternative variants (NOT used, per the compile-risk discipline):
--      (a) `Nat.strongRecOn K fun K ih => ...` — present in Lean core
--          (verified: Lean 4.37.1, #check @Nat.strongRecOn);
--      (b) `Nat.strongInductionOn` — Mathlib only (NOT in core 4.37.1);
--      (c) well-founded recursion with `termination_by K / 3` and
--          `decreasing_by omega` — core-supported but version-sensitive.
-- =========================================================================

/-- Manual strong induction: if P K holds whenever P holds on ALL m < K,
    then P holds everywhere. Core-only, no API-name dependence. -/
theorem strongRecManual {P : Nat → Prop}
    (H : ∀ K, (∀ m, m < K → P m) → P K) : ∀ K, P K := by
  have key : ∀ n K, K ≤ n → P K := by
    intro n
    induction n with
    | zero =>
        intro K hK
        exact H K fun m hm => absurd (Nat.lt_of_lt_of_le hm hK) (Nat.not_lt_zero m)
    | succ n ih =>
        intro K hK
        exact H K fun m hm => ih m (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hm hK))
  intro K
  exact key K K (Nat.le_refl K)

/-- Receipt that the core API variant is also available (verified on
    Lean 4.37.1): `Nat.strongRecOn` with the identical step shape. The
    skeleton uses strongRecManual above — the two are interchangeable,
    the manual form has zero core-API dependence. -/
example {P : Nat → Prop} (H : ∀ K, (∀ m, m < K → P m) → P K) (K : Nat) : P K :=
  Nat.strongRecOn K H

-- =========================================================================
-- §7 CERTIFICATE B — THE DESCENT SKELETON (KB-12 §3.4, module row 20)
--    [L1_POWER ∧ L0r_POWER] ⟹ ∀ K ≥ 5, ∃ p, d p (4^K) = 2.
--
--    Structure (strong induction on K, P K := 5 ≤ K → ∃ p, d p (4^K) = 2):
--      • K ≤ 13: the direct block (§5) — no induction, no hypotheses.
--      • K ≥ 14: rung dispatch on K % 3 —
--          r = 2 (R2): Theorem 1 (§3), UNCONDITIONAL, no IH, no socket.
--          r = 1 (R1): K = 3m+1 with m ≥ 5 automatically (m = 4 would
--              force K = 13 < 14 — the stall is unreachable from here).
--              4^K = 4^(3m+1) = 4·(4^m)^3, so quiet(4^K) would put
--              4^m ∈ F1 (F1 face, §4); the hypothesis invocation
--              `h1 m ...` descends to quiet(4^m); the IH at 5 ≤ m < K
--              contradicts it.   ← SOCKET POINT #1
--          r = 0 (R0): K = 3m with m ≥ 5 automatically. 4^K = (4^m)^3,
--              so quiet(4^K) would put 4^m ∈ F0 (F0 face, §4); the
--              hypothesis invocation `h0 m ...` descends to quiet(4^m);
--              the IH at 5 ≤ m < K contradicts it.  ← SOCKET POINT #2
--    The skeleton is COMPLETE except for exactly these two hypothesis
--    invocations — they are the theorem's entire unproved content.
-- =========================================================================

theorem certificate_B (h1 : L1_POWER) (h0 : L0r_POWER) :
    ∀ K ≥ 5, ∃ p, d p (4^K) = 2 := by
  refine strongRecManual ?_
  intro K ih hK5
  by_cases hK13 : K ≤ 13
  · -- the direct block [5,13]: base_5_13 (includes both kills)
    exact base_5_13 K hK5 hK13
  · -- K ≥ 14: the descent rungs
    have hK14 : 14 ≤ K := by omega
    cases hK3 : K % 3 with
    | zero =>
        -- RUNG R0 (F0 face): K = 3m, and K ≥ 14 forces m ≥ 5.
        have hex : ∃ m, K = 3*m ∧ 5 ≤ m := ⟨K / 3, by omega⟩
        obtain ⟨m, hmK, hm5⟩ := hex
        -- quiet(4^K) would make 4^m ∈ F0 (pow4_F0_iff + face_arith0);
        -- the descent hypothesis L0r-POWER (SOCKET #2) yields
        -- quiet(4^m); the strong IH at 5 ≤ m < K kills it.
        refine Classical.byContradiction fun hq => ?_
        have hqK : quiet (4^K) := fun p hp => hq ⟨p, hp⟩
        have hq3m : quiet (4^(3*m)) := by rw [← hmK]; exact hqK
        have hqm : quiet (4^m) := h0 m (by omega) hq3m
        obtain ⟨p, hp⟩ := ih m (by omega) hm5
        exact hqm p hp
    | succ j =>
        cases j with
        | zero =>
            -- RUNG R1 (F1 face): K = 3m+1, and K ≥ 14 forces m ≥ 5
            -- (m = 4 would be K = 13 < 14: the stall is unreachable).
            have hex : ∃ m, K = 3*m+1 ∧ 5 ≤ m := ⟨(K - 1) / 3, by omega⟩
            obtain ⟨m, hmK, hm5⟩ := hex
            -- quiet(4^K) would make 4^m ∈ F1 (pow4_F1_iff + face_arith1);
            -- the descent hypothesis L1-POWER (SOCKET #1) yields
            -- quiet(4^m); the strong IH at 5 ≤ m < K kills it.
            refine Classical.byContradiction fun hq => ?_
            have hqK : quiet (4^K) := fun p hp => hq ⟨p, hp⟩
            have hq3m1 : quiet (4^(3*m+1)) := by rw [← hmK]; exact hqK
            have hqm : quiet (4^m) := h1 m (by omega) hq3m1
            obtain ⟨p, hp⟩ := ih m (by omega) hm5
            exact hqm p hp
        | succ j' =>
            -- RUNG R2: Theorem 1 (§3), unconditional for every m ≥ 0.
            have hex : ∃ m, K = 3*m+2 := ⟨K / 3, by omega⟩
            obtain ⟨m, hmK⟩ := hex
            exact ⟨1, by rw [hmK]; exact thm1 m⟩

-- =========================================================================
-- §8 CERTIFICATE A — THE MAIN THEOREM (KB-12 §3.3, module row 19)
--    [L1_EXCL ∧ L0_EXCL] ⟹ ∀ K ≥ 5, ∃ p, d p (4^K) = 2.
--
--    Proof in the charter's strong-induction rung-dispatch shape. NOTE
--    (honesty): with the EXCL hypotheses the induction is structural
--    only — the IH is never consulted, because each descent class is
--    killed DIRECTLY by the corresponding hypothesis (the EXCL form is
--    the theorem restricted to the residue classes 1, 0 mod 3, plus
--    Theorem 1 for class 2 mod 3 and one finite kill). The genuinely
--    induction-carrying proof is certificate_B (§7); see §9 for the
--    bridge that routes THESE hypotheses through THAT skeleton.
--
--    Rung structure (K ≥ 5, K % 3 = r):
--      r = 2: Theorem 1 (§3).
--      r = 0 (F0 face): K = 3m; K ≥ 5 excludes m ∈ {0,1} (K = 3m ≥ 5
--          forces m ≥ 2). m = 4 (K = 12): direct kill string kill_12
--          (§5) — also an instance of L0-EXCL at v = 4, which holds;
--          we discharge it by the kill to stay robust against a
--          hypothetically weakened L0-EXCL shape. Otherwise m ≥ 2:
--          L0-EXCL contradiction at v = m.
--      r = 1 (F1 face): K = 3m+1; K ≥ 5 excludes m ∈ {0,1} (K ≥ 7
--          forces m ≥ 2). m = 4 (K = 13): direct kill kill_13 (the
--          stall — L1-EXCL is NOT invoked there, matching its frozen
--          v ≠ 4 exception). Otherwise m ≥ 2, m ≠ 4: L1-EXCL
--          contradiction at v = m — the hypothesis shape ∀v ≥ 2, v ≠ 4
--          covers exactly these m.  ✓ (statement-freeze audit, Task 4)
-- =========================================================================

theorem erdos_ternary_pow4 (h1 : L1_EXCL) (h0 : L0_EXCL) :
    ∀ K ≥ 5, ∃ p, d p (4^K) = 2 := by
  refine strongRecManual ?_
  intro K _ih hK5
  cases hK3 : K % 3 with
  | zero =>
      -- RUNG R0 (F0 face): K = 3m with m ≥ 2 (m ∈ {0,1} would give
      -- K < 5, excluded). Sub-case m = 4: the direct kill string;
      -- sub-case m ≥ 2 (m ≠ 4): L0-EXCL contradiction at v = m.
      have hex : ∃ m, K = 3*m ∧ 2 ≤ m := ⟨K / 3, by omega⟩
      obtain ⟨m, hmK, hm2⟩ := hex
      by_cases hm4 : m = 4
      · have hK12 : K = 12 := by omega
        rw [hK12]
        exact kill_12
      · exact exists_of_not_quiet (by rw [hmK]; exact h0 m (by omega))
  | succ j =>
      cases j with
      | zero =>
          -- RUNG R1 (F1 face): K = 3m+1 with m ≥ 2 (K ≥ 7). Sub-case
          -- m = 4 (K = 13): the direct kill string (the stall — this is
          -- exactly where L1-EXCL's v ≠ 4 exception bites). Otherwise:
          -- L1-EXCL contradiction at v = m ≥ 2, m ≠ 4. ✓
          have hex : ∃ m, K = 3*m+1 ∧ 2 ≤ m := ⟨(K - 1) / 3, by omega⟩
          obtain ⟨m, hmK, hm2⟩ := hex
          by_cases hm4 : m = 4
          · have hK13 : K = 13 := by omega
            rw [hK13]
            exact kill_13
          · exact exists_of_not_quiet (by rw [hmK]; exact h1 m (by omega) hm4)
      | succ j' =>
          -- RUNG R2: Theorem 1 (§3), unconditional.
          have hex : ∃ m, K = 3*m+2 := ⟨K / 3, by omega⟩
          obtain ⟨m, hmK⟩ := hex
          exact ⟨1, by rw [hmK]; exact thm1 m⟩

-- =========================================================================
-- §9 THE A → B BRIDGE — the EXCL hypotheses discharge the skeleton's
--    two socket invocations, so Certificate A also follows through
--    Certificate B's strong induction. This exhibits precisely how much
--    weaker B's hypotheses are: L1_EXCL (minus its v = 4 exception,
--    supplied by kill_13) implies L1_POWER vacuously, and L0_EXCL
--    implies L0r_POWER vacuously.
-- =========================================================================

/-- Bridge, socket #1: L1-EXCL + ¬quiet(4^13) (the v = 4 instance, i.e.
    the stall kill) ⟹ L1-POWER. For m ≥ 2, m ≠ 4 the implication is
    vacuous (L1-EXCL says the premise is false); for m = 4 the premise
    quiet(4^13) is refuted by kill_13. -/
theorem L1_POWER_of_EXCL (h1 : L1_EXCL) (k13 : ¬ quiet (4^13)) : L1_POWER := by
  intro m hm2 hq
  by_cases hm4 : m = 4
  · subst hm4
    have hq13 : quiet (4^13) := by rw [show 13 = 3*4+1 by omega]; exact hq
    exact absurd hq13 k13
  · exact absurd hq (h1 m hm2 hm4)

/-- Bridge, socket #2: L0-EXCL ⟹ L0r-POWER (vacuously: L0-EXCL has no
    exception, so it refutes the premise at every m ≥ 1 ⊇ m ≥ 2). -/
theorem L0r_POWER_of_EXCL (h0 : L0_EXCL) : L0r_POWER :=
  fun m _ hq => absurd hq (h0 m (by omega))

/-- Certificate A, second route: through the descent skeleton (§7).
    Same statement as erdos_ternary_pow4, proven by discharging the two
    socket invocations with the EXCL hypotheses + the kill_13 stall
    instance. -/
theorem erdos_ternary_pow4' (h1 : L1_EXCL) (h0 : L0_EXCL) :
    ∀ K ≥ 5, ∃ p, d p (4^K) = 2 :=
  certificate_B (L1_POWER_of_EXCL h1 not_quiet_pow13) (L0r_POWER_of_EXCL h0)

-- =========================================================================
-- RECEIPTS: the axioms behind the certificates. Expected: only Lean's
-- standard classical foundation (propext / Classical.choice / Quot.sound)
-- — and NO sorryAx. (Classical.choice enters through
-- Classical.byContradiction, i.e. the ¬quiet → ∃p conversion; it is part
-- of Lean's standard axiom basis, not an assumption of the theorem.)
-- =========================================================================
#check @erdos_ternary_pow4
#check @certificate_B
#check @erdos_ternary_pow4'
#print axioms erdos_ternary_pow4
#print axioms certificate_B
#print axioms erdos_ternary_pow4'

-- ═══════ KG-06 ADVERSARIAL SHAPE PROBES, POSITIVE (appended by the auditor) ═══════
-- Probe S1 (expected COMPILE): a STRICTLY STRONGER L1 (no 2 ≤ v bound at all)
-- discharges the certificate — the invocation range (v ≥ 2, v ≠ 4) is a subset.
example (h1s : ∀ v, v ≠ 4 → ¬ quiet (4^(3*v+1))) (h0 : L0_EXCL) :
    ∀ K ≥ 5, ∃ p, d p (4^K) = 2 :=
  erdos_ternary_pow4 (fun v _ hvne => h1s v hvne) h0

-- Probe S2 (expected COMPILE): a STRICTLY STRONGER L0 (no 1 ≤ v bound).
example (h1 : L1_EXCL) (h0s : ∀ v, ¬ quiet (4^(3*v))) :
    ∀ K ≥ 5, ∃ p, d p (4^K) = 2 :=
  erdos_ternary_pow4 h1 (fun v _ => h0s v)

-- Probe S3 (expected COMPILE): the v = 4 exception is REAL — a hypothesis
-- WITHOUT the exception (asserting ¬quiet(4^13) too) also works; i.e. the
-- certificate never RELIES on quiet(4^13) being possible.
example (h1no : ∀ v, 2 ≤ v → ¬ quiet (4^(3*v+1))) (h0 : L0_EXCL) :
    ∀ K ≥ 5, ∃ p, d p (4^K) = 2 :=
  erdos_ternary_pow4 (fun v hv2 _ => h1no v hv2) h0

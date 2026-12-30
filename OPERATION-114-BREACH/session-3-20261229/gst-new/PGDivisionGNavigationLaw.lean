-- Operation 114, seat PG (Division G -- cardinal worlds and Navigation): THE NAVIGATION RECURRENCE LAW,
-- ITS PARADOX-PAST TRANSPORT, THE MIRROR RETURN AND THE TWO-CUT SIMULTANEOUS CONGRUENCE.
-- Proved from repository declarations only (ErdosTernary2.lean, line numbers in the comments) and the
-- kernel-checked modules S1NavigationParadox (Paradox Past of a Navigation state), S2MirrorLaw (the
-- cardinal mirror x CREATE / DESTROY) and PBDivisionBTransformationLaw (the signed mirror of a Navigation
-- state and its odometer lift).  Tactics: rw, exact, refine, show, cases, generalize, by_cases, omega,
-- ac_rfl, `by decide` on closed event statements and on closed numeral equalities (powers of numerals
-- are never left to `rw` pattern reduction: the kernel lane imports Mathlib, where `3 ^ 1` is not a
-- syntactic match for `3`), rfl.  No sorry / admit / axiom / native_decide /
-- set_option.  No Mathlib tactic.  Exact-integer verification: operation-114/wave-13/PG/verify.py.
import ErdosTernary2
import S1NavigationParadox
import S2MirrorLaw
import PBDivisionBTransformationLaw

/-!
# PG: the Navigation recurrence law, its Past transport, the mirror return, two cuts

* §0 arithmetic lemmas (core `Nat` only);
* §1 the Navigation recurrence `Nav(s, 1+3m) = Nav(s,1) + 3·4^(3^s)·Nav(s+1, m)` at EVERY cut `s`
  (the monolith's L5320 for `1 ≤ s`, where `Nav(s,1) = c s`; at `s = 0` the unit constant is `1`, not `c 0 = 7`);
* §2 the Paradox Past / energy of the lifted state through the Past / energy at the next cut (recurrence x S1);
* §3 the cardinal mirror returns an original event, and the event of the lifted world is the mirror image of the
  base world's event (S2 x PB);
* §4 two independently chosen cuts `s < s+k`: the Past transport at two cuts and the compatibility of the charts;
* §5 the cut word `omegaCutWord` of the Ω decomposition IS the Navigation constant.
-/

/-! ## 0. Arithmetic lemmas (core `Nat` only) -/

/-- The residue of a lifted origin `1 + B·m` below the lift `B·A` (`B > 1`) is `1 + B·(m mod A)`. -/
theorem pg_lifted_residue_aux (B A m : Nat) (hB : 1 < B) (hA : 0 < A) :
    (1 + B * m) % (B * A) = 1 + B * (m % A) := by
  have hlt : m % A < A := Nat.mod_lt m hA
  have hmul : B * (m % A) + B ≤ B * A := by
    have h := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at h
    exact h
  have hm : B * m = B * (m % A + A * (m / A)) := by rw [Nat.mod_add_div m A]
  have h1 : 1 + B * m = (1 + B * (m % A)) + (B * A) * (m / A) := by
    rw [hm, Nat.mul_add, Nat.mul_assoc, ← Nat.add_assoc]
  have hlt2 : 1 + B * (m % A) < B * (m % A) + B := by
    rw [Nat.add_comm]
    exact Nat.add_lt_add_left hB _
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt2 hmul)]

/-- The lifted origin `1 + 3^k·m` modulo `3^K` (`1 ≤ k ≤ K`) is the lift of the `K-k` prefix of `m`. -/
theorem pg_lifted_residue (k m K : Nat) (hk : 1 ≤ k) (hK : k ≤ K) :
    (1 + 3^k * m) % 3^K = 1 + 3^k * (m % 3^(K-k)) := by
  have hp : 3^K = 3^k * 3^(K-k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hp]
  exact pg_lifted_residue_aux (3^k) (3^(K-k)) m (Nat.one_lt_pow (by omega) (by decide))
    (Nat.pow_pos (by decide : 0 < 3))

/-- The exponent of the block splits: `3^s·(1 + 3^k·r) = 3^s + 3^(s+k)·r`. -/
theorem pg_exponent_split (s k r : Nat) : 3^s * (1 + 3^k * r) = 3^s + 3^(s+k) * r := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add]

/-- Residues may be taken factor by factor: `a·(b mod n) ≡ a·b (mod n)`. -/
theorem pg_mul_mod_right (a b n : Nat) : a * (b % n) % n = a * b % n := by
  rw [Nat.mul_mod a (b % n) n, Nat.mod_mod b n, Nat.mul_mod a b n]

/-- **PAST OF A SCALED SUM.**  For a state `c + B·x` read at depth `K` (`n = 3^K`), the Past
`A·((c + B·x) mod n)` (`A = 3^(t+1)`) is the sum of the Past of `c` and `B` times the Past of `x`,
modulo the Past modulus `A·n`. -/
theorem pg_past_add_aux (A n B c x : Nat) :
    A * ((c + B * x) % n) = (A * (c % n) + B * (A * (x % n))) % (A * n) := by
  have hb : B * x % n = B * (x % n) % n := by
    rw [Nat.mul_mod B x n, Nat.mul_mod B (x % n) n, Nat.mod_mod]
  rw [Nat.add_mod, hb, Nat.add_mod_mod]
  have h2 : A * (c % n) + B * (A * (x % n)) = A * ((c % n) + B * (x % n)) := by
    rw [Nat.mul_add, Nat.mul_left_comm B A (x % n)]
  rw [h2, Nat.mul_mod_mul_left]

/-- **THE LIFT IS ABSORBED BY THE NEXT-LEVEL PAST.**  `3^k·B'·A·(r' + 3^(K-k)·q)` is
`3^k·B'·A·r'` plus `B'·q` copies of the Past modulus `A·3^K`. -/
theorem pg_absorb_lift (A B' k K r' q : Nat) (hK : k ≤ K) :
    (3^k * B') * (A * (r' + 3^(K-k) * q)) = (3^k * B') * (A * r') + (A * 3^K) * (B' * q) := by
  rw [Nat.mul_add A, Nat.mul_add (3^k * B')]
  have hp : 3^k * 3^(K-k) = 3^K := by rw [← Nat.pow_add]; congr 1; omega
  have h3 : (3^k * B') * (A * (3^(K-k) * q)) = (3^k * 3^(K-k)) * (B' * A) * q := by ac_rfl
  rw [h3, hp]
  ac_rfl

/-! ## 1. The Navigation recurrence law at every cut, in the repository's names -/

/-- The unit Navigation constant at cut 0 is 1 (the monolith's `c 0 = 7` is a convention; `c 1 = 7`
is the unit constant of cut 1). -/
theorem pg_navigation_unit_zero : gstNavigationConstant 0 1 = 1 := by
  show 4^(3^0 * 1) / 3^(0+1) = 1
  -- The two closed powers are evaluated by the kernel (`decide`), never by `rw` pattern reduction: on the
  -- kernel lane (Mathlib imported) `3 ^ (0+1)` is not identified with the numeral `3` at `rw` transparency.
  have h1 : 4^(3^0 * 1) = 4 := by decide
  have h2 : 3^(0+1) = 3 := by decide
  rw [h1, h2] <;> omega

/-- **DECOMPOSITION AT CUT 0.**  `4^b = 1 + 3·Nav(0, b)` for every `b`: the cut-0 instance of
`gst_navigation_decomposition` (L5220), which the monolith states for `1 ≤ s` only. -/
theorem pg_navigation_decomposition_zero (b : Nat) :
    4^(3^0 * b) = 1 + 3^(0+1) * gstNavigationConstant 0 b := by
  have h1 : 4^(3^0 * b) % 3 = 1 := gst_canonical_origin_cut_multiplier_mod3S 0 b
  have h2 : 4^(3^0 * b) % 3 + 3 * (4^(3^0 * b) / 3) = 4^(3^0 * b) := Nat.mod_add_div _ 3
  rw [h1] at h2
  show 4^(3^0 * b) = 1 + 3^(0+1) * (4^(3^0 * b) / 3^(0+1))
  rw [Nat.zero_add, Nat.pow_one]
  exact h2.symm

/-- **THE NAVIGATION RECURRENCE AT EVERY CUT.**  For all `s, m`:
`Nav(s, 1 + 3m) = Nav(s, 1) + 3·4^(3^s)·Nav(s+1, m)`.  For `1 ≤ s` this is the monolith's
`gst_navigation_constant_b1_recurrence` (L5320) with `Nav(s,1) = c s` (L5845); at `s = 0` the unit
constant is `Nav(0,1) = 1`, not `c 0 = 7`. -/
theorem pg_navigation_recurrence_all_cuts (s m : Nat) :
    gstNavigationConstant s (1 + 3*m)
      = gstNavigationConstant s 1 + 3 * 4^(3^s) * gstNavigationConstant (s+1) m := by
  by_cases hs : 1 ≤ s
  · rw [gstNavigationConstant_one s hs]
    exact gst_navigation_constant_b1_recurrence s m hs
  · have hs0 : s = 0 := by omega
    subst hs0
    have hd := gst_navigation_decomposition 1 m (by omega)
    have hu : 3^0 * (1 + 3*m) = 3^0 * 1 + 3^1 * m := by rw [Nat.pow_zero, Nat.pow_one]; omega
    have hpow : 4^(3^0 * (1 + 3*m)) = 4^(3^0 * 1) * 4^(3^1 * m) := by rw [hu, Nat.pow_add]
    have h4 : 4^(3^0 * 1) = 4 := by rw [Nat.pow_zero, Nat.mul_one, Nat.pow_one]
    have hcomb : 4^(3^0 * (1 + 3*m))
        = 1 + 3 * (gstNavigationConstant 0 1 + 3 * 4^(3^0) * gstNavigationConstant (0+1) m) := by
      rw [hpow, h4, hd, pg_navigation_unit_zero, Nat.zero_add,
        show 3^(1+1) = 9 from by decide]
      omega
    show 4^(3^0 * (1 + 3*m)) / 3^1
      = gstNavigationConstant 0 1 + 3 * 4^(3^0) * gstNavigationConstant (0+1) m
    -- `3 ^ 1` is turned into the numeral `3` by a kernel-evaluated equality BEFORE the division lemma is
    -- applied, so that no `rw` pattern has to reduce a power to a numeral (which fails on the kernel lane).
    rw [show 3^1 = 3 from by decide, hcomb, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
    omega

/-! ## 2. The Paradox Past of the lifted state, in terms of the Past at the next level (recurrence x S1) -/

/-- **PAST TRANSPORT, MULTIPLICATIVE FORM, TWO INDEPENDENT CUTS.**  For cuts `s < s+k` and a depth
`K ≥ k`: the Paradox Past of the lifted state `Nav(s, 1 + 3^k·m)` at depth `K` is the block
`4^(3^s)` times the Past of the next-level state `Nav(s+k, m)` at depth `K-k`, modulo the Past
modulus `3^(s+1+K)`.  (S1 L43 at both cuts; the lifted origin's prefix is the lift of the prefix.) -/
theorem pg_past_transport_multiplicative (s k m K : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hK : k ≤ K) :
    1 + gstParadoxPast s (gstNavigationConstant s (1 + 3^k * m)) K
      = 4^(3^s) * (1 + gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) (K-k)) % 3^(s+1+K) := by
  have h1 := op114_s1_paradox_past_navigation_power_residueS s (1 + 3^k * m) K hs
  have h2 := op114_s1_paradox_past_navigation_power_residueS (s+k) m (K-k) (by omega)
  rw [show s + k + 1 + (K - k) = s + 1 + K from by omega] at h2
  rw [pg_lifted_residue k m K hk hK, pg_exponent_split s k (m % 3^(K-k)), Nat.pow_add,
    ← pg_mul_mod_right, ← h2] at h1
  exact h1

/-- **PAST TRANSPORT, ADDITIVE FORM, TWO INDEPENDENT CUTS.**  For cuts `s < s+k`, `1 ≤ k`, depth
`K ≥ k`: the Past of the lifted state is the Past of the unit state `c s` plus `4^(3^s)` times the
Past of the next-level state at depth `K-k`, modulo `3^(s+1+K)`.  (The general Navigation recurrence
L5378 + S1's prefix law: the trit lift at cut `s` is read at the next cut as the depth shift `K ↦ K-k`.) -/
theorem pg_past_transport_two_cuts (s k m K : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hK : k ≤ K) :
    gstParadoxPast s (gstNavigationConstant s (1 + 3^k * m)) K
      = (gstParadoxPast s (c s) K
          + 4^(3^s) * gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) (K-k)) % 3^(s+1+K) := by
  have hrec := gst_navigation_constant_general_recurrence s k m hs
  have hmod : 3^(s+1+K) = 3^(s+1) * 3^K := by rw [Nat.pow_add]
  have hk1 : s + k + 1 = k + (s + 1) := by omega
  have hpow : 3^(s+k+1) = 3^k * 3^(s+1) := by rw [hk1]; exact Nat.pow_add 3 k (s+1)
  have hsplit : gstNavigationConstant (s+k) m % 3^K
      = gstNavigationConstant (s+k) m % 3^(K-k)
        + 3^(K-k) * ((gstNavigationConstant (s+k) m % 3^K) / 3^(K-k)) := by
    have h := (Nat.mod_add_div (gstNavigationConstant (s+k) m % 3^K) (3^(K-k))).symm
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega : K - k ≤ K))] at h
    exact h
  show 3^(s+1) * (gstNavigationConstant s (1 + 3^k * m) % 3^K)
      = (3^(s+1) * (c s % 3^K)
          + 4^(3^s) * (3^(s+k+1) * (gstNavigationConstant (s+k) m % 3^(K-k)))) % 3^(s+1+K)
  rw [hrec, pg_past_add_aux, hsplit, hmod, hpow,
    pg_absorb_lift (3^(s+1)) (4^(3^s)) k K _ _ hK, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  congr 1
  ac_rfl

/-- **PAST TRANSPORT (the one-step recurrence `Q_s(1+3m) = c_s + 3·4^(3^s)·Q_(s+1)(m)` x S1).** -/
theorem pg_past_transport (s m K : Nat) (hs : 1 ≤ s) (hK : 1 ≤ K) :
    gstParadoxPast s (gstNavigationConstant s (1 + 3*m)) K
      = (gstParadoxPast s (c s) K
          + 4^(3^s) * gstParadoxPast (s+1) (gstNavigationConstant (s+1) m) (K-1)) % 3^(s+1+K) := by
  have h := pg_past_transport_two_cuts s 1 m K hs (by omega) hK
  rw [Nat.pow_one] at h
  exact h

/-- **ENERGY TRANSPORT (exact, no modulus).**  The Paradox energy of the lifted state is the block
`4^(3^s)` times the Paradox energy of the next-level state, at any depths. -/
theorem pg_energy_transport (s k m K K' : Nat) (hs : 1 ≤ s) :
    gstInfiniteParadoxEnergy s (gstNavigationConstant s (1 + 3^k * m)) K
      = 4^(3^s) * gstInfiniteParadoxEnergy (s+k) (gstNavigationConstant (s+k) m) K' := by
  rw [gst_infinite_paradox_energy_conservation, gst_infinite_paradox_energy_conservation]
  rw [gst_navigation_constant_general_recurrence s k m hs]
  have hk1 : s + k + 1 = (s + 1) + k := by omega
  have hpow : 3^(s+k+1) = 3^(s+1) * 3^k := by rw [hk1]; exact Nat.pow_add 3 (s+1) k
  have hlte : 4^(3^s) = 1 + 3^(s+1) * c s := lte_identity s hs
  rw [hpow, Nat.mul_add, ← Nat.add_assoc, ← hlte, Nat.mul_add, Nat.mul_one]
  ac_rfl

/-- **FUTURE + PAST TRANSPORT.**  The moved part of the energy: `Future + Past` of the lifted state
is the block times `Future + Past` of the next-level state plus the unit part `3^(s+1)·c s`. -/
theorem pg_future_plus_past_transport (s k m K K' : Nat) (hs : 1 ≤ s) :
    gstParadoxFuture s (gstNavigationConstant s (1 + 3^k * m)) K
        + gstParadoxPast s (gstNavigationConstant s (1 + 3^k * m)) K
      = 4^(3^s) * (gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) K'
          + gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) K')
        + 3^(s+1) * c s := by
  have h := pg_energy_transport s k m K K' hs
  rw [gst_infinite_paradox_energy_split, gst_infinite_paradox_energy_split] at h
  have h2 : 1 + gstParadoxFuture s (gstNavigationConstant s (1 + 3^k * m)) K
        + gstParadoxPast s (gstNavigationConstant s (1 + 3^k * m)) K
      = 4^(3^s) * (1 + gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) K'
          + gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) K') := h
  rw [Nat.add_assoc, Nat.add_assoc, Nat.mul_add, Nat.mul_one] at h2
  have hlte : 4^(3^s) = 1 + 3^(s+1) * c s := lte_identity s hs
  have h5 : 4^(3^s) + 4^(3^s) * (gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) K'
        + gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) K')
      = 1 + (3^(s+1) * c s + 4^(3^s) * (gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) K'
          + gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) K')) :=
    (congrArg (fun y => y + 4^(3^s) * (gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) K'
        + gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) K')) hlte).trans
      (Nat.add_assoc 1 (3^(s+1) * c s) _)
  have h6 := h2.trans h5
  have h7 := Nat.add_left_cancel h6
  rw [Nat.add_comm (3^(s+1) * c s) _] at h7
  exact h7

/-! ## 3. The cardinal mirror returns an original event (S2 x PB) -/

/-- Applying the cardinal mirror twice to an event returns it (L8078, restated for the record). -/
theorem pg_mirror_twice (e : GSTOmegaEvent) : (e.mirror).mirror = e := gst_omega_event_mirror_involutive e

/-- **S2 x PB.**  S2's exchange law (S2 L101: CREATE ↦ DESTROY) read on PB's signed mirror cell: the
signed mirror of a CREATE state is a DESTROY state. -/
theorem pg_mirror_exchange_via_s2 (w : GSTOmegaState) (hd : w.parentDigit < 3)
    (h : gstOmegaEventOfState w = GSTOmegaEvent.create) :
    gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.destroy := by
  rw [pbMirrorCell_event w hd]
  exact (gst_mirror_exchanges_create_destroy w).1 h

/-- **THE SIGNED MIRROR RETURNS THE ORIGINAL EVENT** (PB L185) **AND EXCHANGES CREATE AND DESTROY IN
BOTH DIRECTIONS** (S2 L101 gives one direction; the converse is the return). -/
theorem pg_signed_mirror_return_iff (w : GSTOmegaState) (hd : w.parentDigit < 3) :
    gstOmegaEventOfState (pbMirrorCell (pbMirrorCell w)) = gstOmegaEventOfState w ∧
    (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.destroy ↔ gstOmegaEventOfState w = GSTOmegaEvent.create) ∧
    (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.create ↔ gstOmegaEventOfState w = GSTOmegaEvent.destroy) ∧
    (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.survive ↔ gstOmegaEventOfState w = GSTOmegaEvent.survive) ∧
    (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.neither ↔ gstOmegaEventOfState w = GSTOmegaEvent.neither) := by
  have hi : (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.destroy ↔ gstOmegaEventOfState w = GSTOmegaEvent.create) ∧
    (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.create ↔ gstOmegaEventOfState w = GSTOmegaEvent.destroy) ∧
    (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.survive ↔ gstOmegaEventOfState w = GSTOmegaEvent.survive) ∧
    (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.neither ↔ gstOmegaEventOfState w = GSTOmegaEvent.neither) := by
    rw [pbMirrorCell_event w hd]
    generalize hv : gstOmegaEventOfState w = v
    cases v <;> decide
  exact ⟨pbMirrorCell_returns_event w hd, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩

/-- **THE EVENT OF THE LIFTED WORLD IS THE MIRROR IMAGE OF THE EVENT OF THE BASE WORLD (CREATE).**
At the cut row `s + k + 1`: if the base world `t` is CREATE, the world lifted by the conserved carry
trit `t' = (t + C) mod 3` is DESTROY, i.e. the cardinal mirror of the base event (PB L427 + S2 L101). -/
theorem pg_lifted_event_is_mirror_image_create (s a k t : Nat) (ht : t < 3)
    (h : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create) :
    pbRowEvent (4^(3^s * (a + 3^k * ((t + gstCarryS (4^(3^s * a)) (s + k + 1)) % 3)))) (s + k + 1)
      = (pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1)).mirror :=
  (pb_orbit_mirror_create_to_destroy s a k t _ ht rfl h).trans
    ((congrArg GSTOmegaEvent.mirror h).trans rfl).symm

/-- **THE EVENT OF THE LIFTED WORLD IS THE MIRROR IMAGE OF THE EVENT OF THE BASE WORLD (DESTROY).**
If the base world `t` is DESTROY, the world lifted by the complementary trit
`t' = (t + 3 - C mod 3) mod 3` is CREATE (PB L443 + S2 L101). -/
theorem pg_lifted_event_is_mirror_image_destroy (s a k t : Nat) (ht : t < 3)
    (h : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy) :
    pbRowEvent (4^(3^s * (a + 3^k * ((t + (3 - gstCarryS (4^(3^s * a)) (s + k + 1) % 3)) % 3)))) (s + k + 1)
      = (pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1)).mirror :=
  (pb_orbit_mirror_destroy_to_create s a k t _ ht rfl h).trans
    ((congrArg GSTOmegaEvent.mirror h).trans rfl).symm

/-- **THE EVENT OF THE LIFTED WORLD IS THE MIRROR IMAGE OF THE EVENT OF THE BASE WORLD (SURVIVE).**
If the base world `t` is SURVIVE, the conserved carry is `0 mod 3`, so the lift by the carry trit
is the base world itself and the event is mirror-fixed. -/
theorem pg_lifted_event_is_mirror_image_survive (s a k t : Nat) (ht : t < 3)
    (h : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.survive) :
    (t + gstCarryS (4^(3^s * a)) (s + k + 1)) % 3 = t ∧
    pbRowEvent (4^(3^s * (a + 3^k * ((t + gstCarryS (4^(3^s * a)) (s + k + 1)) % 3)))) (s + k + 1)
      = (pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1)).mirror := by
  have hC := ((pb_orbit_survive_iff s a k t ht).mp h).2
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mod, Nat.mod_eq_of_lt ht, hC, Nat.add_zero, Nat.mod_eq_of_lt ht]
  · rw [Nat.add_mod, Nat.mod_eq_of_lt ht, hC, Nat.add_zero, Nat.mod_eq_of_lt ht, h]
    rfl

/-- **THE MIRROR RETURNS AN ORIGINAL EVENT.**  If the event of the base world `t` at the cut row is
active, there is a world `t'` (a lift of `t` by one trit) whose event at the cut row is the cardinal
mirror image of the base event, and mirroring that event once more returns the base event. -/
theorem pg_mirror_returns_original_event (s a k t : Nat) (ht : t < 3)
    (h : (pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1)).Active) :
    ∃ t' : Nat, t' < 3 ∧
      pbRowEvent (4^(3^s * (a + 3^k * t'))) (s + k + 1)
        = (pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1)).mirror ∧
      (pbRowEvent (4^(3^s * (a + 3^k * t'))) (s + k + 1)).mirror
        = pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) := by
  by_cases hfix : (pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1)).mirror
      = pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1)
  · exact ⟨t, ht, hfix.symm, hfix⟩
  · have hcd : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create ∨
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy :=
      (gst_omega_active_nonfixed_iff_create_or_destroy _).mp (And.intro h hfix)
    rcases hcd with hc | hd
    · refine ⟨(t + gstCarryS (4^(3^s * a)) (s + k + 1)) % 3, Nat.mod_lt _ (by decide),
        pg_lifted_event_is_mirror_image_create s a k t ht hc, ?_⟩
      exact congrArg GSTOmegaEvent.mirror (pg_lifted_event_is_mirror_image_create s a k t ht hc)
        |>.trans (gst_omega_event_mirror_involutive _)
    · refine ⟨(t + (3 - gstCarryS (4^(3^s * a)) (s + k + 1) % 3)) % 3, Nat.mod_lt _ (by decide),
        pg_lifted_event_is_mirror_image_destroy s a k t ht hd, ?_⟩
      exact congrArg GSTOmegaEvent.mirror (pg_lifted_event_is_mirror_image_destroy s a k t ht hd)
        |>.trans (gst_omega_event_mirror_involutive _)

/-- **THE SIGNED WORLD OF THE LIFTED STATE IS THE MIRROR OF THE PHYSICAL CUT-ROW EVENT, IN BOTH
DIRECTIONS** (PB L478 `pbRotate_event`, upgraded to iff's by the return law PB L517). -/
theorem pg_rotation_exchange_iff (s a k t : Nat) :
    (gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.destroy ↔
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create) ∧
    (gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.create ↔
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy) ∧
    (gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.survive ↔
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.survive) ∧
    (gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.neither ↔
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.neither) ∧
    gstOmegaEventOfState (pbMirrorCell (pbRotate s a k t))
      = pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) := by
  have hi : (gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.destroy ↔
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create) ∧
    (gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.create ↔
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy) ∧
    (gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.survive ↔
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.survive) ∧
    (gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.neither ↔
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.neither) := by
    rw [pbRotate_event]
    generalize hv : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = v
    cases v <;> decide
  exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, pbRotate_returns_event s a k t⟩

/-! ## 4. Two independently chosen cuts `s < s' = s + k`: compatibility of the charts -/

/-- **THE PAST OF THE TRIPLED NEXT-LEVEL STATE IS THE PAST ONE CUT DEEPER.**  For `1 ≤ s`, `1 ≤ K`:
`Past_s(Nav(s, 3m), K) = Past_(s+1)(Nav(s+1, m), K-1)` (the mul3 law L5815 x the definition of the
Past).  Together with the one-step transport this says: the chart at `(s, s+1)` applied to the
origin `1 + 3·(3M)` and the direct chart at `(s, s+2)` applied to the origin `1 + 9M` agree. -/
theorem pg_past_mul3 (s m K : Nat) (hs : 1 ≤ s) (hK : 1 ≤ K) :
    gstParadoxPast s (gstNavigationConstant s (3*m)) K
      = gstParadoxPast (s+1) (gstNavigationConstant (s+1) m) (K-1) := by
  have hmul := gst_navigation_constant_mul3 s m hs
  have hKe : (K - 1) + 1 = K := by omega
  have hK1 : 3^K = 3 * 3^(K-1) := by
    rw [Nat.mul_comm]
    exact ((Nat.pow_succ 3 (K-1)).symm.trans (by rw [Nat.succ_eq_add_one, hKe])).symm
  show 3^(s+1) * (gstNavigationConstant s (3*m) % 3^K)
      = 3^(s+1+1) * (gstNavigationConstant (s+1) m % 3^(K-1))
  rw [hmul, hK1, Nat.mul_mod_mul_left, Nat.pow_succ 3 (s+1), Nat.mul_assoc]

/-- **COMPATIBILITY OF THE TWO-CUT CHARTS.**  For the exponent `1 + 9M` (and `K ≥ 2`): the one-step
chart at the cuts `(s, s+1)`, read on the origin `1 + 3·(3M)`, and the direct chart at the cuts
`(s, s+2)`, read on the origin `1 + 3^2·M`, assign the same Past at depth `K`: the Past of the unit
state plus `4^(3^s)` times the Past of `Nav(s+2, M)` at depth `K-2`. -/
theorem pg_two_cut_compatibility (s M K : Nat) (hs : 1 ≤ s) (hK : 2 ≤ K) :
    gstParadoxPast s (gstNavigationConstant s (1 + 3 * (3 * M))) K
      = (gstParadoxPast s (c s) K
          + 4^(3^s) * gstParadoxPast (s+2) (gstNavigationConstant (s+2) M) (K-2)) % 3^(s+1+K) ∧
    gstParadoxPast s (gstNavigationConstant s (1 + 3^2 * M)) K
      = (gstParadoxPast s (c s) K
          + 4^(3^s) * gstParadoxPast (s+2) (gstNavigationConstant (s+2) M) (K-2)) % 3^(s+1+K) ∧
    1 + 3 * (3 * M) = 1 + 3^2 * M := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pg_past_transport s (3 * M) K hs (by omega)
    have h2 := pg_past_mul3 (s+1) M (K-1) (by omega) (by omega)
    show gstParadoxPast s (gstNavigationConstant s (1 + 3 * (3 * M))) K
        = (gstParadoxPast s (c s) K
            + 4^(3^s) * gstParadoxPast (s+1+1) (gstNavigationConstant (s+1+1) M) ((K-1)-1)) % 3^(s+1+K)
    rw [h, h2]
  · exact pg_past_transport_two_cuts s 2 M K hs (by omega) (by omega)
  · rw [show 3^2 = 9 from by decide]; omega

/-- **THE SIMULTANEOUS CONGRUENCE AT TWO INDEPENDENT CUTS.**  For cuts `s < s+k` and depth `K ≥ k`
the single number `4^(3^s·(1 + 3^k·m))` satisfies at once, modulo the Past modulus `3^(s+1+K)`:
(ii) the exact block factorization `4^(3^s·(1 + 3^k·m)) ≡ 4^(3^s)·4^(3^(s+k)·m)`;
(i) the chart of cut `s` at depth `K` (S1 L43) and (iii) the chart of cut `s+k` at depth `K-k`,
read on the same modulus; and the two charts are compatible: (i) = block × (iii). -/
theorem pg_two_cuts_simultaneous (s k m K : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hK : k ≤ K) :
    4^(3^s * (1 + 3^k * m)) % 3^(s+1+K)
      = 4^(3^s) * (4^(3^(s+k) * m) % 3^(s+1+K)) % 3^(s+1+K) ∧
    4^(3^s * ((1 + 3^k * m) % 3^K)) % 3^(s+1+K)
      = 1 + gstParadoxPast s (gstNavigationConstant s (1 + 3^k * m)) K ∧
    4^(3^(s+k) * (m % 3^(K-k))) % 3^(s+1+K)
      = 1 + gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) (K-k) ∧
    4^(3^s * ((1 + 3^k * m) % 3^K)) % 3^(s+1+K)
      = 4^(3^s) * (4^(3^(s+k) * (m % 3^(K-k))) % 3^(s+1+K)) % 3^(s+1+K) := by
  have h1 := op114_s1_paradox_past_navigation_power_residueS s (1 + 3^k * m) K hs
  have h2 := op114_s1_paradox_past_navigation_power_residueS (s+k) m (K-k) (by omega)
  rw [show s + k + 1 + (K - k) = s + 1 + K from by omega] at h2
  have h3 := pg_past_transport_multiplicative s k m K hs hk hK
  refine ⟨?_, h1.symm, h2.symm, ?_⟩
  · rw [pg_exponent_split, Nat.pow_add, ← pg_mul_mod_right]
  · rw [← h1, ← h2]
    exact h3

/-! ## 5. The cut word of the Ω decomposition is the Navigation constant -/

/-- **THE CUT WORD IS THE NAVIGATION CONSTANT.**  `omegaCutWord s b` (GSTGraphV2OmegaWaveLaw.lean
L138, the cut word of the `hTailF` hypothesis) equals `gstNavigationConstant s b` for `1 ≤ s`: both
are the exact quotient of `4^(3^s·b) - 1` by `3^(s+1)` (`omega_cut_factor` L146, L5220). -/
theorem pg_cut_word_is_navigation_constant (s b : Nat) (hs : 1 ≤ s) :
    GSTGraphV2OmegaWaveLaw.omegaCutWord s b = gstNavigationConstant s b := by
  have h1 := GSTGraphV2OmegaWaveLaw.omega_cut_factor s b
  have h2 := gst_navigation_decomposition s b hs
  have h4 : 1 + 3^(s+1) * GSTGraphV2OmegaWaveLaw.omegaCutWord s b
      = 1 + 3^(s+1) * gstNavigationConstant s b := h1.symm.trans h2
  exact Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 3)) (Nat.add_left_cancel h4)

/-- The cut word of the unit origin is the Navigation constant `c s`. -/
theorem pg_cut_word_unit (s : Nat) (hs : 1 ≤ s) :
    GSTGraphV2OmegaWaveLaw.omegaCutWord s 1 = c s := by
  rw [pg_cut_word_is_navigation_constant s 1 hs]
  exact gstNavigationConstant_one s hs

/-- **THE NAVIGATION RECURRENCE IN CUT-WORD FORM.**  `omegaCutWord s (1 + 3m) = c s + 3·4^(3^s)·omegaCutWord (s+1, m)`. -/
theorem pg_cut_word_recurrence (s m : Nat) (hs : 1 ≤ s) :
    GSTGraphV2OmegaWaveLaw.omegaCutWord s (1 + 3*m)
      = c s + 3 * 4^(3^s) * GSTGraphV2OmegaWaveLaw.omegaCutWord (s+1) m := by
  rw [pg_cut_word_is_navigation_constant s _ hs, pg_cut_word_is_navigation_constant (s+1) m (by omega)]
  exact gst_navigation_constant_b1_recurrence s m hs

#print axioms pg_lifted_residue_aux
#print axioms pg_lifted_residue
#print axioms pg_exponent_split
#print axioms pg_mul_mod_right
#print axioms pg_past_add_aux
#print axioms pg_absorb_lift
#print axioms pg_navigation_unit_zero
#print axioms pg_navigation_decomposition_zero
#print axioms pg_navigation_recurrence_all_cuts
#print axioms pg_past_transport_multiplicative
#print axioms pg_past_transport_two_cuts
#print axioms pg_past_transport
#print axioms pg_energy_transport
#print axioms pg_future_plus_past_transport
#print axioms pg_mirror_twice
#print axioms pg_mirror_exchange_via_s2
#print axioms pg_signed_mirror_return_iff
#print axioms pg_lifted_event_is_mirror_image_create
#print axioms pg_lifted_event_is_mirror_image_destroy
#print axioms pg_lifted_event_is_mirror_image_survive
#print axioms pg_mirror_returns_original_event
#print axioms pg_rotation_exchange_iff
#print axioms pg_past_mul3
#print axioms pg_two_cut_compatibility
#print axioms pg_two_cuts_simultaneous
#print axioms pg_cut_word_is_navigation_constant
#print axioms pg_cut_word_unit
#print axioms pg_cut_word_recurrence

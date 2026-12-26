/-
  KF-05 — kills.lean — THE NUMERAL KILLS, LEAN-DECIDED (the finite base of the induction)
  =====================================================================================
  Operation 114 / K-WAVE, seat KF-05. Target of this file: the nine direct kills
  K = 5..13 of the certificate block [5,13] — for every K in that range, 4^K
  contains a ternary digit 2 — each as a DECIDED numeral lemma, plus the compact
  block theorem consumed by the induction's BASE rung (KB-12 module map #7–#9).

  Conventions (frozen with the K-WAVE brief / KB-12 §1):
    * little-endian digit  d p x := (x / 3^p) % 3          (p = 0 is the units trit);
      in Lean core notation this is exactly `(x / 3^p) % 3` with Nat floor division.
    * `4^K` elaborates to `Nat.pow 4 K`, so the charter's statement
      `∃ p, (pow 4 K / pow 3 p) % 3 = 2` is literally `∃ p, (4^K / 3^p) % 3 = 2`.
    * The witness supplied for each K is the FIRST-2 column of 4^K (machine table
      below, big-int exact, two independent methods: divmod chain + modular weapon;
      see K-work/KF-05/{kf05_table.py,kf05_verify.py} and KF-05.md §4).

  Source-of-truth numeric table (ternary big-endian; 2-columns little-endian):
    K   4^K        ternary           span  2-columns           witness p = first2
    5   1024       1101221_3         7     [1, 2]              1   (1024/3 = 341, 341%3 = 2)
    6   4096       12121201_3        8     [2, 4, 6]           2   (4096/9 = 455, 455%3 = 2)
    7   16384      211110211_3       9     [2, 8]              2   (16384/9 = 1820, 1820%3 = 2)
    8   65536      10022220021_3     11    [1, 4, 5, 6, 7]     1   (65536/3 = 21845, 21845%3 = 2)
    9   262144     111022121001_3    12    [4, 6, 7]           4   (262144/81 = 3236, 3236%3 = 2)
    10  1048576    1222021101011_3   13    [7, 9, 10, 11]      7   (1048576/2187 = 479, 479%3 = 2)
    11  4194304    21220002111121_3  14    [1, 6, 10, 11, 13]  1   (4194304/3 = 1398101, ...%3 = 2)
    12  16777216   1011120101000101_3 16   [10]               10  (16777216/59049 = 284, 284%3 = 2)
    13  67108864   11200021111001111_3 17  [10, 14]           10  (67108864/59049 = 1136, 1136%3 = 2)
  Cross-checked: KE-07 certified 2-positions K=12 → [10], K=13 → [10,14] (exact);
  banked strings 4^5, 4^6, 4^7, 4^8, 4^11, 4^12, 4^13 byte-identical (KD-01/KB-12);
  KB-12 ladder log span/first2 agree on all nine rows; Theorem-1 receipts at
  K ∈ {5,8,11} (K = 3m+2): d0 = 1, d1 = 2, 4^K mod 9 = 7.

  KERNEL-COST (why `decide` is trivial here): every numeral is tiny —
  4^13 = 2^26 = 67,108,864 < 2^31; divisors 3^p ≤ 3^10 = 59,049; quotients
  ≤ 1,398,101 < 2^21. `Nat.pow` is structural in the exponent (≤ 13 GMP
  multiplications), `Nat.div`/`Nat.mod` are single GMP operations, `Nat.decEq`
  compares numbers < 2^27 — microseconds, kernel and elaborator alike.
  MEASURED (Lean 4.37.1, this work dir): the whole file elaborates in ≈0.4 s
  wall (toolchain startup dominated); headroom: `decide` closes even
  (4^100 / 3^3) % 3 = 2 (value 2^200) in the same time; negative control:
  `decide` REFUTES a wrong witness, e.g. (4^13 / 3^3) % 3 = 2 (digit there is 1).

  VERIFICATION STATUS (NOT test-free after all): this exact file was compiled
  with vanilla Lean 4.37.1 (elan leanprover/lean4:stable, commit 6be762c,
  no imports, no Mathlib): `lean kills.lean` → exit 0 in ≈0.4 s.
  NOTE on spelling: binders use `Nat` explicitly — the `ℕ` notation is NOT part
  of the core prelude in a no-import file (auto-bound as a universe
  polymorphic variable!); the nine kills need no type ascription at all.

  ALTERNATIVE PROOFS (all routes), for the digit goal `(4^K / 3^p) % 3 = 2`
  with K, p the concrete numerals above:
    (1) `by decide`          — PRIMARY (used below). Pure core Lean 4: the
        elaborator evaluates the closed `Decidable` instance with GMP-backed
        Nat ops and the kernel re-checks the produced proof term. No imports.
        VERIFIED (this file, exit 0).
    (2) `rfl`                — definitional: `Nat.pow/div/mod` reduce on
        literals; e.g. `kill_13` could be `⟨10, rfl⟩`. VERIFIED for all nine
        kills in kf05_routes_test.lean (exit 0).
    (3) `by native_decide`   — compiled evaluation; core Lean 4; always fast.
        VERIFIED for all nine kills in kf05_routes_test.lean (exit 0).
    (4) `by norm_num`        — Mathlib ONLY (norm_num is Mathlib.Tactic.NormNum):
        NOT used here (this file is import-free / core-only); for a Mathlib
        port each kill is `⟨p, by norm_num⟩` (untested — no Mathlib in this
        environment by charter).
    (5) compact theorem via omega (core tactic since Lean v4.3.0):
        `exact kill_5_to_13_disj K (by omega)` — VERIFIED in
        kf05_routes_test.lean (exit 0). The cascade below avoids even this
        dependency (works on any Lean 4.x).
  Per-theorem alternatives (each closes the corresponding digit goal):
    kill_5  : ⟨1, rfl⟩  | ⟨1, by native_decide⟩  | ⟨1, by norm_num⟩ (Mathlib)
    kill_6  : ⟨2, rfl⟩  | ⟨2, by native_decide⟩  | ⟨2, by norm_num⟩ (Mathlib)
    kill_7  : ⟨2, rfl⟩  | ⟨2, by native_decide⟩  | ⟨2, by norm_num⟩ (Mathlib)
    kill_8  : ⟨1, rfl⟩  | ⟨1, by native_decide⟩  | ⟨1, by norm_num⟩ (Mathlib)
    kill_9  : ⟨4, rfl⟩  | ⟨4, by native_decide⟩  | ⟨4, by norm_num⟩ (Mathlib)
    kill_10 : ⟨7, rfl⟩  | ⟨7, by native_decide⟩  | ⟨7, by norm_num⟩ (Mathlib)
    kill_11 : ⟨1, rfl⟩  | ⟨1, by native_decide⟩  | ⟨1, by norm_num⟩ (Mathlib)
    kill_12 : ⟨10, rfl⟩ | ⟨10, by native_decide⟩ | ⟨10, by norm_num⟩ (Mathlib)
    kill_13 : ⟨10, rfl⟩ | ⟨10, by native_decide⟩ | ⟨10, by norm_num⟩ (Mathlib)
-/

-- ------------------------------------------------------------------ the nine kills

-- 4^5 = 1024 = 1101221_3; 2s at columns [1, 2]; first 2 at p = 1 (NOT p = 3:
-- the little-endian trap: 1024/27 = 37 and 37 % 3 = 1; the units trit is the
-- LAST character of the big-endian string). Theorem-1 class (5 = 3·1+2):
-- 1024 mod 9 = 7, so d 0 = 1, d 1 = 2.
theorem kill_5 : ∃ p, (4^5 / 3^p) % 3 = 2 := ⟨1, by decide⟩

-- 4^6 = 4096 = 12121201_3; 2s at [2, 4, 6]; first 2 at p = 2: 4096/9 = 455, 455 % 3 = 2.
theorem kill_6 : ∃ p, (4^6 / 3^p) % 3 = 2 := ⟨2, by decide⟩

-- 4^7 = 16384 = 211110211_3; 2s at [2, 8]; first 2 at p = 2: 16384/9 = 1820, 1820 % 3 = 2.
theorem kill_7 : ∃ p, (4^7 / 3^p) % 3 = 2 := ⟨2, by decide⟩

-- 4^8 = 65536 = 10022220021_3; 2s at [1, 4, 5, 6, 7]; first 2 at p = 1 (Theorem-1
-- class 8 = 3·2+2: 65536 mod 9 = 7): 65536/3 = 21845, 21845 % 3 = 2.
theorem kill_8 : ∃ p, (4^8 / 3^p) % 3 = 2 := ⟨1, by decide⟩

-- 4^9 = 262144 = 111022121001_3; 2s at [4, 6, 7]; first 2 at p = 4:
-- 262144/81 = 3236, 3236 % 3 = 2.
theorem kill_9 : ∃ p, (4^9 / 3^p) % 3 = 2 := ⟨4, by decide⟩

-- 4^10 = 1048576 = 1222021101011_3; 2s at [7, 9, 10, 11]; first 2 at p = 7:
-- 1048576/2187 = 479, 479 % 3 = 2.
theorem kill_10 : ∃ p, (4^10 / 3^p) % 3 = 2 := ⟨7, by decide⟩

-- 4^11 = 4194304 = 21220002111121_3; 2s at [1, 6, 10, 11, 13]; first 2 at p = 1
-- (Theorem-1 class 11 = 3·3+2: 4194304 mod 9 = 7): 4194304/3 = 1398101, ... % 3 = 2.
theorem kill_11 : ∃ p, (4^11 / 3^p) % 3 = 2 := ⟨1, by decide⟩

-- LADDER KILL I (KB-12 module #8): 4^12 = 16777216 = 1011120101000101_3 with a
-- SINGLE 2 at column 10 (KE-07-certified): 16777216/59049 = 284, 284 % 3 = 2.
theorem kill_12 : ∃ p, (4^12 / 3^p) % 3 = 2 := ⟨10, by decide⟩

-- LADDER KILL II: 4^13 = 67108864 = 11200021111001111_3 with 2s at columns
-- [10, 14] (KE-07-certified): 67108864/59049 = 1136, 1136 % 3 = 2.
theorem kill_13 : ∃ p, (4^13 / 3^p) % 3 = 2 := ⟨10, by decide⟩

-- ------------------------------------------------------------- the block theorem

-- COMPACT FORM (charter task 3): the whole finite base of the induction as one
-- theorem — ∀ K ∈ [5, 13]: 4^K contains a ternary 2. Proof: 9 constructor cases
-- referencing the individual kills; the case split is the omega-free core-only
-- cascade `Nat.lt_or_ge K v` (v = 6..13) + `Nat.le_antisymm` + `Nat.le_of_lt_succ`
-- — only core Lean 4 lemmas/tactics (no Mathlib, no rcases/interval_cases/omega).
theorem kill_5_to_13 : ∀ K : Nat, 5 ≤ K → K ≤ 13 → ∃ p, (4^K / 3^p) % 3 = 2 := by
  intro K h5 h13
  -- omega-free core-only cascade (Nat.lt_or_ge + Nat.le_antisymm +
  -- Nat.le_of_lt_succ; every leaf pins K to an exact numeral then cites the kill)
  cases Nat.lt_or_ge K 6 with
  | inl h =>
      have e : K = 5 := Nat.le_antisymm (Nat.le_of_lt_succ h) h5
      subst e
      exact kill_5
  | inr h6 =>
      have h6 : 6 ≤ K := h6
      cases Nat.lt_or_ge K 7 with
      | inl h =>
          have e : K = 6 := Nat.le_antisymm (Nat.le_of_lt_succ h) h6
          subst e
          exact kill_6
      | inr h7 =>
          have h7 : 7 ≤ K := h7
          cases Nat.lt_or_ge K 8 with
          | inl h =>
              have e : K = 7 := Nat.le_antisymm (Nat.le_of_lt_succ h) h7
              subst e
              exact kill_7
          | inr h8 =>
              have h8 : 8 ≤ K := h8
              cases Nat.lt_or_ge K 9 with
              | inl h =>
                  have e : K = 8 := Nat.le_antisymm (Nat.le_of_lt_succ h) h8
                  subst e
                  exact kill_8
              | inr h9 =>
                  have h9 : 9 ≤ K := h9
                  cases Nat.lt_or_ge K 10 with
                  | inl h =>
                      have e : K = 9 := Nat.le_antisymm (Nat.le_of_lt_succ h) h9
                      subst e
                      exact kill_9
                  | inr h10 =>
                      have h10 : 10 ≤ K := h10
                      cases Nat.lt_or_ge K 11 with
                      | inl h =>
                          have e : K = 10 := Nat.le_antisymm (Nat.le_of_lt_succ h) h10
                          subst e
                          exact kill_10
                      | inr h11 =>
                          have h11 : 11 ≤ K := h11
                          cases Nat.lt_or_ge K 12 with
                          | inl h =>
                              have e : K = 11 := Nat.le_antisymm (Nat.le_of_lt_succ h) h11
                              subst e
                              exact kill_11
                          | inr h12 =>
                              have h12 : 12 ≤ K := h12
                              cases Nat.lt_or_ge K 13 with
                              | inl h =>
                                  have e : K = 12 := Nat.le_antisymm (Nat.le_of_lt_succ h) h12
                                  subst e
                                  exact kill_12
                              | inr h13' =>
                                  have h13' : 13 ≤ K := h13'
                                  have e : K = 13 := Nat.le_antisymm h13 h13'
                                  subst e
                                  exact kill_13

-- DISJUNCTION VARIANT of the same finite enumeration (same 9 leaves; spelled
-- over the explicit membership disjunction, useful when the caller has the
-- class analysis instead of the bounds):
theorem kill_5_to_13_disj : ∀ K : Nat,
    (K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12 ∨ K = 13) →
    ∃ p, (4^K / 3^p) % 3 = 2 := by
  intro K h
  cases h with
  | inl e => subst e; exact kill_5
  | inr h => cases h with
    | inl e => subst e; exact kill_6
    | inr h => cases h with
      | inl e => subst e; exact kill_7
      | inr h => cases h with
        | inl e => subst e; exact kill_8
        | inr h => cases h with
          | inl e => subst e; exact kill_9
          | inr h => cases h with
            | inl e => subst e; exact kill_10
            | inr h => cases h with
              | inl e => subst e; exact kill_11
              | inr h => cases h with
                | inl e => subst e; exact kill_12
                | inr e => subst e; exact kill_13

-- ------------------------------------------------------- the quiet form (bridge)

-- KB-12 §3.6 Lean shape: `quiet x := ∀ p, d p x ≠ 2` with `d p x = (x / 3^p) % 3`;
-- stated here unfolded (defeq to that shape, no extra definitional unfolding
-- needed by consumers of this file).
def quiet (x : Nat) : Prop := ∀ p : Nat, (x / 3^p) % 3 ≠ 2

-- The BASE block in the ¬quiet spelling consumed by the skeleton's BASE rung
-- (KB-12 module #9), derived from the block theorem above in one line.
theorem not_quiet_5_to_13 : ∀ K : Nat, 5 ≤ K → K ≤ 13 → ¬ quiet (4^K) :=
  fun K h5 h13 hq => (kill_5_to_13 K h5 h13).elim fun p hp => hq p hp

/-
  PORTING NOTES (KB-12 §3.6/§3.7 module map):
  * This file supplies modules #7 (LadderSmall digit facts), #8 (LadderKills)
    and #9 (BaseCases ∀ K ∈ [5,13] ∃ p, d p (4^K) = 2) in the ∃-witness form,
    plus the ¬quiet block (not_quiet_5_to_13) for the skeleton's BASE rung.
  * No imports, no Mathlib, no sorry/axiom/native-only steps: every kill is a
    closed `decide` on numerals < 2^27; the two block theorems are pure
    term/tactic core Lean 4. On a Mathlib toolchain the same goals close with
    `⟨p, by norm_num⟩` and `interval_cases K` respectively.
  * Witnesses machine-audited: K-work/KF-05/kf05_verify.py extracts every
    witness below and re-checks (4^K / 3^p) % 3 = 2 against the two-method
    big-int table (kf05_table.py) — 9/9 exact.
  * File compiled clean: `lean kills.lean` → exit 0, ≈0.4 s, Lean 4.37.1,
    vanilla (no imports). Route receipts (rfl/native_decide/omega):
    kf05_routes_test.lean → exit 0. Re-verify with any Lean 4.x:
      lean kills.lean && lean kf05_routes_test.lean
-/

-- ═══════════════════════════════════════════════════════════════════
-- KG-06 INDEPENDENT AXIOM AUDIT (appended by the adversarial auditor;
-- kills.lean itself carries no #print axioms section — this adds it).
-- Expected: standard three only; NO sorryAx, NO Lean.ofReduceBool
-- (the primary route is kernel `decide`, not native_decide).
-- ═══════════════════════════════════════════════════════════════════
#print axioms kill_5
#print axioms kill_6
#print axioms kill_7
#print axioms kill_8
#print axioms kill_9
#print axioms kill_10
#print axioms kill_11
#print axioms kill_12
#print axioms kill_13
#print axioms kill_5_to_13
#print axioms kill_5_to_13_disj
#print axioms not_quiet_5_to_13

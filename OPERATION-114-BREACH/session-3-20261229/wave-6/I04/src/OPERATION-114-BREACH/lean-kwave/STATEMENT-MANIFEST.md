# STATEMENT MANIFEST — LEAN-BUNDLE (Operation 114 / K-WAVE)

Every theorem and definition in the bundle, with its Lean statement
(character-for-character, modulo binder sugar), its status, its
mathematical source (the seat report that owns the mathematical content)
and its dependencies (in-file proof dependencies; NO file imports another,
and no external mathematical content enters except the two named open
lemmas). Notation: `d p x = (x / 3^p) % 3`; `quiet x := ∀ p, d p x ≠ 2`.

Status legend:
- **PROVED** — unconditional, kernel-checked (Lean 4.37.1 core, exit 0).
- **PROVED-COND(h)** — the PROOF is fully kernel-checked; the mathematical
  statement carries the named hypothesis parameter(s) h, which are the
  open lemmas of §SOCKETS below.

---

## THE TWO SOCKETS (the only unproved content in the corpus)

| name | Lean statement | status | mathematical source |
|---|---|---|---|
| **L1_EXCL** | `∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4^(3*v+1))` | **HYPOTHESIS (OPEN)** — the F1 face of ABSORB-TERMINATE: no v ≥ 2 other than v = 4 has 4^(3v+1) quiet. The `v ≠ 4` exception is architectural: v = 4 ⟺ K = 13 is the stall, supplied unconditionally by `kill_13`. Machine evidence to v = 3000; window machine exhausted first2(4^v) ≤ 6. | KF-04 §1/§7 (statement frozen); KB-12 §3.6; brief §3 (L1-POWER); the KC-07 reduction PRIM-EXCL |
| **L0_EXCL** | `∀ v, 1 ≤ v → ¬ quiet (4^(3*v))` | **HYPOTHESIS (OPEN)** — the F0 face of ABSORB-TERMINATE: no v ≥ 1 has 4^(3v) quiet (no exception — the v = 4 ⟺ K = 12 instance is both a banked kill and an instance of this hypothesis). Machine evidence to v = 3000. | KF-04 §1/§7 (frozen); KB-12 §3.6; brief §3 (L0r-POWER) |
| L1_POWER (equivalent form) | `∀ m, 2 ≤ m → quiet (4^(3*m+1)) → quiet (4^m)` | HYPOTHESIS (OPEN) — the descent form of L1-EXCL; implied by it via the PROVED bridge `L1_POWER_of_EXCL` | KB-12 §3.4; KF-04 §1 |
| L0r_POWER (equivalent form) | `∀ m, 2 ≤ m → quiet (4^(3*m)) → quiet (4^m)` | HYPOTHESIS (OPEN) — the descent form of L0-EXCL; implied by it via the PROVED bridge `L0r_POWER_of_EXCL` | KB-12 §3.4; KF-04 §1 |

Through the banked KC-07 reduction both sockets collapse to PRIM-EXCL (no
power of 2 is a non-quiet F0/F1 primitive) behind the window machine.

---

## lean/theorem1.lean — KF-01, namespace KF01 (all PROVED, unconditional)

| theorem | Lean statement | status | math source | dependencies |
|---|---|---|---|---|
| `ternary_digit` (def) | `ternary_digit (p X : Nat) : Nat := (X / 3 ^ p) % 3` | def (frozen campaign digit function) | brief §1/§5; KB-12 §3.6 | — |
| `digit1_of_mod9` | `(X : Nat) → X % 9 = 7 → (X / 3) % 3 = 2` | PROVED | KF-01 §3 (Bridge D) | omega (Presburger; div/mod by numerals 9, 3) |
| `mul16_mod9` | `(y : Nat) → y % 9 = 1 → (y * 16) % 9 = 7` | PROVED | KF-01 §3 (Bridge R) | omega |
| `mul64_mod9` | `(y : Nat) → y % 9 = 1 → (y * 64) % 9 = 1` | PROVED | KF-01 §3 (Bridge I-step) | omega |
| `pow64_mod9` | `(m : Nat) : 64 ^ m % 9 = 1` | PROVED | KF-01 §2 (Claim I) | induction on m; `mul64_mod9`; `Nat.pow_succ` |
| `pow4_3m2_eq` | `(m : Nat) : 4 ^ (3 * m + 2) = 64 ^ m * 16` | PROVED (axioms: [propext]) | KF-01 §3 (factorization (F)) | `Nat.pow_add`, `Nat.pow_mul`, closed numerals (rfl) |
| `pow4_3m2_mod9` | `(m : Nat) : (4 ^ (3 * m + 2)) % 9 = 7` | PROVED | KF-01 §3 (residue (R)) | `pow4_3m2_eq`, `mul16_mod9`, `pow64_mod9` |
| **`pow4_r2_kill`** (THE THEOREM, charter-literal) | `(m : Nat) : (4 ^ (3 * m + 2) / 3 ^ 1) % 3 = 2` | PROVED | **THEOREM 1**, brief §2 ("r=2 rung, PROVED unconditional": 16u³ = 7 or 2 mod 9 ⟹ 4^(3m+2) always has a 2 — the 7-case, unconditional, ALL m ≥ 0); KF-01 §5 | `Nat.pow_one`, `digit1_of_mod9`, `pow4_3m2_mod9` |
| `pow4_r2_digit1` | `(m : Nat) : ternary_digit 1 (4 ^ (3 * m + 2)) = 2` | PROVED | same, in the campaign digit function | `pow4_r2_kill` (defeq) |
| `r2_face_kill` | `(K : Nat) → K % 3 = 2 → ∃ p, ternary_digit p (4 ^ K) = 2` | PROVED | the reduction's consumption form (KB-12 §3.3 rung R2; KB-09 Link 1); witness p = 1 | omega (K = 3*(K/3)+2), `pow4_r2_digit1` |

Axiom receipt: KF-01's `check_audit.lean` (recompiled exit 0 at assembly):
9/9 theorem lines standard-three-or-fewer (`pow4_3m2_eq`: [propext]).

## lean/mod8_lemma.lean — KF-02 (all PROVED, unconditional)

| theorem | Lean statement | status | math source | dependencies |
|---|---|---|---|---|
| `three_pow_mod8` | `(j : Nat) : 3 ^ j % 8 = 1 ∨ 3 ^ j % 8 = 3` | PROVED | KF-02 §Claim 0 (the mod-8 cycle) | induction on j; `Nat.pow_succ`, `Nat.mul_mod`, decide |
| `three_pow_ge9` | `{j : Nat} → 2 ≤ j → 9 ≤ 3 ^ j` | PROVED | KF-02 §Claim 1 (size) | `Nat.pow_le_pow_right` |
| `pow2_ge10_imp` | `∀ e : Nat, 10 ≤ 2 ^ e → 3 ≤ e` | PROVED | KF-02 §Claim 2 (exponent) | nested cases + decide + omega |
| `pow2_mod8` | `{e : Nat} → 3 ≤ e → 2 ^ e % 8 = 0` | PROVED | KF-02 §Claim 3 (mod 8 of big powers of 2) | omega regroup, `Nat.pow_add`, `Nat.mul_mod_right` |
| **`mod8_lemma`** (THE LEMMA, full form) | `∀ j : Nat, (∃ e : Nat, 3 ^ j + 1 = 2 ^ e) ↔ (j = 0 ∨ j = 1)` | PROVED | the elementary Catalan replacement inside brief §2 THEOREM PP ("3^j+1 = 2^e iff j in {0,1}"); KC-07 Theorem KC07-A(c); KF-02 | `three_pow_mod8`, `three_pow_ge9`, `pow2_ge10_imp`, `pow2_mod8`, omega, decide |
| `mod8_shift_iff` | `{j : Nat} → 1 ≤ j → ((∃ e, 3 ^ j + 1 = 2 ^ e) ↔ j = 1)` | PROVED | KF-02 Corollary 1 (charter headline, shifts j ≥ 1) | `mod8_lemma` |
| `pow2_ge8` | `{e : Nat} → 3 ≤ e → 8 ≤ 2 ^ e` | PROVED | KF-02 (helper for e = 2 pinning) | `Nat.pow_le_pow_right` |
| `pow2_eq4` | `{e : Nat} → 2 ^ e = 4 → e = 2` | PROVED | KF-02 (helper) | `pow2_ge8`, decide, omega |
| `mod8_shift` | `{j e : Nat} → 1 ≤ j → 3 ^ j + 1 = 2 ^ e → j = 1 ∧ e = 2` | PROVED | KF-02 Corollary 2 — the exact form KC-07-A(c) consumes (the factor is exactly 4) | `mod8_shift_iff`, `pow2_eq4` |

Axiom receipt: in-file `#print axioms` ×9 — all standard-three-or-fewer
(CI-audited every run).

## lean/odd2_lemma.lean — KF-02 (all PROVED, unconditional)

| theorem | Lean statement | status | math source | dependencies |
|---|---|---|---|---|
| `odd2_mod3` | `(u : Nat) : 2 ^ (2 * u + 1) % 3 = 2` | PROVED | KF-02 (A) engine form (the mod-3 kill at digit 0: 2 ≡ −1 mod 3) | induction on u; `Nat.pow_add`, `Nat.mul_mod`, decide |
| `pow2_mod9_cycle` | `(e : Nat) : 2 ^ (e + 6) % 9 = 2 ^ e % 9` | PROVED | KF-02 (B) step 1 (2^6 = 64 ≡ 1 mod 9) | decide + `Nat.mul_mod`, `Nat.mod_mod` |
| `pow2_mod9_reduce` | `(k : Nat) → ∀ e, 2 ^ (6 * k + e) % 9 = 2 ^ e % 9` | PROVED | KF-02 (B) step 2 (exponent reduction mod 6) | induction on k; `pow2_mod9_cycle` |
| `lt_three_cases` | `{m : Nat} → m < 3 → m = 0 ∨ m = 1 ∨ m = 2` | PROVED | KF-02 (core-free three-case exhaustion, no interval_cases in core) | nested `cases` + omega |
| **`odd2_mod9`** (THE BANKED FORM) | `(u : Nat) : 2 ^ (2*u+1) % 9 = 2 ∨ 2 ^ (2*u+1) % 9 = 5 ∨ 2 ^ (2*u+1) % 9 = 8` | PROVED | **THEOREM ODD-2**, brief §2 ("2^(2u+1) mod 9 in {2,5,8} — odd powers of 2 die in first two digits") | `lt_three_cases`, `pow2_mod9_reduce`, decide |
| `trit_receipts` | `2 % 3 = 2 ∧ 5 % 3 = 2 ∧ 8 % 3 = 2 ∧ (5 / 3) % 3 = 1 ∧ (8 / 3) % 3 = 2` | PROVED (depends on NO axioms) | KF-02 (C) trit receipts (2 = 2₃; 5 = 12₃; 8 = 22₃ — every residue has d_0 = 2) | decide |
| `mod3_of_mod9` | `(x : Nat) : x % 9 % 3 = x % 3` | PROVED | KF-02 (consistency: mod 3 factors through mod 9) | omega |
| `odd2_mod3_from_mod9` | `(u : Nat) : 2 ^ (2 * u + 1) % 3 = 2` | PROVED | KF-02 ((B) reproves (A)) | `mod3_of_mod9`, `odd2_mod9` |
| `face_2_4a` | `(a : Nat) : 4 * (2 * 4 ^ a) ^ 3 = 2 ^ (6 * a + 5)` | PROVED | KF-02 (D) the KC-07 usage face (pure power bookkeeping) | `Nat.pow_mul`, `Nat.mul_pow`, `Nat.pow_add`, omega |
| `face_2_4a_dead` | `(a : Nat) : 2 ^ (6 * a + 5) % 3 = 2` | PROVED | KF-02 (D): 6a+5 is an odd exponent — the face dies at digit 0 | `odd2_mod3` |
| `face_2_4a_trit0` | `(a : Nat) : (4 * (2 * 4 ^ a) ^ 3) % 3 = 2` | PROVED | KF-02 (D) packaged: the whole 2·4^a chain's F0/F1 face has trit 0 = 2 (DEAD) | `face_2_4a`, `face_2_4a_dead` |
| `kc07_a_odd_faces` | `(w : Nat) → w % 2 = 1 → (2 ^ (3 * w)) % 3 = 2 ∧ (2 ^ (3 * w + 2)) % 3 = 2` | PROVED | KF-02 §(D), Theorem KC07-A(a) packaged: n = 2^w, w odd ⟹ both faces ≡ 2 mod 3 ⟹ n ∉ F0 ∪ F1 | `odd2_mod3`, omega |

Axiom receipt: in-file `#print axioms` ×12 — 11 standard-three-or-fewer +
`trit_receipts` with NONE (CI-audited every run).

## lean/kills.lean — KF-05 (all PROVED, unconditional)

| theorem | Lean statement | status | math source | dependencies |
|---|---|---|---|---|
| `kill_5` | `∃ p, (4^5 / 3^p) % 3 = 2` (witness ⟨1⟩) | PROVED (kernel decide) | KB-12 module #7 LadderSmall row K=5 (4^5 = 1101221₃, first2 = 1); KF-05 | decide on numerals |
| `kill_6` | `∃ p, (4^6 / 3^p) % 3 = 2` (⟨2⟩) | PROVED | KB-12 row K=6 (12121201₃, first2 = 2); KF-05 | decide |
| `kill_7` | `∃ p, (4^7 / 3^p) % 3 = 2` (⟨2⟩) | PROVED | KB-12 row K=7 (211110211₃, first2 = 2); KF-05 | decide |
| `kill_8` | `∃ p, (4^8 / 3^p) % 3 = 2` (⟨1⟩) | PROVED | KB-12 row K=8 (10022220021₃, first2 = 1); KF-05 | decide |
| `kill_9` | `∃ p, (4^9 / 3^p) % 3 = 2` (⟨4⟩) | PROVED | KB-12 row K=9 (111022121001₃, first2 = 4); KF-05 | decide |
| `kill_10` | `∃ p, (4^10 / 3^p) % 3 = 2` (⟨7⟩) | PROVED | KB-12 row K=10 (1222021101011₃, first2 = 7); KF-05 | decide |
| `kill_11` | `∃ p, (4^11 / 3^p) % 3 = 2` (⟨1⟩) | PROVED | KB-12 row K=11 (21220002111121₃, first2 = 1); KF-05 | decide |
| **`kill_12`** (LADDER KILL I) | `∃ p, (4^12 / 3^p) % 3 = 2` (⟨10⟩) | PROVED | KB-12 module #8; brief §2 ladder kill "4^12 = 1011120101000101₃ (contains 2)"; KE-07 certified single 2 at col 10; KF-05 | decide |
| **`kill_13`** (LADDER KILL II) | `∃ p, (4^13 / 3^p) % 3 = 2` (⟨10⟩) | PROVED | KB-12 module #8; brief §2 ladder kill "4^13 = 11200021111001111₃ (contains 2)"; KE-07 certified 2s at cols {10, 14}; KF-05. The STALL KILL — the descent's m = 4 exception (4^4 = 100111₃ is quiet), consumed by `L1_POWER_of_EXCL` | decide |
| `kill_5_to_13` | `∀ K : Nat, 5 ≤ K → K ≤ 13 → ∃ p, (4^K / 3^p) % 3 = 2` | PROVED | KB-12 module #9 BaseCases (the compact block form); KF-05 | the nine kills; core cascade `Nat.lt_or_ge`/`Nat.le_antisymm` (omega-free) |
| `kill_5_to_13_disj` | `∀ K, (K = 5 ∨ … ∨ K = 13) → ∃ p, (4^K / 3^p) % 3 = 2` | PROVED | KF-05 (disjunction variant of the block) | the nine kills |
| `quiet` (def) | `quiet (x : Nat) : Prop := ∀ p : Nat, (x / 3^p) % 3 ≠ 2` | def (unfolded KB-12 §3.6 spelling; provably the same predicate as certificate.lean's — KG-06 `kg06_defs_equiv.lean`) | KB-12 §3.6 | — |
| `not_quiet_5_to_13` | `∀ K : Nat, 5 ≤ K → K ≤ 13 → ¬ quiet (4^K)` | PROVED | KB-12 module #9, the ¬quiet spelling consumed by the skeleton's BASE rung; KF-05 | `kill_5_to_13` |

Axiom receipt: KG-06's `kg06_audit_kills.lean` (recompiled exit 0 at
assembly): **12/12 theorems depend on NO axioms at all** (kernel `decide`,
not native_decide).

## lean/certificate.lean — KF-04, the master file

Defs (frozen, KB-12 §3.6 — statement-freeze table KF-04 §1, line-audited
by KG-06): `d`, `quiet`, `F0` (`quiet (n^3)`), `F1` (`quiet (4 * n^3)`),
`L1_EXCL`, `L0_EXCL`, `L1_POWER`, `L0r_POWER` (see §SOCKETS).

| theorem | Lean statement | status | math source | dependencies |
|---|---|---|---|---|
| `exists_of_not_quiet` | `¬ quiet x → ∃ p, d p x = 2` | PROVED | KF-04 §2 (classical conversion) | `Classical.byContradiction` |
| `not_quiet_of_exists` | `(∃ p, d p x = 2) → ¬ quiet x` | PROVED (constructive) | KF-04 §2 | — |
| `pow64_mod9` | `(64^m) % 9 = 1` | PROVED | Theorem 1 inline (KF-01's module re-implemented per charter) | induction, `Nat.mul_mod` |
| `thm1_mod` | `(4^(3*m+2)) % 9 = 7` | PROVED | Theorem 1 inline (route: 4^(3m+2) = 64^m·16) | `pow64_mod9`, `Nat.pow_add/mul` |
| `d1_of_mod9` | `x % 9 = 7 → d 1 x = 2` | PROVED | Theorem 1 inline (7 = 21₃) | omega |
| **`thm1`** | `(m : Nat) : d 1 (4^(3*m+2)) = 2` | PROVED (unconditional — THEOREM 1, the r=2 rung, all m ≥ 0) | brief §2 THEOREM 1; KF-01 (module re-implemented inline); KF-04 §3 | `thm1_mod`, `d1_of_mod9` |
| `face_arith1` | `4^(3*m+1) = 4 * (4^m)^3` | PROVED | KF-04 §4 (KB-12 row 5, FaceArith F1) | core pow rewrites |
| `face_arith0` | `4^(3*m) = (4^m)^3` | PROVED | KF-04 §4 (FaceArith F0) | `Nat.pow_mul` |
| `pow4_F1_iff` | `F1 (4^m) ↔ quiet (4^(3*m+1))` | PROVED | KF-04 §4 (KB-12 row 6, Pow2Face F1) | `face_arith1` |
| `pow4_F0_iff` | `F0 (4^m) ↔ quiet (4^(3*m))` | PROVED | KF-04 §4 (Pow2Face F0) | `face_arith0` |
| `kill_12` | `∃ p, d p (4^12) = 2` (⟨10⟩) | PROVED | inline ladder kill (KB-12 row 8; KE-07; KF-05) | decide |
| `kill_13` | `∃ p, d p (4^13) = 2` (⟨10⟩) | PROVED | inline ladder/stall kill (KB-12 row 8; KE-07; KF-05) | decide |
| `not_quiet_pow12` | `¬ quiet (4^12)` | PROVED | KF-04 §5 | `kill_12`, `not_quiet_of_exists` |
| `not_quiet_pow13` | `¬ quiet (4^13)` | PROVED | KF-04 §5 (consumed by the bridge: the v = 4 stall instance) | `kill_13`, `not_quiet_of_exists` |
| `base_5_13` | `∀ K, 5 ≤ K → K ≤ 13 → ∃ p, d p (4^K) = 2` | PROVED | KF-04 §5 (KB-12 rows 7+9, the direct block; witness table (5,1)(6,2)(7,2)(8,1)(9,4)(10,7)(11,1)(12,10)(13,10), two-method machine-verified + kernel-decided) | omega 9-way split; `rcases`; decide per leaf |
| `strongRecManual` | `{P : Nat → Prop} → (∀ K, (∀ m, m < K → P m) → P K) → ∀ K, P K` | PROVED | KF-04 §6 (KB-12 row 18; the manual double-Nat trick, zero core-API dependence) | ordinary induction, `Nat.not_lt_zero`, `Nat.le_of_lt_succ` |
| (example) | core `Nat.strongRecOn` receipt, identical step shape | PROVED (receipt) | KF-04 §6 | `Nat.strongRecOn` (core 4.37.1) |
| **`certificate_B`** | `(h1 : L1_POWER) → (h0 : L0r_POWER) → ∀ K ≥ 5, ∃ p, d p (4^K) = 2` | **PROVED-COND(L1_POWER, L0r_POWER)** — the descent skeleton: strong induction on K; K ≤ 13 base block; K ≥ 14 rung dispatch; R2 unconditional; R1/R0 via the two hypothesis invocations `h1 m (by omega) hq3m1` / `h0 m (by omega) hq3m` — the ONLY unproved lines | KB-12 §3.4 (module row 20); KF-04 §7; brief §3 (the reduction) | `strongRecManual`, `base_5_13`, `thm1`, the two sockets |
| **`erdos_ternary_pow4`** | `(h1 : L1_EXCL) → (h0 : L0_EXCL) → ∀ K ≥ 5, ∃ p, d p (4^K) = 2` | **PROVED-COND(L1_EXCL, L0_EXCL)** — THE MASTER STATEMENT: character-for-character the brief §1 TARGET as a conditional theorem. Axioms: [propext, Classical.choice, Quot.sound] | KB-12 §3.3 (module row 19); KF-04 §8; brief §1/§3 | `strongRecManual`, `thm1`, `kill_12`, `kill_13`, `base_5_13` (via structure), `exists_of_not_quiet`, h1/h0 |
| `L1_POWER_of_EXCL` | `(h1 : L1_EXCL) → ¬ quiet (4^13) → L1_POWER` | PROVED (the A→B bridge, socket #1: EXCL + the stall kill ⟹ POWER) | KF-04 §9 (this seat's contribution) | `not_quiet_pow13`, `absurd` |
| `L0r_POWER_of_EXCL` | `(h0 : L0_EXCL) → L0r_POWER` | PROVED (bridge, socket #2: vacuous — L0-EXCL has no exception) | KF-04 §9 | `absurd` |
| **`erdos_ternary_pow4'`** | `(h1 : L1_EXCL) → (h0 : L0_EXCL) → ∀ K ≥ 5, ∃ p, d p (4^K) = 2` | **PROVED-COND(L1_EXCL, L0_EXCL)** — same statement as A, proved THROUGH B's strong-induction skeleton (the receipt that B's hypotheses are strictly weaker) | KF-04 §9 | `certificate_B`, `L1_POWER_of_EXCL`, `L0r_POWER_of_EXCL`, `not_quiet_pow13` |

Axiom receipt: in-file `#print axioms` ×3 (the three mains) — all
[propext, Classical.choice, Quot.sound]; `#check` prints the three frozen
signatures verbatim (statement-freeze guard: any drift changes the log).

---

## negative/ (expected-to-FAIL controls — the failures ARE the receipts)

| file | content | expected refusal (observed at assembly) | source |
|---|---|---|---|
| `probe6_negative.lean` | `example : d 9 (4^12) = 2` and `d 11 (4^12) = 2` (wrong witness columns) | `decide` **proves the propositions FALSE** — the kernel genuinely evaluates; the true single 2 is at col 10 | KF-04 §4.8/§5.2 |
| `probe7_negative.lean` | `example (K) (hK : K % 3 = 1) (hK5 : 5 ≤ K) : 13 ≤ K → 5 ≤ (K-1)/3` (the FALSE stall lemma) | omega refuses with counterexample `a ≤ 4, a ≥ 4` (a := (K−1)/3) — K = 13, m = 4 is the stall; this is WHY the base block must reach K = 13 and kill_13 is unavoidable | KF-04 §5.1 |
| `probe8_negative.lean` | `example : ((4:Nat)^12 / 3^10) % 3 = 1` (wrong digit value) | `decide` **proves it FALSE** (true value 2) | KF-04 §4.8 |
| `kg06_probe_shape_fail.lean` | certificate.lean + weakened `L1_EXCL_wk : ∀ v, 5 ≤ v → ¬ quiet (4^(3*v+1))` offered to `erdos_ternary_pow4` | omega refuses with counterexample `2 ≤ a ≤ 3` (a := v) — the certificate genuinely invokes h1 at v ∈ {2,3} ⟺ K ∈ {7,10}: the hypothesis shape is load-bearing, no stronger shape accepted, no weaker shape suffices | KG-06 §3.2b (machine probe) |

---

## Verification summary (assembly, Lean 4.37.1, exit codes)

- 5/5 certificate files: exit 0, zero diagnostics.
- 4/4 negative controls: exit ≠ 0 with exactly the refutation messages above.
- Hygiene: no sorry/admit/native_decide/axiom/import in code (comment-stripped grep).
- Axioms: 24/24 in-file lines standard-three-or-fewer (+1 none-line); external
  receipts recompiled at assembly: check_audit.lean exit 0 (9/9 clean),
  kg06_audit_kills.lean exit 0 (12/12 no axioms).
- Byte-integrity: 9/9 files sha256-identical to the seat artifacts (CHECKSUMS.sha256).
- Full `./run_ci.sh`: exit 0, ALL GREEN, ≈5.5 s wall.

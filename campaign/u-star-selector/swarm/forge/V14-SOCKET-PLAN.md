# V14-SOCKET-PLAN.md — THE SOCKET'S FINAL ATTACK PLAN (Wave V, Operation 128)

**THE CAMPAIGN'S NEXT OBJECTIVE: kill C11b, the u*-socket.** Sources: GSTUSTARSocket.lean (the
six statements, statements-only, V12-landed at repo root on `astra/u-star-selector`); A19 §(1)–(5)
+ WHY IT KILLS + WHAT REMAINS route (b); I29 (T8/T9/T12); I05/A06 (the warm-up family); A16/A25
(the D1 walk algebra + spine); V15-HONEST-LEDGER §3 (the socket's ledger entry); THE-BREAKTHROUGH
§6 (the two-theorem shape); FINAL-VERDICT Gate-2 findings (RGC rider, T5 seam). **V04-CLOSURE-
TABLE.md does not exist** (glob-verified again this wave — the two Wave-F consistency debts it was
to close remain open per V15 §5; this plan does not need them). Every number below is a receipt or
is labeled open. Plan law: nothing here smuggles the socket — Theorem B is named as the load-bearing
open core at every surface.

## §0 THE OBJECT (one paragraph)

`u* = log 4 / 3 ∈ ℤ₃` (unit ≡ 1 mod 3, ≡ 7 mod 9 — head-legal; digits `121022010212…₃`;
`exp(3u*) = 4 [MOD 3^40]`; `3u* = 2·log(−2) [MOD 3^60]`; no rational of height ≤ 3^20). The war
is compressed to one question: **does `M_∞ := {j : j·u* ∈ E}` (`E` = the 3-adic Cantor set) meet
the positive integers?** `M_∞ = u*⁻¹·E` carries the exact IFS `M_∞ = 3·M_∞ ⊔ (u*⁻¹ + 3·M_∞)`
(d ≤ 20 receipts; φ-images ≡ 0, 1 mod 3, disjoint; census `|M_d| = 2^d`), its translation
`u*⁻¹` is IRRATIONAL (`u* ∉ ℚ` = banked MahlerSharp via `3u* = 2·log(−2)`), integrality of a path
through the anchor tree `M_•` is governed by the exact per-level DECIMATION RECURSION
`digit_w (j·u*) = (q_w + γ_w (a_w)) % 3` (9999/9999 at death levels), and the m-strata version
(`SURV_L`, census `2^L` exactly, 128 at L = 7) is the LEVEL-LOCAL, REDUCIBLE model of the repo
survivor tree (head contact `digit₁(4^m) = digit₀(m·u*)`; trees agree at L = 1, diverge from
L = 2; overlap 25/128 at L = 7). The socket's honest limits are MEASURED: γ_w is uniform thirds
(349404/349744/349428 at w = 20) with UNBOUNDED memory (no factorization `M_w → M_{w−s}`, any
s ≥ 1, w = 6..18) — NOT finitely tableable; every finite level keeps integer survivors — no finite-W
residue table decides it. The attack is therefore TWO theorems:

* **THEOREM A — `m_strata_decimation_stabilized`** (GSTUSTARSocket §5): the Φ_w stabilization
  via Seam Law 6 — the level-local decimation automaton `T*` as a finite object.
* **THEOREM B — the irrational shift exclusion** (§§3–7 of the socket file, culminating in
  `UstarSocket : ∀ j ≥ 1, ∃ w, udigit j w = 2`): the MahlerSharp-shaped kill on
  `M_∞ = 3·M_∞ ⊔ (u*⁻¹ + 3·M_∞)` with `u*⁻¹ ∉ ℚ`.

---

## §1 THEOREM A — the Φ_w stabilization (Law 6): exact proof steps

**Statement** (already landed, statements-only): `StabilizedDecimation` = (i) the level-local
exp window — `∀ w s, 1 ≤ w → w ≤ s → ∀ m, digit3 (4^m) w = PhiExp w ((ustarL s * m) % 3^(w+1))`
(row `w` of `4^m` is the truncated-exp read of the u*-window, from ANY ladder depth `s ≥ w`);
(ii) head contact `digit3 (4^m) 1 = udigit m 0`; (iii) the step law
`digit3 (4^(r + t·3^(w−1))) w = (digit3 (4^r) w + t) % 3` (`t < 3`, `w ≥ 1`). Companion outputs:
`surv_census` (`|SURV_L| = 2^L` exactly), `surv7_is_the_banked_table` (SURV_7 = the 128 of
`survivorTable7`), `linear_model_receipts`, `head_contact`, `strata_ride_iff_shadow`.

### A.0 The coherence pre-step (shared by everything)
Prove `ustar_coherent` (`ustarL L % 3^s = ustar s` for `s − 1 ≤ L`) by induction on `L` on the
SEAM LAW 6 RECEIPTS: `lteCoeff_step_mod` (GSTNavigationUnitTail.lean:36 — each cube lift
preserves the residue mod `3^(s+1)`) + `c_mod243_stable` (ErdosTernary2.lean:3086). Same proof
as GSTUSTARSpine's `lteCoeff_digits_stabilize` / `uStarMod_coherent` — port, don't re-derive.
Consequence: the window read is **s-independent** (any depth `s ≥ w` computes the same
`u*·m mod 3^(w+1)`). Receipts: A19 Hensel/Newton ladder 1→64 digits; A25 two-method match
`u_80 ≡ u_100 [MOD 3^81]`; ladder `7, 16, 178, 664 [MOD 3^(2..5)]`, `u* ≡ 664 [MOD 2187]`.

### A.1 Step (iii) — the step law, from `shadow_child_top`
1. LTE rung (banked `pow4_three_power_lte_exact`): `4^(3^(w−1)) = 1 + 3^w·lteCoeff (w−1)`.
2. Binomial: `4^(r + t·3^(w−1)) = 4^r·(1 + 3^w·c)^t ≡ 4^r + t·3^w·c·4^r [MOD 3^(w+1)]`
   (the square term dies: `3^(2w) ≥ 3^(w+1)` for `w ≥ 1`).
3. Unit heads: `c = lteCoeff (w−1) ≡ 1 [MOD 3]` (banked `lteCoeff_mod3_one`) and `4^r ≡ 1 [MOD 3]`,
   so the perturbation coefficient is `t·1·1 = t [MOD 3]` — hence
   `digit3 (4^(r + t·3^(w−1))) w = (digit3 (4^r) w + t) % 3`. ∎
This IS the banked `shadow_child_top` (GSTShadowPerfectTree.lean:105; lift row = `(d+t) % 3`,
A23's residual-lift law) — the murder rule `t* = (2 − d) % 3` is its contrapositive read: among
the three children exactly one is killed at row `w`, two survive.
**The 64-entry D1 table enters HERE as the depth-uniformity receipt, not as a proof input:**
`d1 w = (w·lteCoeff 5) % 729` is the digit-0 read of the SAME step at carry width 6–7
(`(4^(r+3^L) − 4^r)/3^(L+1) ≡ (4^r mod 3^6)·u* [MOD 3^6]`, I14 stmt 5; Z8 step law 28,431/28,431
exhaustive L = 6..8 + 774,144 child-exactness L = 12..17, level-uniform through the 3^997 wall,
walks to L = 1005; A16 walk algebra 41,376/41,376 prefix checks — the whole walk is one product
`T·w·u*`). Honest width note (A01-R2, LANDING-PLAN gotcha 8): the D1 kernel is **32 entries at
frozen width 6; 64 is the width-7 count** — cite the table with its exact width; the step law (iii)
needs only the digit-0 read, which is width-free.

### A.2 Step (ii) — head contact
`4^m ≡ 1 + 3·(m·u*) [MOD 9]` (the k ≥ 2 exp terms carry valuation ≥ 2; equivalently I23's global
transport `4^m ≡ 1 + 3·(m·u*) [MOD 3^(2v+2)]` at `v = 0`; receipt: `4^m ≡ 1 + 3mu* mod 9`,
A19 §5b). Read digit 1: `digit3 (4^m) 1 = digit3 (m·u*) 0 = udigit m 0`. ∎

### A.3 Step (i) — the exp window (the heart)
1. **Legendre truncation lemma:** `v₃ (k!) = (k − s₃ k)/2` and the exp term `k` of
   `exp₃ (3·(m·u*))` carries valuation `(k + s₃ k)/2`. For `k > 2w`: `(k + s₃ k)/2 ≥ w + 1`, so
   terms beyond `k = 2w` cannot reach digit `w` — `PhiExp`'s range `k ≤ 2w` is EXACT. (Prove the
   Legendre identity by strong induction on `k`; ~40 lines. The `s3`/`fact3Free` machinery is
   already defined in the socket file.)
2. **Term correctness:** division by `k!` in ℤ₃ = shift by `v₃ (k!)` + multiply by the inverse of
   the 3-free part: `k! = 3^{(k−s₃k)/2}·fact3Free k` with `3 ∤ fact3Free k` — `expTermW` is the
   honest residue. Each term reads only `y mod 3^(w+1)` (its valuation eats the excess) — the
   window is sufficient, hence LEVEL-LOCAL.
3. **The window identity:** `digit3 (4^m) w = digit3 (Σ_{k ≤ 2w} expTermW w k y) w` with
   `y = (ustarL s·m) % 3^(w+1)` — from the ALL-ORDER IDENTITY `4^m = exp₃ (3·m·u*)` (I29 T8
   `power_is_exp_ustar`; receipts 2996/2996 at N = 26 AND N = 34, 325/325 deep family k ≤ 12,
   18/18 at the T5 seam m's incl. 247, 822643·3⁴) + steps 1–2 + the digit transport under
   `≡ [MOD 3^(w+1)]`. **Route:** build `uStar : ℤ_[3]` + `exp3` ONCE in GSTUSTARSpine (the
   deferred T8 amendment — the spine docstring already mandates "build once, share") and read the
   nat-level window off it; fallback (self-contained, ~30 lines more): nat-level induction on the
   ternary digits of `m` via the LTE rung + binomial (I21's exp-tower identity in window form).
4. **s-independence:** A.0 + `Nat.mul_mod` — every `s ≥ w` gives the same window. (This is where
   the raw j-socket's unbounded memory — `gamma_memory_verdict` — is REPAIRED on the m-side: the
   exp correction is a finite, level-local, stabilized table `Φ_w` on the window, NOT an
   unbounded-memory coupling.)
5. **Companion ports:** `surv_census` by induction on `L` — each `r ∈ SurvL L` has exactly 2 of 3
   children clean at row `L+1` (step law (iii): exactly one `t` hits `(d + t) % 3 = 2`), lower rows
   inherited — `|SURV_L| = 2^L`, 128 at L = 7 (receipt L ≤ 8; `surv7_is_the_banked_table` vs
   `survivorTable7` by 128-row decide); `linear_model_receipts` (decide: SURV_1 = M_1 = {0,1},
   SURV_2 = {0,1,3,4} ≠ M_2 = {0,3,4,7}, overlap 25/128); `strata_ride_iff_shadow` (bookkeeping
   over `eternally_shadowed_iff_no_digit_two`, GSTShadowGapReceipt:108).

**A line budget: ≈ 150–230 lines** (A.0 ~20 port; A.1 ~25; A.2 ~15; A.3 ~60–90; companions ~50).
All receipts exist; the only nontrivial new Lean is the Legendre lemma + the nat-window read.
Tier-1 mechanics — no new mathematics.

---

## §2 THEOREM B — the irrational shift exclusion: the MahlerSharp-shaped kill

**Statement:** `UstarSocket : ∀ j ≥ 1, ∃ w, udigit j w = 2` — no positive integer multiple of
`u*` is Cantor-clean — equivalently `M_∞ ∩ ℤ₊ ∩ strata = ∅`, equivalently (by `socket_iff_gap`,
already stated) the GAP LAW `m_w = min (M_w ∖ {0}) → ∞`, i.e.
`∀ B, ∃ w, ∀ a ∈ Mset w, a = 0 ∨ B < a`. With `in_strata_iff_clean` this is exactly
"the IFS `M_∞ = 3·M_∞ ⊔ (u*⁻¹ + 3·M_∞)` with `u*⁻¹ ∉ ℚ` contains no nonzero integer."

### B.0 The reduction layer (minor, ~60 lines)
`socket_iff_gap` — bookkeeping on the IFS (`multiple_ifs`, `strata_descent`, `Mset_ncard`) + the
death law: an integer rider `j` survives level `w` iff `j mod 3^w ∈ M_w`; the gap law is the
survivor-count contrapositive. Also port `div3_chain` (`D (3j) = D j + 1`, the champion engine:
7→21→63→189→567 (D = 18), 679 (19), 3495775 (45) → 94385925 = 27·3495775 (48) → 1515312610 (57)
→ 68728276381 (61)) and `decimation_recursion`/`death_law` (9999/9999 receipts: 3999 consecutive
j ∈ [1,4000) + 6000 randoms ≤ 10^8, 0 violations).

### B.1 The Q-exit (banked-conditional core, ~80 lines)
`ustar_irrational` (statement (1)): `3·u* = 2·log(−2)` ⟹ `u* ∈ ℚ ⟺ log(−2) ∈ ℚ` — killed by the
BANKED `MahlerSharp` (integer linear forms + growth/determinant exclusion, GSTWorldtraceMahler).
Then `kappa_irrational`: every anchor defect `κ (w, a) = (u*⁻¹·c_a − a)/3^w` with `a ≠ 0` is
irrational (return to ℚ needs `u*⁻¹·c ∈ ℤ` with `c ≠ 0`, i.e. `u* ∈ ℚ`) — the descent EXITS ℚ at
the first non-zero anchor and never returns. Consequence for an INTEGER rider `j`: `q_w = ⌊j/3^w⌋ = 0`
for `w > log₃ j` (finite ternary support) — the walk is eventually the γ-stream of the FIXED
anchor `j` — the eventually-ZERO tail that the transducer must reject.

### B.2 The warm-up family — the six-exclusion row laws (banked, one Lean debt)
For `m ∈ {±1, ±5, ±7}` the PINNED system `ThinSolution m u` (an integer linear form
`2u·L − m ≡ 0 [MOD 3^k] ∀k`, `L = u*`-lane: the stream `4^(3^σ·u)`) fires a digit-2 at EXACT rows:
`σ+1` (m = +1, +7, −5), `head7Row` (m = +5: 7 at σ = 0, else σ+2), `3σ+2+σ%2` (m = −1),
`head1Row` (m = −7: exceptions {0↦4, 1↦5, 2↦10}, else 3σ+2+σ%2) — 201/201 for σ = 0..200,
DUAL independent engines (cube-law tower vs exact 3-adic exponential), 0 mismatches; corrected
rider window `(m²−4)/8` (σ-independent, 0 failures σ ≤ 60). **The mechanism to port:** a
linear-form pin ⟹ a σ-periodic interior window word ⟹ a FORCED 2 at the window edge — the
deterministic upgrade of counting. The ∀σ cube-law induction is the warm-up's own remaining Lean
debt (I05/A06's declared "main remaining calculation", ~200 lines) — do it FIRST: it is the
prototype of every step B.3 needs.

### B.3 The determinant method on the u*-grid — THE NEW PROOF (the open core)
The construction skeleton, honestly labeled **no skeleton exists for this — it is the campaign's
one genuinely new proof**:
1. **The grid.** `G_w = M_w` (2^w shifted residues) with the coupling `γ_w : M_w → Z/3`,
   `γ_w (a) = digit_w (u*·a)`. A rider `j ≥ 1` gives, at every level `w ≥ w₀ = ⌈log₃ j⌉`, the
   integer linear form `j·u* − c_w ≡ 0 [MOD 3^w]` with `c_w = u*·j mod 3^w ∈ Cantor_w` — one
   infinite path through the perfect binary tree `M_•` whose level-`w` node is `≡ j [MOD 3^w]`
   for a FIXED integer `j`.
2. **The determinant family.** From the survival system at levels `w₀..W`, build the
   (W−w₀+1)-square matrix of the coupled linear forms over the survivor basis (rows = levels,
   entries = the γ-coupling digit reads `digit_w (u*·a)` — exactly the data the champion table
   walks). Its determinant `Δ_W` is: (a) an integer (Cramer — integer coefficients in `j`, `c_w`);
   (b) divisible by `3^{cW}` for a positive constant `c` (each level contributes vanishing order
   ≥ 1); (c) SIZE-BOUNDED by Hadamard + the growth gap `2^w` survivors among `3^w` residues —
   target: `|Δ_W| < 3^{cW}` for large `W`, forcing `Δ_W = 0`.
3. **The contradiction.** `Δ_W = 0` for all large `W` collapses the level-system to BOUNDED
   memory — the coupling family factors through `M_w → M_{w−s}` for some `s` — which is exactly
   what the BANKED `gamma_memory_verdict` (w = 6..18: γ does NOT factor, any `s ≥ 1`) forbids:
   the determinant family is NON-VANISHING. Contradiction; the rider dies.
4. **The honest gap (do not paper over it):** the naive single-form trade FAILS — one rider gives
   forms of height `~3^w` vanishing mod `3^w`, which `u*`'s own truncations achieve; no
   contradiction. The correct trade needs (α) the MULTI-LEVEL coupling (levels are coupled — this
   is where unbounded memory enters as the non-vanishing input) and (β) a p-adic lower bound for
   the grid determinant: the MAHLERSHARP PORT — generalize the banked single-exclusion theorem
   (integer linear forms in `log 4` + growth/determinant control kill `log(−2) ∈ ℚ`) from ONE
   form to the 2^w-point grid family simultaneously. Neither (α) nor (β) exists on paper yet.
   This is the mathematics; everything else in this plan is assembly around it.

### B.4 The quantitative form (once B.3 lands)
Unravel the determinant bound to the CHAMPION/GAP LAW `m_w ≥ c₀·(3/2)^w → ∞` (receipts:
champion table w = 1..61, `m_61 = 68728276381`, `m_w ≈ c·(3/2)^w`; `D_max (N) = log_{3/2} N + O(1)`;
extinction at levels 49/59/62 for B = 10^8/10^10/10^11; `M_∞ ∩ ℤ ∩ [0, 10^11] = {0}`; negatives
≤ 10^4 dead by 24), then `socket_iff_gap` (B.0) closes the socket. Alternatively B.3's
contradiction kills the rider directly — the gap law is the quantitative shadow, either route ends it.

---

## §3 THE COMPOSITION — A + B + banked walls ⟹ the socket dies ⟹ the war ends

Both declared forms live in GSTUSTARSocket §6–§7; the wiring:

* **FORM 1 — `socket_two_theorem_form (Hstab) (Hirr) (Hwall) : ¬∃ j ≥ 1, InStrata j`** (the
  three-input assembly): `Hstab` = THEOREM A makes the decimation transducer `T*` FINITE
  (level-local, s-independent tables `Φ_w` — γ-coupling as linear skeleton); `Hirr` =
  `ustar_irrational` (banked MahlerSharp) forces the Q-EXIT (`kappa_irrational`): an integer's
  walk through the anchor tree is eventually frozen — the eventually-ZERO tail; `Hwall` =
  `BankedWalls` (Cantorian `K > 500 ⇒ K > 3^997`, depth-1000 pins) makes every survivor
  wall-sized, so the frozen tail is read INSIDE the stabilized zone — the pumping/decimation
  rejection (= Theorem B's mechanism, run inside this proof) then kills it.
  **RGC RIDER DISCLOSED (FINAL-VERDICT FINDING A):** the `3^997` compression wall is
  ResidualGhostCompression-CONDITIONED (`tower_candidate_wall` takes H) — Form 1 carries the RGC
  rider wherever Hwall is quoted unpaid, or SLOT-2 must be discharged first.
* **FORM 2 — `ustar_socket_hypothesis (Hstab) (Hsocket) : ∀ m ≥ 5, ¬ EternallyShadowed m`**
  (the B-assumption form, NO wall needed — the socket hypothesis itself is the depth-forcer):
  with THEOREM B proven, `Hsocket := UstarSocket` is discharged and Form 2 becomes unconditional.
* **THE STAMP:** `erdos_ternary_stamp_of_ustar_socket (Hstab) (Hsocket) : ∀ n ≥ 9,
  noTernaryTwo (2^n) = false` via the banked `THE_REMAINING_CONTENT` (GSTShadowGapReceipt.lean:122)
  — D2. **The war ends.**
* The end-to-end chain (what Form 2's proof must exhibit): eternal shadow `m ≥ 5` ⟹
  (`strata_ride_iff_shadow` + element law) `m` rides the SURV-strata at every level ⟹ (THEOREM A:
  the walk = linear decimation + the finite Φ_w window on `M·u*`; head contact + the stabilized
  tables) the u*-window stream of `M·u*` is clean at every level ⟹ (window form of
  `in_strata_iff_clean`) `M ∈ M_∞ ∩ ℤ₊` ⟹ (THEOREM B) contradiction.

**CI shape:** Form 2's conditional chain (`Hstab` + `Hsocket` as explicit named hypotheses) is
landable and green NOW — that IS the fallback §5. Form 1 additionally names `Hwall`. Neither
form's hypotheses are ever renamed into the conclusion (grave-6 law; every docstring says so).

---

## §4 DIFFICULTY — THE HONEST TABLE

| piece | content | lines | risk |
|---|---|---|---|
| A.0 coherence | port of Law-6 receipts (`lteCoeff_step_mod`, `c_mod243_stable`) | ~20 | none (banked proofs exist as skeletons in GSTUSTARSpine) |
| A.1 step law | `shadow_child_top` + LTE + binomial | ~25 | none (D1 walk algebra 41,376/41,376 behind it) |
| A.2 head contact | mod-9 LTE | ~15 | none |
| A.3 exp window | Legendre lemma + T8 window read + s-independence | ~60–90 | LOW-MED (the ℤ₃ `exp3` API is the one shared build; nat fallback exists; receipts 2996/2996×2, 325/325, 18/18) |
| A companions | census 2^L, 128-table, receipts, element law | ~50 | none (decide ports) |
| **A TOTAL** | **Tier-1 mechanics** | **≈ 150–230** | **days, CI-green high confidence** |
| B.0 reduction | `socket_iff_gap` + `div3_chain` + decimation ports | ~80 | low |
| B.1 Q-exit | `ustar_irrational` + `kappa_irrational` off MahlerSharp | ~80 | low (banked theorem + port) |
| B.2 warm-up | six exclusions ∀σ cube-law induction + window (m²−4)/8 | ~200 | MED (receipts σ ≤ 200/σ ≤ 60; the declared "main remaining calculation") |
| B.3 determinant | the MahlerSharp port: multi-level determinant + p-adic lower bound | **500–1500 AFTER the math is found** | **OPEN — research-grade, no skeleton, no paper** |
| B.4 quantitative | determinant ⟹ gap law ⟹ socket | ~60 (given B.3) | low (given B.3) |

**A is Tier-1 mechanics (~150 lines on banked pieces). B is the real mathematics — the Mahler
determinant port, the one genuinely new proof of the campaign.** B.0–B.2 are landable regardless
of B.3 (they are the fallback's conditional chain, hardened). B.3 is the war's final theorem or
its final name.

---

## §5 THE FALLBACK — if B stalls: `ustar_socket_hypothesis` (the war conditional, CI-green)

Land, in order: **A (full)** + **B.0 + B.1 + B.2** + every other socket-file statement (IFS
`multiple_ifs`, `Mset_ncard`, decimation receipts, champion receipts, extinction receipt) —
everything except `UstarSocket` itself, which stays a NAMED, DISCLOSED hypothesis. The chain:
`ustar_socket_hypothesis (Hstab : StabilizedDecimation) (Hsocket : UstarSocket) : ∀ m ≥ 5,
¬ EternallyShadowed m` and `erdos_ternary_stamp_of_ustar_socket : ∀ n ≥ 9, noTernaryTwo (2^n) = false`
— the war, conditional on the named socket, still a COMPLETE conditional theorem chain, 0 sorries,
kills.yml green, axiom-audit green (`[propext, Classical.choice, Quot.sound]` assembly idiom). The
ledger then reads exactly V15 §3: "one open MahlerSharp-shaped object, all structure proven,
10^11-scale evidence, two-theorem attack named." Nothing else remains — that is the honest floor,
and it is a strong floor: the entire war compressed to ONE named 3-adic statement.

---

## §6 EXECUTION ORDER (the wave plan)

1. **NOW (V14 follow-ups):** A.0–A.3 + companions → `m_strata_decimation_stabilized` green in
   GSTUSTARSocket (one module commit per LANDING-PLAN §4 cadence; receipts first, then decide).
2. **Next:** B.0 + B.1 (reduction + Q-exit) — the fallback chain hardens immediately.
3. **Parallel:** B.2 — the six-exclusion ∀σ induction (the warm-up debt; its own wave).
4. **The assault:** B.3 — the determinant method. First deliverable is MATHEMATICAL, not Lean:
   write the construction on paper (the multi-level determinant, the divisibility constant c,
   the Hadamard/growth bound, the non-vanishing input from `gamma_memory_verdict`), verify the
   trade numerically on the champion data (extend `swarm/a19_compute.py`: does the W-level system
   determinant of the γ-coupling matrix vanish mod 3^{cW} with |Δ| < 3^{cW}? — w = 6..18 is the
   receipt zone). Only then port to Lean. Budget: its own wave(s), open-ended, fallback always live.
5. **On B.3 success:** B.4 + Form 2 unconditional + the stamp (D2). The war ends.
6. **On B.3 stall:** the §5 fallback lands; the campaign closes at the honest floor.

## BOTTOM LINE FOR BOSS

The socket's final form is two theorems and one wall: **A** turns the survivor tree into a finite
level-local decimation automaton (Φ_w, Law-6-stabilized — Tier-1 mechanics, ~150 lines, receipts
complete); **B** is the one genuinely new proof — the Mahler determinant port that must show the
irrational shift `u*⁻¹` excludes every integer from the shifted Cantor set (warm-up family: the six
exclusion row laws; quantitative form: the champion gap law `m_w ≥ c·(3/2)^w → ∞`); A + B + the
banked `3^997` walls compose to `M_∞ ∩ ℤ₊ = ∅`, and the stamp follows — the war ends. If B stalls,
the campaign still lands CI-green with the war conditional on the named `UstarSocket` — everything
finite at the socket's door, by design and by declaration.

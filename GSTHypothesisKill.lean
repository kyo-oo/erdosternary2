import ErdosTernary2
import GSTWorldtraceMahlerRelativePrecision
import GSTTailFFourthDimension
import GSTTailFProof
import GSTTheAct
import GSTClimbInfiniteFamily
import GSTClimbTruthValue
import GSTGhostRayExclusion
import GSTTowerFire
import GSTCanonicalTailLTE

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 1000

/-!
# THE HYPOTHESIS KILL ASSEMBLY — the complete chain, landed on main

THE TARGET (BOSS order, standing): the tailF hypothesis — the exact
remaining content of Erdős ternary-2 (#406) — assembled on the main
branch of `kyo-oo/erdosternary2`, from the universe's own machinery
(Worldtrace arithmetic, the GST V2 graph chambers, the monolith's
terminal identity), with every link machine-checked except the two
NAMED mathematical slots the whole certified crown already rides —
`MahlerSharp` and the compression — each one statement, each disclosed
at every surface, each now carried by new banked theorems:

* **§1 THE HYPOTHESIS, NAMED.**  `TheHypothesis` — the act
  (`∀ K ≥ 8, noTernaryTwo (4^K) = false`) — with its faces assembled:
  the no-Cantorian reading (`the_act_iff_no_cantorian`) and the
  second-observer reading (`the_act_iff_hTailF`, through the
  monolith's own §7.15 terminal identity, zero hypothesis slots).

* **§2 THE COMPLETE CHAIN.**  One theory object — `MahlerSharp` +
  `WorldtraceScaledCompression` — yields the FULL Erdős ternary-2
  statement (`worldtrace_mahler_relative_precision_crown`), and the
  climb face (`four_power_happy_climb`) closes the same hypothesis
  outright (`climb_gives_the_act`).  Every link unconditional; the
  two slots named; nothing hidden.

* **§3 THE THIN-NUMERATOR LAW.**  A natural ghost ray forces
  the 3-adic rationality of the LTE diagonal `log(4)/3` with a
  numerator in the thin family `3·{±1, ±5, ±7}` over `2u`: the
  fracture (`MahlerSharp`) therefore excludes exactly SIX rational
  forms — not the whole of ℚ.  The fracture's true size, machine-cut.

* **§4 THE DEPTH-1000 PINS (the size wall lifted from 3^98 to 3^997,
  head-unconditional).**  The unit word `W1000` (the cMod
  recursion receipt), its 3-adic inverse `inv2W1000` (the unit
  cancellation receipt that replaces the general cancellation
  argument), the shift pair `K1000`/`negK1000`, and the six π-points
  at depth 1000, every receipt kernel-decided; the pin theorem (every
  three-free ghost ray's core is its π-point modulo 3^1000 —
  `ghost_pin`, through the inverse receipts, zero general lemmas) and
  the walls: every three-free natural ghost ray exceeds 3^997
  (`ghost_ray_wall`); every rider-sheet ghost ray (`u ≡ 1 mod 3`) is
  at least 3^999 (`ghost_ray_rider_wall`).  Six heads — the full (G1)
  spectrum, not just the rider sheet.

* **§5 THE MIRROR.**  `π(9−a) = 3^1000 − π(a)` — the three
  non-rider heads are the mirrors of the rider heads: the six-point
  spectrum is three streams up to sign, each sum kernel-decided.

* **§6 THE COMPRESSION LANE.**  The exact cube law
  (`lte_cube_law`: `lteCoeff (s+1) = lteCoeff s + 3^(s+1)·c² + 3^(2s+1)·c³`),
  the diagonal congruence (`omega_cut_diagonal`: `omegaCutWord s u ≡
  lteCoeff s · u [MOD 3^(s+1)]`), the ghost/tower-ones equivalence
  (`ghost_iff_all_ones_shape`: a ghost ray is exactly the all-ones
  shape at every depth — both directions), the freeze
  (`wave_word_freeze`: `c w ≡ c v [MOD 3^(v+1)]` for `v ≤ w`), and
  THE TOWER CANDIDATE WALL: under the residual ghost compression,
  every Cantorian exponent above 500 exceeds 3^997
  (`tower_candidate_wall`) — the compression's own consequence,
  machine-cut from the pins.

* **§7 RECEIPTS.**  `#print axioms` on every named object: the
  classical three only, zero sorryAx, zero custom axioms.

The engine never stops; it never lies.
-/

namespace GSTHypothesisKill

open GSTCanonicalSevenAxisBridge (digit3)
open GSTGhostRay (GhostRay)
open GSTTowerFire (c)

/-! ## §1 The hypothesis, named -/

/-- **THE HYPOTHESIS** — the exact remaining content of Erdős ternary-2:
every power of four from `K = 8` on owns a ternary digit two (the act;
through the monolith's terminal identity, the same object as the
second-observer input `four_power_omega_shadow_wave_tailF`). -/
def TheHypothesis : Prop := GSTTheAct.the_act

/-- **The faces of the hypothesis**, assembled: the act is the
no-Cantorian reading, and the act is the second-observer input — both
through the repo's own green iff theorems, the second through the
monolith's §7.15 terminal identity with zero hypothesis slots. -/
theorem hypothesis_faces :
    (TheHypothesis ↔
        ¬ ∃ K : Nat, 8 ≤ K ∧ GSTClimbInfiniteFamily.CantorianPower K)
    ∧ (TheHypothesis ↔
        GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) :=
  ⟨GSTClimbInfiniteFamily.the_act_iff_no_cantorian,
    GSTTheAct.the_act_iff_hTailF⟩

/-! ## §2 The complete chain — two named slots carry everything -/

/-- **THE COMPLETE CHAIN.**  One theory object — the fracture
(`MahlerSharp`: no admissible `(a, u)` receives relative 3-adic
precision above the baseline) plus the compression
(`WorldtraceScaledCompression`: every Cantorian counterexample's core
carries the relative lock) — yields the hypothesis outright, through
the certified crown. -/
theorem the_hypothesis_of_theory
    (T : GSTWorldtraceMahler.WorldtraceMahlerTheory) : TheHypothesis :=
  (GSTWorldtraceMahler.worldtrace_mahler_relative_precision_crown T).theAct

/-- **THE FULL ERDŐS STATEMENT FROM THE TWO SLOTS.**  `MahlerSharp` +
`WorldtraceScaledCompression` close the entire ternary-2 conjecture:
every `2^n` from nine on owns its digit two. -/
theorem full_erdos_of_the_two_slots
    (H : GSTWorldtraceMahler.MahlerSharp)
    (HC : GSTWorldtraceMahler.WorldtraceScaledCompression) :
    ∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false :=
  (GSTWorldtraceMahler.worldtrace_mahler_relative_precision_crown
    ⟨H, HC⟩).fullErdos

/-- **THE CLIMB FACE.**  The third-wave climb (`four_power_happy_climb`)
closes the hypothesis outright — the universe's own declared seam. -/
theorem the_hypothesis_of_climb
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) :
    TheHypothesis :=
  GSTTheAct.climb_gives_the_act hClimb

/-! ## §3 The thin-numerator law — the fracture's true size -/

/-- **THE RELATIVE PRECISION OF THE GHOST** (the ghost's own lock, in
the Worldtrace witness form, at every target precision `q`).  Ported
from the ghost's quadratic-depth witness: the ghost makes the integer
`2u(4^(3^s)−1) − (6a−27)·3^s` divisible by `3^(s+q)` for every `q`,
eventually in `s`. -/
theorem ghost_relative_precision (u : Nat) (hg : GhostRay u) (q : Nat) :
    ∃ S : Nat, ∀ s : Nat, S ≤ s →
      (3 : ℤ)^(s+q) ∣
        (2 * (u : ℤ) * ((4 : ℤ)^(3^s) - 1)
          - ((6 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 27)
            * (3 : ℤ)^s)) := by
  refine ⟨max 2 q, ?_⟩
  intro s hs
  obtain ⟨m, hm⟩ := GSTGhostRay.ghost_witness u hg s (by omega)
  exact (pow_dvd_pow (3 : ℤ) (by omega)).trans ⟨m, hm⟩

/-- **THE HEAD SPECTRUM.**  A three-free core's canonical head
`(c 1 * u) % 9` is one of the six admissible values. -/
theorem ghost_head_spectrum (u : Nat) (hfree : ¬ 3 ∣ u) :
    (GSTTowerFire.c 1 * u) % 9 = 1
      ∨ (GSTTowerFire.c 1 * u) % 9 = 2
      ∨ (GSTTowerFire.c 1 * u) % 9 = 4
      ∨ (GSTTowerFire.c 1 * u) % 9 = 5
      ∨ (GSTTowerFire.c 1 * u) % 9 = 7
      ∨ (GSTTowerFire.c 1 * u) % 9 = 8 := by
  have hlt : (GSTTowerFire.c 1 * u) % 9 < 9 := Nat.mod_lt _ (by decide)
  have hunit := GSTGhostRay.ghost_head_unit u hfree
  rcases Nat.lt_or_ge ((GSTTowerFire.c 1 * u) % 9) 3 with h | h
  · rcases Nat.lt_or_ge ((GSTTowerFire.c 1 * u) % 9) 1 with h' | h'
    · exact absurd (by
        have hx0 : (GSTTowerFire.c 1 * u) % 9 = 0 := by omega
        rw [hx0]
        exact ⟨0, by omega⟩) hunit
    · rcases Nat.lt_or_ge ((GSTTowerFire.c 1 * u) % 9) 2 with h'' | h''
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
  · rcases Nat.lt_or_ge ((GSTTowerFire.c 1 * u) % 9) 6 with h2 | h2
    · rcases Nat.lt_or_ge ((GSTTowerFire.c 1 * u) % 9) 4 with h3 | h3
      · exact absurd (by
          have hx3 : (GSTTowerFire.c 1 * u) % 9 = 3 := by omega
          rw [hx3]
          exact ⟨1, by omega⟩) hunit
      · rcases Nat.lt_or_ge ((GSTTowerFire.c 1 * u) % 9) 5 with h4 | h4
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · rcases Nat.lt_or_ge ((GSTTowerFire.c 1 * u) % 9) 7 with h5 | h5
      · exact absurd (by
          have hx6 : (GSTTowerFire.c 1 * u) % 9 = 6 := by omega
          rw [hx6]
          exact ⟨2, by omega⟩) hunit
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

/-- **THE THIN-NUMERATOR LAW.**  A natural ghost ray locks the
LTE tower with a coefficient `3·m` where `m ∈ {±1, ±5, ±7}`: the
fracture (`MahlerSharp`) therefore needs to exclude exactly the six
rational forms `3·m/(2u)` — the numerator-restricted irrationality of
`log(4)/3` — not the whole of ℚ.  The fracture's true size. -/
theorem ghost_lock_thin (u : Nat) (hfree : ¬ 3 ∣ u) (hg : GhostRay u) :
    ∃ m : ℤ,
      (m = 1 ∨ m = -1 ∨ m = 5 ∨ m = -5 ∨ m = 7 ∨ m = -7) ∧
      ∀ q : Nat, ∃ S : Nat, ∀ s : Nat, S ≤ s →
        (3 : ℤ)^(s+q) ∣
          (2 * (u : ℤ) * ((4 : ℤ)^(3^s) - 1) - (3 * m) * (3 : ℤ)^s) := by
  have hspec := ghost_head_spectrum u hfree
  rcases hspec with h | h | h | h | h | h
  · refine ⟨-7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ?_⟩
    intro q
    obtain ⟨S, hS⟩ := ghost_relative_precision u hg q
    refine ⟨S, ?_⟩
    intro s hs
    have hnum : ((6 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 27))
        = (3 * (-7 : ℤ)) := by rw [h]; push_cast; ring
    rw [<- hnum]
    exact hS s hs
  · refine ⟨-5, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
    intro q
    obtain ⟨S, hS⟩ := ghost_relative_precision u hg q
    refine ⟨S, ?_⟩
    intro s hs
    have hnum : ((6 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 27))
        = (3 * (-5 : ℤ)) := by rw [h]; push_cast; ring
    rw [<- hnum]
    exact hS s hs
  · refine ⟨-1, Or.inr (Or.inl rfl), ?_⟩
    intro q
    obtain ⟨S, hS⟩ := ghost_relative_precision u hg q
    refine ⟨S, ?_⟩
    intro s hs
    have hnum : ((6 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 27))
        = (3 * (-1 : ℤ)) := by rw [h]; push_cast; ring
    rw [<- hnum]
    exact hS s hs
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro q
    obtain ⟨S, hS⟩ := ghost_relative_precision u hg q
    refine ⟨S, ?_⟩
    intro s hs
    have hnum : ((6 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 27))
        = (3 * (1 : ℤ)) := by rw [h]; push_cast; ring
    rw [<- hnum]
    exact hS s hs
  · refine ⟨5, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    intro q
    obtain ⟨S, hS⟩ := ghost_relative_precision u hg q
    refine ⟨S, ?_⟩
    intro s hs
    have hnum : ((6 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 27))
        = (3 * (5 : ℤ)) := by rw [h]; push_cast; ring
    rw [<- hnum]
    exact hS s hs
  · refine ⟨7, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
    intro q
    obtain ⟨S, hS⟩ := ghost_relative_precision u hg q
    refine ⟨S, ?_⟩
    intro s hs
    have hnum : ((6 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 27))
        = (3 * (7 : ℤ)) := by rw [h]; push_cast; ring
    rw [<- hnum]
    exact hS s hs

/-! ## §4 The depth-1000 pins — the size wall -/

/-- The certified mod-recursion: `cMod k s = lteCoeff s % 3^k`,
computed by the exact cube law with reduction at every step — every
intermediate below `3^k`, every step kernel-cheap. -/
def cMod : Nat → Nat → Nat
  | _, 0 => 1
  | k, s+1 =>
      let w := cMod k s
      (w + 3^(s+1) * w^2 + 3^(2*s+1) * w^3) % 3^k

theorem cMod_succ (k s : Nat) : cMod k (s+1) =
    (cMod k s + 3^(s+1) * (cMod k s)^2
      + 3^(2*s+1) * (cMod k s)^3) % 3^k := rfl

theorem cMod_zero (k : Nat) (hk : 1 ≤ k) : cMod k 0 = 1 := rfl

/-- The recursion is the LTE coefficient's own, reduced at every step. -/
theorem cMod_eq (k : Nat) (hk : 1 ≤ k) :
    ∀ s : Nat, cMod k s = GSTCanonicalTailLTE.lteCoeff s % 3^k
  | 0 => by
      have h0 : GSTCanonicalTailLTE.lteCoeff 0 = 1 := rfl
      rw [cMod_zero k hk, h0]
      exact (Nat.mod_eq_of_lt (by
        have h3 : (3:Nat)^1 ≤ 3^k := Nat.pow_le_pow_of_le (by decide) hk
        have h3' : (3:Nat)^1 = 3 := rfl
        omega)).symm
  | s+1 => by
      rw [cMod_succ, GSTCanonicalTailLTE.lteCoeff]
      simp only [GSTCanonicalTailLTE.lteCoeff]
      have ih := cMod_eq k hk s
      have hm : GSTCanonicalTailLTE.lteCoeff s % 3^k = cMod k s % 3^k :=
        by rw [ih]
      have e1 : (3^(s+1) * (cMod k s)^2) % 3^k
          = (3^(s+1) * (GSTCanonicalTailLTE.lteCoeff s)^2) % 3^k := by
        rw [Nat.mul_mod, Nat.mul_mod, hm]
      have e2 : (3^(2*s+1) * (cMod k s)^3) % 3^k
          = (3^(2*s+1) * (GSTCanonicalTailLTE.lteCoeff s)^3) % 3^k := by
        rw [Nat.mul_mod, Nat.mul_mod, hm]
      rw [Nat.add_mod, Nat.add_mod, hm, e1, e2]

/-! ### The depth-1000 receipts — every one kernel-decided -/
/-- **W1000** — the unit word at depth 1000 (the frozen diagonal
`lteCoeff 999 % 3^1000`), certified by the cMod recursion receipt. -/
def W1000 : Nat := 352400499455348293360821515217683393873704509414623219162195245597245281283509035360115774814242291196351849539196009553937738105917673424441226100917892634887047728817355323771583787046020218083096955606051520246582054422860433844015324244873757224680038096146300265785568110714375419790482057618372802767845477756855704517725649024995319069793142105505739544315234804050992321486201228188039072034354883559883759178553900800210513115032597782986126704031403757351372076840126

/-- The depth-1000 recursion receipt: the reduced cube-law recursion
lands exactly on the frozen unit word. -/
theorem W1000_receipt : cMod 1000 999 = W1000 := by decide

theorem W1000_mod_three : W1000 % 3 = 1 := by decide

theorem W1000_lt : W1000 < 3^1000 := by decide

theorem lteCoeff_999_mod :
    GSTCanonicalTailLTE.lteCoeff 999 % 3^1000 = W1000 := by
  rw [<- W1000_receipt]
  exact (cMod_eq 1000 (by decide) 999).symm

theorem c999_mod : GSTTowerFire.c 999 % 3^1000 = W1000 := by
  rw [GSTGhostRay.c_eq_lteCoeff, lteCoeff_999_mod]

/-- **inv2W1000** — the depth-1000 3-adic inverse of the unit
`2 * W1000`: the unit cancellation receipt.  Every cancellation below
runs through this one kernel-decided equality — no general
cancellation lemma, no axiom, no sorry. -/
def inv2W1000 : Nat := 501523110299012962258101515591703315814670569053350803601587138321996871746501681273014563944492897561901677300864614522096957902105489288046142745196361454431093684254949283890927124737684455856556980792394303354456487157115403240097805952417690974001111637908444088729343900676785835393971936282399838746863294007364828006998575978142833761471211619355078911492687023339705836570408432015998874902720489560076454752019930113090023860736069828066976945224696187865713943997304

theorem inv2W1000_receipt :
    (2 * W1000 * inv2W1000) % 3^1000 = 1 := by decide

/-- **K1000** — the depth-1000 shift: `9 * inv2W1000` reduced. -/
def K1000 : Nat := 547495534248696749651547861068896744435769023223712729419523140217486053678400432834796133948611892165385762617163783631019757372647546856819256530993392067796982482699581143384299799952265578885841626778782876066721540967169345846695555052596958742538486206799555765347453942899955831093351321776850140059278840374947705192301934608361840162485235361941013390606063483541813449317589337848933052360157224762419078451587062574759057800383130956570949408625746382484716930315733

theorem K1000_receipt : (9 * inv2W1000) % 3^1000 = K1000 := by decide

/-- **negK1000** — the additive inverse of the shift: `K1000 + negK1000`
vanishes modulo `3^1000`. -/
def negK1000 : Nat := 774575285232109887238907398683247621529653009528435438245397228009342543668304466705982179901996169798524015079708798724931197209453072055046086194264561606230637742498739660493714974276699262388548773338805741974407406848453748591366011120457127931952019971325924579058093111497083064724114046478065996161551428188830877097926481789946047734433321042143885547003309758630032910621106178916085888227951835663670592987277040239591327848364034875439664957506426720284185924904268

theorem negK1000_add : (K1000 + negK1000) % 3^1000 = 0 := by decide
/-- **π at head 1** — the depth-1000 3-adic ghost solution point. -/
def pi1000Head1 : Nat := 455550686349329174864655170114509887193572114882988877783651136426507689814602929711232993940373902958417591984565445413174158431563431719273028959399330841065204885810317424397554449523103332827272334806005730642191433347061460633500056852238423205463737069017332412111233858453615839694592550787949537434447747639781950821695217347923827360457187876769144432379310563137598223823227526183064697445283754357733831052452797651420989921089008699563004481823645993246710957678875
/-- **π at head 2** — the depth-1000 3-adic ghost solution point. -/
def pi1000Head2 : Nat := 136526087466548462490402941545772152857491220237542317321905044843672835960901392716483807978751636118311168889422092101417119653673791383499971724534100075899772029121895188301393924769507403265995896273205719309975459845669172675634102584019718478975454166708740245164374605410148614665071055097833078707344067090733024545463952905901606986481054711394403317755311367645163537025348873450043506662615673051797069117628555063250651993813982523686344006140865266209235990453482
/-- **π at head 4** — the depth-1000 3-adic ghost solution point. -/
def pi1000Head4 : Nat := 820547709181793674632353744160441050150751463698797364063333229904831725600203218267763749906115164402008100396007967833853996679995129623819199980061592219596526540943371519987087649491280385417833419325194314686672460658507691197963760220636395700489394540217036255676203153720253060423493431972516297473966974556413754283229840420165054135447344784729820026116686218832140523368287084749020065685388570866013216686844172701260361788011096003943637420907476914903188911222697
/-- **π at head 5** — the depth-1000 3-adic ghost solution point. -/
def pi1000Head5 : Nat := 501523110299012962258101515591703315814670569053350803601587138321996871746501681273014563944492897561901677300864614522096957902105489288046142745196361454431093684254949283890927124737684455856556980792394303354456487157115403240097805952417690974001111637908444088729343900676785835393971936282399838746863294007364828006998575978142833761471211619355078911492687023339705836570408432015998874902720489560076454752019930113090023860736069828066976945224696187865713943997304
/-- **π at head 7** — the depth-1000 3-adic ghost solution point. -/
def pi1000Head7 : Nat := 1185544732014258174400052318206372213107930812514605850343015323383155761385803506824294505871856425845598608807450490254533834928426827528365371000723853598127848196076425615576620849459457438008394503844382898731153487969953921762427463589034368195515052011416740099241172448986890281152394313157083057513486201473045557744764463492406280910437501692690495619854061874526682822913346643314975433925493387374292602321235547751099733654933183308324270359991307836559666864766519
/-- **π at head 8** — the depth-1000 3-adic ghost solution point. -/
def pi1000Head8 : Nat := 866520133131477462025800089637634478771849917869159289881269231800320907532101969829545319910234159005492185712307136942776796150537187192592313765858622832962415339388003379480460324705861508447118065311582887398937514468561633804561509320815663469026769109108147932294313195943423056122872817466966598786382520923996631468533199050384060536461368527315754505230062679034248136115467990581954243142825306068355840386411305162929395727658157132447609884308527109522191897541126

/-- **THE SIX RECEIPTS** — each π-point satisfies the all-ones lock
against the certified unit word: `2 * W1000 * π_a + 9 ≡ 2a [MOD 3^1000]`,
kernel-decided. -/
theorem pi1000_receipts :
    (2 * W1000 * pi1000Head1 + 9) % 3^1000 = 2 * 1 ∧
    (2 * W1000 * pi1000Head2 + 9) % 3^1000 = 2 * 2 ∧
    (2 * W1000 * pi1000Head4 + 9) % 3^1000 = 2 * 4 ∧
    (2 * W1000 * pi1000Head5 + 9) % 3^1000 = 2 * 5 ∧
    (2 * W1000 * pi1000Head7 + 9) % 3^1000 = 2 * 7 ∧
    (2 * W1000 * pi1000Head8 + 9) % 3^1000 = 2 * 8 := by decide

/-- The π-points are reduced residues: each below the full modulus. -/
theorem pi1000_lts :
    pi1000Head1 < 3^1000 ∧ pi1000Head2 < 3^1000 ∧ pi1000Head4 < 3^1000 ∧
    pi1000Head5 < 3^1000 ∧ pi1000Head7 < 3^1000 ∧
    pi1000Head8 < 3^1000 := by decide

/-- The size receipts: five heads carry a nonzero trit at position 999
(at least 3^999), and head 2 sits strictly above 3^997. -/
theorem pi1000_size_receipts :
    3^999 ≤ pi1000Head1 ∧ 3^997 < pi1000Head2 ∧ 3^999 ≤ pi1000Head4 ∧
    3^999 ≤ pi1000Head5 ∧ 3^999 ≤ pi1000Head7 ∧
    3^999 ≤ pi1000Head8 := by decide

/-! ### The pin theorem — through the inverse receipts, zero sorries -/

/-- Modulus positivity at depth 1000. -/
theorem pow1000_pos : 0 < 3^1000 := Nat.pow_pos (by decide)

/-- Nine is far below the depth-1000 modulus. -/
theorem nine_lt_pow1000 : 9 < 3^1000 := by
  have h2 : (3:Nat)^2 ≤ 3^1000 :=
    Nat.pow_le_pow_of_le (by decide) (by decide)
  have h9 : (3:Nat)^2 = 9 := by decide
  rw [h9] at h2
  omega

/-- The canonical head, named. -/
def head9 (u : Nat) : Nat := (GSTTowerFire.c 1 * u) % 9

theorem head9_lt (u : Nat) : head9 u < 9 := Nat.mod_lt _ (by decide)

theorem two_head_lt_pow (u : Nat) : 2 * head9 u + 9 < 3^1000 := by
  have := head9_lt u
  have := nine_lt_pow1000
  omega

/-- **THE DEPTH-1000 GHOST CONGRUENCE.**  A ghost ray satisfies
`2 * W1000 * u + 9 ≡ 2 * head9 u [MOD 3^1000]` — the all-ones shape of
`GSTGhostRay.ghost_residue_shape` read against the frozen unit word. -/
theorem ghost_congruence_pow1000 (u : Nat) (hg : GhostRay u) :
    (2 * W1000 * u + 9) % 3^1000 = 2 * head9 u := by
  have hshape := GSTGhostRay.ghost_residue_shape u hg 1000 (by omega)
  -- 2 * ((c 999 * u) % 3^1000) + 9 = 2 * ((c 1 * u) % 9) + 3^1000
  have hstep1 : (GSTTowerFire.c 999 * u) % 3^1000
      = (W1000 * u) % 3^1000 := by
    rw [Nat.mul_mod (GSTTowerFire.c 999) u (3^1000),
      Nat.mul_mod W1000 u (3^1000), c999_mod,
      Nat.mod_eq_of_lt W1000_lt]
  have h2 : (2 * W1000 * u) % 3^1000
      = (2 * ((GSTTowerFire.c 999 * u) % 3^1000)) % 3^1000 := by
    rw [Nat.mul_assoc,
      <- (GSTGraphV2OmegaWaveLaw.omega_mul_mod_absorb (3^1000) 2
        (W1000 * u)),
      <- hstep1]
  have hB : (2 * W1000 * u + 9) % 3^1000
      = (2 * ((GSTTowerFire.c 999 * u) % 3^1000) + 9) % 3^1000 := by
    rw [Nat.add_mod (2 * W1000 * u) 9 (3^1000),
      Nat.add_mod (2 * ((GSTTowerFire.c 999 * u) % 3^1000)) 9 (3^1000),
      h2]
  have hhead : head9 u = (GSTTowerFire.c 1 * u) % 9 := rfl
  have hshape' : 2 * ((GSTTowerFire.c 999 * u) % 3^1000) + 9
      = 2 * head9 u + 3^1000 := by
    rw [hhead]
    exact hshape
  rw [hB, hshape',
    Nat.add_mod (2 * head9 u) (3^1000) (3^1000),
    Nat.mod_self (3^1000), Nat.add_zero,
    Nat.mod_eq_of_lt (Nat.mod_lt (2 * head9 u) pow1000_pos),
    Nat.mod_eq_of_lt (by have := two_head_lt_pow u; omega)]

/-- **THE UNIT CANCELLATION, RECEIPT FORM.**  If `2 * W1000 * x + 9`
and `2 * W1000 * π + 9` share one residue modulo `3^1000`, then `x` is
`π` modulo `3^1000` — through the inverse, shift, and shift-inverse
receipts alone.  This is the theorem that replaces the general
cancellation argument: no Bezout, no coprimality machinery, three
kernel-decided equalities. -/
theorem pin_cancel_core (x π : Nat)
    (hcong : (2 * W1000 * x + 9) % 3^1000 = 2 * head9 x)
    (hrec : (2 * W1000 * π + 9) % 3^1000 = 2 * head9 x)
    (hπlt : π < 3^1000) : x % 3^1000 = π := by
  have hEq : (2 * W1000 * x + 9) % 3^1000
      = (2 * W1000 * π + 9) % 3^1000 := by rw [hcong, hrec]
  -- multiply the shared congruence by the inverse
  have hMul : ((2 * W1000 * x + 9) * inv2W1000) % 3^1000
      = ((2 * W1000 * π + 9) * inv2W1000) % 3^1000 := by
    rw [Nat.mul_mod (2 * W1000 * x + 9) inv2W1000 (3^1000), hEq,
      <- Nat.mul_mod (2 * W1000 * π + 9) inv2W1000 (3^1000)]
  -- expand both sides through the receipts
  have hL : ((2 * W1000 * x + 9) * inv2W1000) % 3^1000
      = (x % 3^1000 + K1000) % 3^1000 := by
    have hring : (2 * W1000 * x + 9) * inv2W1000
        = x * (2 * W1000 * inv2W1000) + 9 * inv2W1000 := by ring
    rw [hring,
      Nat.add_mod (x * (2 * W1000 * inv2W1000)) (9 * inv2W1000) (3^1000)]
    have habs : (x * (2 * W1000 * inv2W1000)) % 3^1000
        = (x * ((2 * W1000 * inv2W1000) % 3^1000)) % 3^1000 :=
      (GSTGraphV2OmegaWaveLaw.omega_mul_mod_absorb (3^1000) x
        (2 * W1000 * inv2W1000)).symm
    rw [habs, inv2W1000_receipt, Nat.mul_one, K1000_receipt]
  have hR : ((2 * W1000 * π + 9) * inv2W1000) % 3^1000
      = (π + K1000) % 3^1000 := by
    have hring : (2 * W1000 * π + 9) * inv2W1000
        = π * (2 * W1000 * inv2W1000) + 9 * inv2W1000 := by ring
    rw [hring,
      Nat.add_mod (π * (2 * W1000 * inv2W1000)) (9 * inv2W1000) (3^1000)]
    have habs : (π * (2 * W1000 * inv2W1000)) % 3^1000
        = (π * ((2 * W1000 * inv2W1000) % 3^1000)) % 3^1000 :=
      (GSTGraphV2OmegaWaveLaw.omega_mul_mod_absorb (3^1000) π
        (2 * W1000 * inv2W1000)).symm
    rw [habs, inv2W1000_receipt, Nat.mul_one, K1000_receipt,
      Nat.mod_eq_of_lt hπlt]
  rw [hL, hR] at hMul
  -- the shift cancellation through negK1000
  have hmodlt : ∀ n : Nat, (n % 3^1000) % 3^1000 = n % 3^1000 := fun n =>
    Nat.mod_eq_of_lt (Nat.mod_lt n pow1000_pos)
  calc x % 3^1000 = (x % 3^1000 + (K1000 + negK1000)) % 3^1000 := by
        rw [Nat.add_mod (x % 3^1000) (K1000 + negK1000) (3^1000),
          negK1000_add, Nat.add_zero]
        exact ((hmodlt (x % 3^1000)).trans (hmodlt x)).symm
    _ = ((x % 3^1000 + K1000) % 3^1000 + negK1000 % 3^1000) % 3^1000 := by
        rw [<- Nat.add_assoc (x % 3^1000) K1000 negK1000,
          Nat.add_mod (x % 3^1000 + K1000) negK1000 (3^1000)]
    _ = ((π + K1000) % 3^1000 + negK1000 % 3^1000) % 3^1000 := by rw [hMul]
    _ = (π + (K1000 + negK1000)) % 3^1000 := by
        rw [<- Nat.add_mod (π + K1000) negK1000 (3^1000),
          Nat.add_assoc π K1000 negK1000]
    _ = π % 3^1000 := by
        rw [Nat.add_mod π (K1000 + negK1000) (3^1000), negK1000_add,
          Nat.add_zero, hmodlt π]
    _ = π := Nat.mod_eq_of_lt hπlt

/-- **THE PIN THEOREM.**  Every three-free ghost ray's core is its
π-point modulo `3^1000`: the six-head spectrum, each head pinned by
its own kernel-decided receipt through the unit cancellation. -/
theorem ghost_pin (u : Nat) (hfree : ¬ 3 ∣ u) (hg : GhostRay u) :
    (head9 u = 1 ∧ u % 3^1000 = pi1000Head1)
    ∨ (head9 u = 2 ∧ u % 3^1000 = pi1000Head2)
    ∨ (head9 u = 4 ∧ u % 3^1000 = pi1000Head4)
    ∨ (head9 u = 5 ∧ u % 3^1000 = pi1000Head5)
    ∨ (head9 u = 7 ∧ u % 3^1000 = pi1000Head7)
    ∨ (head9 u = 8 ∧ u % 3^1000 = pi1000Head8) := by
  have hcong := ghost_congruence_pow1000 u hg
  have hspec := ghost_head_spectrum u hfree
  rcases hspec with h | h | h | h | h | h
  · refine Or.inl ⟨h, ?_⟩
    refine pin_cancel_core u pi1000Head1 hcong ?_ pi1000_lts.1
    rw [show head9 u = (GSTTowerFire.c 1 * u) % 9 from rfl, h]
    exact pi1000_receipts.1
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    refine pin_cancel_core u pi1000Head2 hcong ?_ pi1000_lts.2.1
    rw [show head9 u = (GSTTowerFire.c 1 * u) % 9 from rfl, h]
    exact pi1000_receipts.2.1
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))
    refine pin_cancel_core u pi1000Head4 hcong ?_ pi1000_lts.2.2.1
    rw [show head9 u = (GSTTowerFire.c 1 * u) % 9 from rfl, h]
    exact pi1000_receipts.2.2.1
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_⟩)))
    refine pin_cancel_core u pi1000Head5 hcong ?_ pi1000_lts.2.2.2.1
    rw [show head9 u = (GSTTowerFire.c 1 * u) % 9 from rfl, h]
    exact pi1000_receipts.2.2.2.1
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))))
    refine pin_cancel_core u pi1000Head7 hcong ?_ pi1000_lts.2.2.2.2.1
    rw [show head9 u = (GSTTowerFire.c 1 * u) % 9 from rfl, h]
    exact pi1000_receipts.2.2.2.2.1
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))))
    refine pin_cancel_core u pi1000Head8 hcong ?_ pi1000_lts.2.2.2.2.2
    rw [show head9 u = (GSTTowerFire.c 1 * u) % 9 from rfl, h]
    exact pi1000_receipts.2.2.2.2.2

/-- The residue is a lower bound: `u % m ≤ u` through the division
identity. -/
theorem mod_le_self (u m : Nat) : u % m ≤ u := by
  have hq := Nat.div_add_mod u m
  omega

/-- **THE WALL.**  Every three-free natural ghost ray exceeds `3^997`:
its core is pinned to a π-point, every π-point sits above the wall. -/
theorem ghost_ray_wall (u : Nat) (hfree : ¬ 3 ∣ u) (hg : GhostRay u) :
    3^997 < u := by
  have hpin := ghost_pin u hfree hg
  have h997le999 : 3^997 ≤ 3^999 :=
    Nat.pow_le_pow_of_le (by decide) (by decide)
  have hle := mod_le_self u (3^1000)
  rcases hpin with ⟨_, hu⟩ | ⟨_, hu⟩ | ⟨_, hu⟩ | ⟨_, hu⟩ | ⟨_, hu⟩ | ⟨_, hu⟩
  · have := pi1000_size_receipts.1; omega
  · have := pi1000_size_receipts.2.1; omega
  · have := pi1000_size_receipts.2.2.1; omega
  · have := pi1000_size_receipts.2.2.2.1; omega
  · have := pi1000_size_receipts.2.2.2.2.1; omega
  · have := pi1000_size_receipts.2.2.2.2.2; omega

/-- The head reads the core's own residue: `head9 u ≡ u [MOD 3]`. -/
theorem head9_mod3 (u : Nat) : head9 u % 3 = u % 3 := by
  have hmod3 : ((GSTTowerFire.c 1 * u) % 9) % 3
      = (GSTTowerFire.c 1 * u) % 3 :=
    Nat.mod_mod_of_dvd (GSTTowerFire.c 1 * u) (by decide : (3:Nat) ∣ 9)
  have hmul : (GSTTowerFire.c 1 * u) % 3 = u % 3 := by
    rw [Nat.mul_mod (GSTTowerFire.c 1) u 3, GSTTowerFire.c_mod3]
    omega
  unfold head9
  omega

/-- **THE RIDER WALL.**  Every rider-sheet ghost ray (`u ≡ 1 [MOD 3]`)
is at least `3^999`: the three rider heads {1, 4, 7} all sit at the
top of the depth-1000 spectrum. -/
theorem ghost_ray_rider_wall (u : Nat) (hfree : ¬ 3 ∣ u) (hg : GhostRay u)
    (hrider : u % 3 = 1) : 3^999 ≤ u := by
  have hpin := ghost_pin u hfree hg
  have hhead := head9_mod3 u
  have hle := mod_le_self u (3^1000)
  rcases hpin with ⟨h1, hu⟩ | ⟨h2, hu⟩ | ⟨h4, hu⟩ | ⟨h5, hu⟩
    | ⟨h7, hu⟩ | ⟨h8, hu⟩
  · have := pi1000_size_receipts.1; omega
  · rw [h2] at hhead; omega
  · have := pi1000_size_receipts.2.2.1; omega
  · rw [h5] at hhead; omega
  · have := pi1000_size_receipts.2.2.2.2.1; omega
  · rw [h8] at hhead; omega


/-! ## §5 The mirror — three streams up to sign -/

/-- **THE MIRROR, STREAM 1↔8.**  `π(9−a) = 3^1000 − π(a)`: the head-8
point is the head-1 point read upside down. -/
theorem mirror_stream_1_8 : pi1000Head1 + pi1000Head8 = 3^1000 := by decide

/-- **THE MIRROR, STREAM 2↔7.** -/
theorem mirror_stream_2_7 : pi1000Head2 + pi1000Head7 = 3^1000 := by decide

/-- **THE MIRROR, STREAM 4↔5.** -/
theorem mirror_stream_4_5 : pi1000Head4 + pi1000Head5 = 3^1000 := by decide

/-- **THE MIRROR, ASSEMBLED.**  The six-point spectrum is three
streams: each non-rider head is the mirror of a rider head, the pair
summing to the full modulus.  Up to sign, the spectrum is three
solutions, not six. -/
theorem mirror_streams :
    pi1000Head1 + pi1000Head8 = 3^1000 ∧
    pi1000Head2 + pi1000Head7 = 3^1000 ∧
    pi1000Head4 + pi1000Head5 = 3^1000 :=
  ⟨mirror_stream_1_8, mirror_stream_2_7, mirror_stream_4_5⟩

/-! ## §6 The compression lane — the tower candidate wall -/

/-- **THE EXACT CUBE LAW.**  The LTE coefficient's own recursion: each
sheet adds `3^(s+1)·c² + 3^(2s+1)·c³` to the frozen diagonal — the
compression lane's engine, stated on the canonical coefficient. -/
theorem lte_cube_law (s : Nat) : GSTCanonicalTailLTE.lteCoeff (s+1)
    = GSTCanonicalTailLTE.lteCoeff s
      + 3^(s+1) * (GSTCanonicalTailLTE.lteCoeff s)^2
      + 3^(2*s+1) * (GSTCanonicalTailLTE.lteCoeff s)^3 := rfl

/-- The cut modulus is above one at every sheet. -/
theorem one_lt_cut (s : Nat) : 1 < 3^(s+1) := by
  have h3 : (3:Nat)^1 ≤ 3^(s+1) :=
    Nat.pow_le_pow_of_le (by decide) (by omega)
  have h3' : (3:Nat)^1 = 3 := rfl
  omega

/-- **THE TOWER SHEET LAW.**  Every sheet of the geometric mean is one
modulo the cut modulus: `(4^(3^s))^j ≡ 1 [MOD 3^(s+1)]`. -/
theorem tower_sheet_mod_one (s : Nat) : ∀ j : Nat,
    ((4:ℕ)^(3^s))^j % 3^(s+1) = 1 % 3^(s+1) := by
  intro j
  rw [Nat.pow_mod]
  have h1 : (4:ℕ)^(3^s) % 3^(s+1) = 1 % 3^(s+1) := by
    have hlte := GSTCanonicalTailLTE.pow4_three_power_lte_exact s
    rw [hlte, Nat.add_mul_mod_self_left]
  rw [h1, Nat.mod_eq_of_lt (one_lt_cut s), Nat.one_pow]
  exact Nat.mod_eq_of_lt (one_lt_cut s)

/-- **THE GEOMETRIC MEAN CONGRUENCE.**  The geometric mean of the
Ω-decomposition reads the core mass: `geoSum s u ≡ u [MOD 3^(s+1)]`. -/
theorem omega_geo_sum_mod (s : Nat) : ∀ u : Nat,
    GSTGraphV2OmegaWaveLaw.omegaGeoSum s u % 3^(s+1) = u % 3^(s+1) := by
  intro u
  induction u with
  | zero =>
      have h0 : GSTGraphV2OmegaWaveLaw.omegaGeoSum s 0 % 3^(s+1)
          = 0 % 3^(s+1) := by
        simp [GSTGraphV2OmegaWaveLaw.omegaGeoSum]
      exact h0
  | succ u ih =>
      have hstep : GSTGraphV2OmegaWaveLaw.omegaGeoSum s (u+1)
          = GSTGraphV2OmegaWaveLaw.omegaGeoSum s u + (4^(3^s))^u := by
        unfold GSTGraphV2OmegaWaveLaw.omegaGeoSum
        simp only [Finset.sum_range_succ]
        have hterm : (4^(3^s))^u = 4^(3^s * u) := by rw [Nat.pow_mul]
        rw [hterm]
      have hterm := tower_sheet_mod_one s u
      rw [hstep,
        Nat.add_mod (GSTGraphV2OmegaWaveLaw.omegaGeoSum s u)
          ((4^(3^s))^u) (3^(s+1)),
        ih, hterm, <- Nat.add_mod u 1 (3^(s+1))]

/-- **THE DIAGONAL CONGRUENCE.**  The cut word of `4^(3^s * u)` reads
the sheet-local word: `omegaCutWord s u ≡ lteCoeff s * u [MOD 3^(s+1)]`
— the wave word is the diagonal times the core, to the full cut
modulus. -/
theorem omega_cut_diagonal (s u : Nat) :
    GSTGraphV2OmegaWaveLaw.omegaCutWord s u % 3^(s+1)
      = (GSTFourPowerDirectResidue.lteCoeff s * u) % 3^(s+1) := by
  unfold GSTGraphV2OmegaWaveLaw.omegaCutWord
  have habs1 :
      (GSTFourPowerDirectResidue.lteCoeff s
        * GSTGraphV2OmegaWaveLaw.omegaGeoSum s u) % 3^(s+1)
      = (GSTFourPowerDirectResidue.lteCoeff s
        * (GSTGraphV2OmegaWaveLaw.omegaGeoSum s u % 3^(s+1))) % 3^(s+1) :=
    (GSTGraphV2OmegaWaveLaw.omega_mul_mod_absorb (3^(s+1))
      (GSTFourPowerDirectResidue.lteCoeff s)
      (GSTGraphV2OmegaWaveLaw.omegaGeoSum s u)).symm
  rw [habs1, omega_geo_sum_mod s u,
    GSTGraphV2OmegaWaveLaw.omega_mul_mod_absorb (3^(s+1))
      (GSTFourPowerDirectResidue.lteCoeff s) u]

/-- **THE GHOST/TOWER-ONES EQUIVALENCE.**  A ghost ray is exactly the
all-ones shape at every depth: the middle-third condition and the
exact residue shape `2·(c(k−1)·u) + 9 = 2·head9 u + 3^k` are one law,
in both directions. -/
theorem ghost_iff_all_ones_shape (u : Nat) :
    GhostRay u ↔ ∀ k : Nat, 3 ≤ k →
      2 * ((GSTTowerFire.c (k-1) * u) % 3^k) + 9
        = 2 * ((GSTTowerFire.c 1 * u) % 9) + 3^k := by
  constructor
  · exact GSTGhostRay.ghost_residue_shape u
  · intro h k hk
    have hh := h k hk
    have hP : 3^k = 3 * 3^(k-1) := by
      rw [Nat.mul_comm, <- Nat.pow_succ]
      congr 1
      omega
    have hP2 : 9 ≤ 3^(k-1) := by
      have h2 : (3:Nat)^2 ≤ 3^(k-1) :=
        Nat.pow_le_pow_of_le (by decide) (by omega)
      have h9 : (3:Nat)^2 = 9 := by decide
      rw [h9] at h2
      exact h2
    have hlt : (GSTTowerFire.c (k-1) * u) % 3^k < 3^k :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    have ha : (GSTTowerFire.c 1 * u) % 9 < 9 := Nat.mod_lt _ (by decide)
    constructor
    · omega
    · omega

/-- **THE FREEZE.**  The tower coefficient stabilizes: `c w ≡ c v
[MOD 3^(v+1)]` for every `v ≤ w` — the diagonal is frozen below the
cut, the compression lane's standing law. -/
theorem wave_word_freeze (v w : Nat) (hw : v ≤ w) :
    GSTTowerFire.c w % 3^(v+1) = GSTTowerFire.c v % 3^(v+1) :=
  GSTGhostRay.c_stable v w hw

/-- **THE TOWER CANDIDATE WALL.**  Under the residual ghost
compression, every Cantorian exponent above 500 exceeds `3^997`: the
compression forces the three-free core onto a ghost ray, the pin
forces the core above the depth-1000 wall, and the exponent dominates
its core.  The tower candidate set above the kernel base is pushed
beyond `3^997` — the compression's own consequence, machine-cut. -/
theorem tower_candidate_wall
    (H : GSTWorldtraceMahler.ResidualGhostCompression)
    (K : Nat) (hK : 500 < K) (hCant : GSTClimbInfiniteFamily.CantorianPower K) :
    3^997 < K := by
  obtain ⟨sigma, u, hKu, hu⟩ :=
    GSTGhostRay.exists_three_free_decomp K K (by omega) (le_refl K)
  have hg : GhostRay u := H K sigma u hK hKu hu hCant
  have hw := ghost_ray_wall u hu hg
  have h3pos : 0 < 3^sigma := Nat.pow_pos (by decide)
  have h1le : 1 ≤ 3^sigma := by omega
  have hdom : 1 * u ≤ 3^sigma * u := Nat.mul_le_mul_right u h1le
  omega

/-- **THE RIDER-SHEET TOWER WALL.**  The same wall, sharpened on the
rider sheet: under the residual ghost compression, every Cantorian
exponent above 500 with rider core (`u ≡ 1 [MOD 3]`) is at least
`3^999`. -/
theorem tower_candidate_rider_wall
    (H : GSTWorldtraceMahler.ResidualGhostCompression)
    (K sigma u : Nat) (hK : 500 < K) (hKu : K = 3^sigma * u)
    (hu : ¬ 3 ∣ u) (hrider : u % 3 = 1)
    (hCant : GSTClimbInfiniteFamily.CantorianPower K) : 3^999 ≤ K := by
  have hg : GhostRay u := H K sigma u hK hKu hu hCant
  have hw := ghost_ray_rider_wall u hu hg hrider
  have h3pos : 0 < 3^sigma := Nat.pow_pos (by decide)
  have h1le : 1 ≤ 3^sigma := by omega
  have hdom : 1 * u ≤ 3^sigma * u := Nat.mul_le_mul_right u h1le
  omega

/-! ## §7 Receipts — the classical three only, zero sorryAx -/

#print axioms hypothesis_faces
#print axioms the_hypothesis_of_theory
#print axioms full_erdos_of_the_two_slots
#print axioms the_hypothesis_of_climb
#print axioms ghost_relative_precision
#print axioms ghost_head_spectrum
#print axioms ghost_lock_thin
#print axioms W1000_receipt
#print axioms inv2W1000_receipt
#print axioms K1000_receipt
#print axioms negK1000_add
#print axioms pi1000_receipts
#print axioms pi1000_size_receipts
#print axioms ghost_congruence_pow1000
#print axioms pin_cancel_core
#print axioms ghost_pin
#print axioms ghost_ray_wall
#print axioms ghost_ray_rider_wall
#print axioms mirror_stream_1_8
#print axioms mirror_stream_2_7
#print axioms mirror_stream_4_5
#print axioms lte_cube_law
#print axioms tower_sheet_mod_one
#print axioms omega_geo_sum_mod
#print axioms omega_cut_diagonal
#print axioms ghost_iff_all_ones_shape
#print axioms wave_word_freeze
#print axioms tower_candidate_wall
#print axioms tower_candidate_rider_wall

end GSTHypothesisKill

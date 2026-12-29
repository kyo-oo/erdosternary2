# WAVE 1 CONTINUATION — SEAT REPORT SUMMARIES (reconstructed from agent return messages after sandbox wipe; work dirs in A-13_work/ and receipts preserved)
**The original report files were destroyed by the second sandbox wipe; these are the agents' returned
summaries verbatim, plus reconstruction notes. The mathematical content is fully preserved here and
in A-18-AMENDMENT-1.md.**

## A-04 (census engine, sonnet) — COMPLETE
Report was at /home/z/breach-reports/A-04.md (lost; receipts in A-04_work/, lost; findings below verified).
1. L0r at 10^7: ZERO violations — all 71 F0 members with v₂≥2 (up to v₂=4, e.g. 6832=2⁴·427, 4960144)
   are quiet. L1 at 10^7: ZERO violations (all 232 F1 members quiet).
2. F1∩[1,10⁷): 232 members, 37 cores (34 family + 3 exceptions = 13·(3^j+1), j=10,11,12). F0∩[1,10⁷):
   239 members, 40 cores; exceptions structured as 3^j+3^{(j+1)/2}+1, 10(3^j+1), 13(3^j+1), 28(3^j+1).
3. NEW EXACT LAW: |S1_t|=|S0_t|=3·2^(t−2) for t=2..24 (|S_24|=12,582,912) — all-or-nothing branching +
   exactly-2-of-3 sibling survival, proven and machine-verified on every node.
4. Shift-product mechanism: (3^j+1)³=3^{3j}+3^{2j+1}+3^{j+1}+1 — four carry-free copies of F·c³;
   threshold j ≥ M+2 predicts the first passing member of every family exactly.
5. L0 violations: 21 at 10^7; cores frozen at {562, 7489, 61933} at that depth, all v₂≤1.
6. 4^m quiet ⟺ m∈{0,1,4} confirmed to m=30; ladder rungs killed: 4³=2101₃, 4¹²=1011120101000101₃,
   4¹³=11200021111001111₃. Theorem 1 spots + 10⁵ sweep clean. All banked A-18 lists reproduced exactly.

## A-02 (L1 carry-tree, opus) — COMPLETE, THEOREMS A–F BANKED
1. THEOREM A (branching law, proved by hand + machine 36,852 checks, 0 failures): children of r ∈ S_t
   share 4u³ mod 3^{t+1} (all-or-nothing); digit_{t+1}(4(r+j3^t)³) = (D + 4r²j) mod 3 with 4r² ≡ 1
   (mod 3) ⇒ exactly 1-of-3 dies at every node forever ⇒ |S_t| = 3·2^{t−2}, tree ≅ {0,1}^∞,
   F1 = eventually-zero immortal paths.
2. THEOREM B (trichotomy): first-2-at-p naturals die at column ≤ p, = p+1, or sup = ∞ — case (iii)
   parents exist for every p ≥ 3 (THEOREM C: v_p = 7·3^{p−1}+1 ∈ T_{p+1}, hand-proved, p ≤ 30) ⇒ no
   C·p window bound exists — window route DEAD.
3. THEOREM D (all-ones 2-intolerance, hand-proved): 4r_t³ = r_t + 3^t + (r_t−1)3^{2t} ⇒ any 2-digit on
   an all-ones prefix dies at the next column.
4. LEMMA E (2p-law): planted witness v_p dies at column exactly 2p (p = 5..30) by an isolated 1+1=2
   collision; planted-2 table: all 2^{p−1} quiet parents, p ≤ 14, max death ≤ 3p+3, zero survivors.
5. THEOREM F (census ×28,243): L1 violations < 3^24 = 2.82·10^11: ZERO; 100 F1 cores, all quiet, zero
   unexplained — exactly ALL-ONES(1..24) ∪ ONE-PLUS(3..23) ∪ {4,13,28,40,82,121,244}·(3^j+1) at every
   j ≥ M+2. [NOTE: the falsifier 871070230939 lies in (3^24, 3^26) — beyond this census, consistent.]
6. Obstacle delivered: L1 ⟺ F1 = shift-product closure of ALL-ONES ∪ ONE-PLUS — machine-verified to
   2.8·10^11 — tree shape alone cannot prove it (F0's identical tree shape admits 2-digited
   immortals: 562 et al.); the v₂ ≥ 2 discriminator was the hope — killed by A-05's falsifiers.

## A-05 (L0r, opus) — COMPLETE, FALSIFIER DISCOVERED
1. L0r (general): FALSIFIED. Witness n = 562·(3¹⁹+1) = 653,190,945,016: n³ quiet (four digit-disjoint
   copies of quiet 562³), n not quiet, v₂(n) = 3. Census at 10⁷ was structurally blind: falsifiers
   from core c first appear at size ≈ 9c⁴.
2. L0r′ (v₂≥3): FALSIFIED — same witness. EVERY v₂ ≥ k version: FALSIFIED (iteration lemma: odd-j
   shift-product adds exactly 2 to v₂; witnesses v₂ = 2..6 verified; from 7489 all even, from 562 all
   odd). NO valuation-based repair exists.
3. Non-quiet F0 core set grows with depth ("frozen" was a census artifact); extended census to
   3.49×10⁹: still {562, 7489, 61933} as primitives (3-stripped cores: +653190945016, 1959572833924
   at 3^26 per A-13).
4. Repair: powers of 4 provably never enter the falsifier forest (3^j+1 = 2^t ⟺ j ∈ {0,1}; odd
   primes 281/7489/61933 persist). Replacement rung L0r-POWER (4^{3m} quiet ⟹ 4^m quiet; verified
   m ≤ 31) follows from the Generation Theorem (GT): every non-quiet F0 unit is a primitive or
   c·(3^j+1).
5. Remaining obstacle delivered: GT (primitive freeze) — "every survivor path with a 2 is a doubled
   copy of a shorter survivor path"; routes: killed-digit branching analysis or carry-seed
   self-absorption.

## A-13 (GT crown seat, opus) — AGENT DIED AT DEADLINE; LOGS PRESERVED (A-13_work/)
Findings extracted from logs by the Berserker — see A-13.md. Decisive: L1-general FALSIFIED
(871070230939, smallest, in (3^24, 3^26)); F1 falsifier family verified (clean threshold j ≥ 78);
forest disjoint from powers of 2 (254731 persists); GT-F0 depth-2 copy-through verified; x+3x law
FALSE in general (x = 7), cube-restricted census 57 members all quiet; tree law |T_27| = 3·2^25.

# V-WAVE LEAN LANE (rebuilt after the sandbox wipe erased the K-wave bundle)

## Status: CI ALL GREEN (Lean 4.37.1, commit 6be762c — same as K-wave toolchain)

| File | Content | Status |
|---|---|---|
| certificate.lean | THE MASTER: GATE (L1_EXCL + L0_EXCL as explicit hypotheses) ⟹ Erdős ternary conjecture for powers of 4 (erdos_ternary_pow4'); Theorem 1; K=13 numeral kill | COMPILES, axioms [propext, Classical.choice, Quot.sound] |
| odd2_lemma.lean | ODD-2: 2^(2u+1) mod 9 ∈ {2,5,8}; d_0 = 2 always | COMPILES |
| mod8_lemma.lean | Mod8: 3^j + 1 = 2^e ⟺ j ∈ {0,1} | COMPILES |
| kills.lean | The nine numeral kills K = 5..13 + quiet_powers_small | COMPILES |
| descent.lean | Descent Lemma (KA-11 paper form) | WIP — statement frozen, proof OPEN (V48) |
| bridgeb.lean | Certificate B POWER-route bridges | WIP — OPEN (V49) |
| run_ci.sh | CI: compile ×4 + hygiene + axiom audit + negative control | ALL GREEN, exit 0 |

## THE WIRING (the day the GATE falls)
When ABSORB-TERMINATE is proved (in EXCL form: ∀ v ≥ 2, v ≠ 4: ¬quiet(4^(3v+1)); ∀ v ≥ 1: ¬quiet(4^(3v))),
supply the two lemmas as `h1`/`h0` to `erdos_ternary_pow4'` — the conjecture closes mechanically.
No other integration needed. Alternate route: Certificate B (POWER form) via descent.lean + bridgeb.lean (WIP).

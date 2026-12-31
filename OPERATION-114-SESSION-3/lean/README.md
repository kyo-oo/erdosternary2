# Operation 114 — core-only Lean lane (Lean 4.33.0-rc2, no Mathlib)

All files are kernel-checked locally with `lean` from `leanprover/lean4:v4.33.0-rc2` and depend only on
`propext, Classical.choice, Quot.sound`. None contains `sorry`, `admit`, a new axiom or `native_decide`.

| file | content |
|---|---|
| `certificate.lean`, `theorem1.lean`, `kills.lean`, `mod8_lemma.lean`, `odd2_lemma.lean` | the earlier campaign's lane, recompiled (conditional certificate; K = 2 mod 3) |
| `spine.lean` | lifting-the-exponent law for base 4; Theorem I (exact spine); exact quadratic edge; Theorem II; trap door |
| `residue_kills.lean` | residue-class kills at depths 5..10 by kernel evaluation |
| `quiet_tree.lean` | the quiet-exponent tree at every depth (imports `spine`) |

Compile:
```
lean certificate.lean && lean theorem1.lean && lean kills.lean && lean mod8_lemma.lean && lean odd2_lemma.lean
lean residue_kills.lean
lean -o spine.olean spine.lean && LEAN_PATH=. lean quiet_tree.lean
```

## Selector rounds (2026-12-31)

`r1a_roof.lean`, `r1b_runs.lean`, `r1c_tree_gate.lean`, `r1d_statement.lean`, `r2a_guarded.lean`,
`r2b_least.lean`, `r3a_descent.lean` (namespaces `R1A` ... `R3A`; later files import earlier ones).
The lane `.github/workflows/selector-core-lean.yml` compiles every file of this directory as a module and
audits the axioms. The content and the one remaining proposition are described in `../SELECTOR-ROUNDS.md`.

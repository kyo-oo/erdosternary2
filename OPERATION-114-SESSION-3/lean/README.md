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

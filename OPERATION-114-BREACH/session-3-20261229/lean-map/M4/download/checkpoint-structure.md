# M4 checkpoint 1 — STRUCTURE of ker07-snapshot (VERIFIED, python3 -I inventory.py / statements.py / root_compare.py)

- Lean files under ker07-snapshot/: 774 (1138 files total in the directory tree). Total Lean lines: 109,309.
- Top level: branches/ (762 files, 19 sub-directories), workbench/ (6), archive/, Challenge.lean, Solution.lean,
  GSTTactic.lean, ErdosTernary2.lean. Non-Lean: README.md, GIT_HISTORY.md, CHRONOLOGY_INDEX.md, PACKAGE_LAYOUT.md,
  SOL_BRANCHES_CHRONOLOGY.md, COMPARATOR_RUNS.md, SOURCE_MANIFEST.json, lakefile.toml, lean-toolchain, comparator_config.json,
  handoff/ (bundle + zip), scripts/, docs/, payload/, .github/, .devcontainer/.
- md5 groups: 774 (every file has a distinct md5; NO byte-identical copies anywhere in the snapshot).
- Theorem-name-set groups: 91 (68 with more than one member). Largest groups = the many branch copies of the same file.
- Statement-level: 709 declared names (theorem/def/abbrev/axiom) in the snapshot; exactly 1 name hashes to two statement
  strings (gst_word_12102_synchronizesS) and that is an artefact of a `let ... :=` default splitting the statement —
  so 0 real statement variants. Every one of the 774 files is statement-identical to its group representative.
- Token totals (regex word counts over raw text incl. comments): def 1005, theorem 4890, lemma 4, axiom 106, sorry 6,
  native_decide 15. Declaration-line counts: theorem 4556, lemma 0, def 1005, axiom 9.
- Distinct files (new theorem-name sets, greedy in the prescribed priority order): 90, totalling 13,682 lines;
  they carry 165 def / 598 theorem tokens / 4 lemma / 15 axiom tokens / 1 sorry / 3 native_decide.
  The other 684 files have theorem-name sets contained in the union of those seen before them.
- Root comparison (everything outside ker07-snapshot on branch astra/operation-114-session3): 413 Lean files
  (203 at the top level, 199 in OPERATION-114-BREACH/, 7 in modules/, 2 in questions/, 1 in ErdosTernary2/).
  Snapshot theorem names 547; root theorem names 2866; shared 448; ONLY IN SNAPSHOT 99; only in root 2418.
  Snapshot def names 162, root 545, only-snapshot defs 46.
- 480 snapshot files have a same-named file at the root; 472 of those pairs have identical theorem-name sets.
- The 4 root-named files (ErdosTernary2.lean, Solution.lean, GSTTactic.lean, Challenge.lean): 0 shared-name statement
  differences between snapshot copy and root copy.
- The 99 snapshot-only names live in 21 distinct files; none has an un-`S` twin in the root (VERIFIED by git grep on 6 names).

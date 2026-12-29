# COMMAND REPORT — BUILD OF EVERY LEAN MODULE ON GITHUB (Mathlib present)

Workflow: `.github/workflows/operation-114-all-lean.yml`, run 52432806334 on commit 423e62ef (2026-12-29, 29 minutes),
runner: ubuntu-latest, `leanprover/lean-action@v1` with `lake exe cache get`.

## 1. Libraries
`GSTTactic` and `GSTLocalClosure` (the two libraries the default target does not build) compiled; the default
`ErdosTernary2` build is the repository's own 'Lean Action CI', green on every push of this session.

## 2. Standalone top-level Lean files, compiled in dependency order with `lake env lean`

| Outcome | Count |
|---|---|
| compile (exit 0) | 167 |
| genuine compile errors | 20 |
| not checkable yet (import a file with errors) | 14 (+ `Main.lean`, `ErdosTernary2.lean`, which are the built targets) |

Passing files that use `sorry`: **0** (grep over all logs).

## 3. The 20 files that do not compile, with the first error

| File | First error |
|---|---|
| `ComparatorSmokeChallenge.lean` | line 20:0: error: unterminated comment |
| `ComparatorSmokeSolution.lean` | line 20:0: error: unterminated comment |
| `GPT56Step6SignClosure.lean` | line 103:2: error: omega could not prove the goal: |
| `GSTCanonicalFirstGateControl.lean` | line 43:22: error: Function expected at |
| `GSTFinalPrefixOneDirectU2DCollision.lean` | line 173:2: error: omega could not prove the goal: |
| `GSTFinalResidualChildConnector.lean` | line 63:9: error: Unknown identifier `digit3` |
| `GSTFinalResidualCollision.lean` | line 128:4: error: omega could not prove the goal: |
| `GSTFinalResidualCompositorProbe.lean` | line 414:2: error: omega could not prove the goal: |
| `GSTFinalResidualConnector.lean` | line 71:6: error: omega could not prove the goal: |
| `GSTFinalResidualInfiniteLedgerProbe.lean` | line 181:2: error: omega could not prove the goal: |
| `GSTFinalResidualOntologicalClosure.lean` | line 301:2: error: omega could not prove the goal: |
| `GSTFourPowerAffinePrefixIsometry.lean` | line 28:6: error: Type mismatch: After simplification, term |
| `GSTFourPowerDirectTransplantProbe.lean` | line 37:4: error: Unknown identifier `GSTFourPowerDirectExistenceNoAxiom` |
| `GSTFourPowerMultiscaleRenormalization.lean` | line 72:4: error: Type mismatch: After simplification, term |
| `GSTGraphV2CanonicalEscapeProbe.lean` | line 39:35: error: unsolved goals |
| `GSTGraphV2FourPowerRelocationClosure.lean` | line 24:62: error: Type mismatch |
| `GSTHandwrittenPrefixOneLivePackage.lean` | line 14:14: error: Function expected at |
| `GSTStep6Close.lean` | line 26:42: error: Application type mismatch: The argument |
| `Task33FourPowerPropagationAttempt.lean` | line 20:62: error: Type mismatch |
| `Task4FourPowerMasterAttempt.lean` | line 20:63: error: Application type mismatch: The argument |

## 4. The files not checkable until an import is fixed

`GSTCanonicalEnergyControl.lean`, `GSTFourPowerThirdWaveMultiscaleBridge.lean`, `GSTFourPowerThirdWaveMultiscaleClosure.lean`, `GSTHandwrittenBigNSignedKernel.lean`, `GSTHandwrittenBigNThreeWorldFactors.lean`, `GSTPrefixOneCanonicalRectangleProbe.lean`, `GSTPrefixOnePhaseIncidenceControl.lean`, `GSTPrefixOneSpacetimeIncidenceControl.lean`, `GSTResidualOmegaRevival.lean`, `GSTStep6CloseShellTest.lean`, `GSTStep6CloseTest.lean`, `Task33ClassifierProbe.lean`, `Task33PowerToResidualAdapter.lean`, `Task33ResidualCollisionBridge.lean`

## 5. Reading
The errors are ordinary Lean errors (seven `omega could not prove the goal`, type mismatches, two unknown
identifiers, two unterminated comments), not missing dependencies: each of these 20 files had all of its imports
available when it was compiled. They are therefore statements on the branch that are not currently machine-
checked. Nothing in this report concerns the session's own files (`spine`, `quiet_tree`, `separation`,
`f03_digits`, `residue_kills`), which are compiled by the separate session CI with core Lean only.

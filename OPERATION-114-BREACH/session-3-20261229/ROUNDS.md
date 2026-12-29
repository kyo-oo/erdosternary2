# ROUNDS LOG — continuous program (four seats per round), session of 2026-12-29

Branch pushed after every round: `astra/operation-114-session3` (folder `OPERATION-114-BREACH/session-3-20261229`).
CI: `operation-114-session3-ci.yml` (core-only Lean) and the repository's `lean_action_ci.yml` (Mathlib build).

| Round | Seats | Status | Headline |
|---|---|---|---|
| 1 | A05, F01, B01, G01 | A05 running; others done | F01: vertical balance and carry automata proved; four of the brief's six "verified" Division F results exist nowhere in the repository and two fail; infinite 3-adic absorbers exist. B01: chart bijection, conservation law, separation theorem (s' >= 2s+1), rigidity; DEAD as a route by itself. G01: cardinal identity and Navigation recurrence exact; the 2-adic world is blind; DEAD. GitHub: full Mathlib build of the repository PASSED on the session branch; core-only CI PASSED. |
| 2 (rolling) | D02, F02, H01, B02 | H01 done; others running | H01 (Division H determinant ledger): DEAD in its ledger form — credits come from three different objects; the ledger's positive separation is an artifact of reducing entries mod 3^8; K01's "log_3" column is the natural log; real chain gap 0.167 n^3. Seat finding; adversarial check pending. |
| 1 (complete) | A05 | done | A05 (cancelled-hit runs): longest run of cancelled linear hits inside the two-term zone is exactly s (PROVED); across charts runs are unbounded (PROVED); for a fixed chart unboundedness is CONJECTURED. Runs cannot give a positive result. |
| 2 (complete) | F02 | done | F02 (multiply-by-4 digit map): exact classification of quiet Y with 4Y + c quiet for c = 0..3; live digit language is regular with exactly seven minimal forbidden factors {22, 002, 011, 102, 110, 201, 210}; quietness of 4^K is decided by a window of h + 1 digits of 4^(K-h) plus one carry, and no carry-free window exists; Y, 4Y, 16Y all quiet implies Y = 0. CORRECTION: F01's statement "the carry into column p equals d_{p-1}(Y)" is false (all carries vanish for quiet Y); its conclusion (4Y quiet iff no factor 11) stands. |
| 3 (rolling) | C01, I04 | running | launched after D02 relaunch (first D02 attempt crashed on an oversized response) |
| 3 (Command) | Command | done | Command: separation.lean — kernel-verified port of B01's Theorem S (13 theorems, exit 0); independent check 12 528 pairs, 0 violations. CI: manual workflow `operation-114-all-lean.yml` compiles every Lean module and standalone top-level file with Mathlib on GitHub (run 52429244974). |

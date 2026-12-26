#!/usr/bin/env bash
# ═══════════════════════════════════════════════════════════════════════════
# KH-03 PUSH PLAN — the exact command sequence for COMMAND (not KH-03:
# campaign law: "Do NOT git push (Command pushes)"). Prepared and verified
# by KH-03; every step is dry-run-verified except the final push.
# ═══════════════════════════════════════════════════════════════════════════
set -euo pipefail

REPO=/home/z/erdos-clone
BUNDLE=/home/z/breach-reports/LEAN-BUNDLE
DEST="$REPO/OPERATION-114-BREACH/lean-kwave"
BRANCH=astra/nonlinear-breach-114

cd "$REPO"

# 1. branch (already checked out locally at assembly time; verify clean)
git checkout "$BRANCH"
git status --porcelain   # expect empty before the copy

# 2. land the bundle (logs/ included: the negative-control refusals are
#    receipts; run_ci.sh regenerates them on every run anyway)
mkdir -p "$DEST"
cp -a "$BUNDLE/." "$DEST/"

# 3. in-situ green check (must exit 0; ~6 s; uses lean-kwave/lean-toolchain
#    pin v4.37.1 — independent of the repo-root 4.33.0-rc2/Mathlib lane)
( cd "$DEST" && ./run_ci.sh )

# 4. commit (message prepared at K-work/KH-03/commit-message.txt)
git add "$DEST"
git commit -F /home/z/breach-reports/K-work/KH-03/commit-message.txt

# 5. PUSH — Command only
git push origin "$BRANCH"

# Expected result: OPERATION-114-BREACH/lean-kwave/ with 14 tracked files:
#   README.md  STATEMENT-MANIFEST.md  CHECKSUMS.sha256  lean-toolchain
#   run_ci.sh  lean/{theorem1,mod8_lemma,odd2_lemma,certificate,kills}.lean
#   negative/{probe6,probe7,probe8}_negative.lean
#   negative/kg06_probe_shape_fail.lean  logs/*.out (10 files)

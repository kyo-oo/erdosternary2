#!/bin/sh
# PD harness: copy of the deliverable whose import block (and ONLY its import block) is replaced by the
# prelude HarnessPD.lean (verbatim definitions + axiom stand-ins).  Then kernel-check on core Lean.
set -e
export PATH="$HOME/.elan/bin:$PATH"
SEAT=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-13/PD
SRC=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/PDDivisionDDecimationLaw.lean
cd "$SEAT/harness"
lean -o HarnessPD.olean HarnessPD.lean
awk 'BEGIN{done=0} /^import /{ if(!done){print "import HarnessPD"; done=1}; next } {print}' "$SRC" > PDDivisionDDecimationLaw.harness.lean
# diff of the two files must consist of import lines only
diff "$SRC" PDDivisionDDecimationLaw.harness.lean | grep '^[<>]' | grep -v 'import ' && { echo "UNEXPECTED DIFF"; exit 1; } || true
TC=$(dirname "$(dirname "$(readlink -f "$(command -v lean)")")")/lib/lean
LEAN_PATH="$SEAT/harness:$TC" lean PDDivisionDDecimationLaw.harness.lean

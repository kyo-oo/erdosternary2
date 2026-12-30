#!/bin/sh
# PB harness: copy of the deliverable whose import block (and ONLY whose import block) is replaced
# by the prelude HarnessPB.lean (verbatim definitions + axiom stand-ins).  Then kernel-check on core Lean.
set -e
export PATH="$HOME/.elan/bin:$PATH"
SEAT=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-13/PB
SRC=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/PBDivisionBTransformationLaw.lean
cd "$SEAT"
awk 'BEGIN{done=0} /^import /{ if(!done){print "import HarnessPB"; done=1}; next } {print}' "$SRC" > PBDivisionBTransformationLaw.harness.lean
# diff of the two files must consist of the import block only
diff "$SRC" PBDivisionBTransformationLaw.harness.lean | grep '^[<>]' | grep -v 'import ' && { echo "UNEXPECTED DIFF"; exit 1; } || true
lean -o HarnessPB.olean HarnessPB.lean
TC=$(dirname "$(dirname "$(readlink -f "$(command -v lean)")")")/lib/lean
LEAN_PATH="$SEAT:$TC" lean PBDivisionBTransformationLaw.harness.lean

#!/bin/sh
# RB harness: (1) regenerate the prelude HarnessRB.lean from the REAL sources (byte-exact statements,
# gen_prelude.py); (2) copy of the deliverable whose import block (and ONLY its import block) is replaced
# by `import HarnessRB`; (3) kernel-check on core Lean 4.33 (no Mathlib in this sandbox).
set -e
export PATH="$HOME/.elan/bin:$PATH"
SEAT=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-13/RB
SRC=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/PBDivisionBTransformationLaw.lean
python3 -I "$SEAT/gen_prelude.py"
cd "$SEAT"
awk 'BEGIN{done=0} /^import /{ if(!done){print "import HarnessRB"; done=1}; next } {print }' "$SRC" > PBDivisionBTransformationLaw.harness.lean
# the two files must differ in the import block only
diff "$SRC" PBDivisionBTransformationLaw.harness.lean | grep '^[<>]' | grep -v 'import ' && { echo "UNEXPECTED DIFF"; exit 1; } || true
# hygiene: forbidden tokens in the deliverable (outside comments)
grep -v -E '^\s*--' "$SRC" | grep -n -E "\b(sorry|admit|native_decide|set_option)\b|^axiom " && { echo "HYGIENE FAIL"; exit 1; } || true
lean -o HarnessRB.olean HarnessRB.lean
TC=$(dirname "$(dirname "$(readlink -f "$(command -v lean)")")")/lib/lean
LEAN_PATH="$SEAT:$TC" lean PBDivisionBTransformationLaw.harness.lean > harness.log 2>&1 && echo "HARNESS PASS" || { echo "HARNESS FAIL"; exit 1; }
echo "errors: $(grep -c 'error' harness.log)  axiom lines: $(grep -c 'depends on axioms\|does not depend on any axioms' harness.log)"
grep -c "^#print axioms" "$SRC"
grep "depends on axioms" harness.log | sed -E "s/.*depends on axioms: //" | sort | uniq -c

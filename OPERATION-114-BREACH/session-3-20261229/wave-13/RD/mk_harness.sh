#!/bin/sh
# RD harness (seat PD repair): (1) regenerate the prelude HarnessRD.lean from the REAL sources
# (byte-exact statements, gen_prelude.py); (2) copy of the deliverable whose import block (and ONLY
# its import block) is replaced by `import HarnessRD`; (3) kernel-check on core Lean 4.33 (no Mathlib
# in this sandbox).  Exit status: 0 iff the copy differs in the import block only, passes hygiene, and
# compiles with 0 errors.
export PATH="$HOME/.elan/bin:$PATH"
SEAT=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-13/RD
SRC=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/PDDivisionDDecimationLaw.lean
cd "$SEAT/harness"
python3 -I "$SEAT/gen_prelude.py" || exit 1
# independent byte-exactness audit of every prelude block against the real sources
python3 -I "$SEAT/audit_prelude.py" "$SEAT/harness/HarnessRD.lean" || exit 1
awk 'BEGIN{done=0} /^import /{ if(!done){print "import HarnessRD"; done=1}; next } {print }' "$SRC" > PDDivisionDDecimationLaw.harness.lean
# the two files must differ in the import block only
diff "$SRC" PDDivisionDDecimationLaw.harness.lean | grep '^[<>]' | grep -v 'import ' && { echo "UNEXPECTED DIFF"; exit 1; } || true
# hygiene: forbidden tokens in the deliverable (outside comments)
grep -v -E '^\s*--' "$SRC" | grep -n -E "\b(sorry|admit|native_decide|set_option)\b|^axiom " && { echo "HYGIENE FAIL"; exit 1; } || true
lean -o HarnessRD.olean HarnessRD.lean > prelude.log 2>&1 || { echo "PRELUDE FAIL"; cat prelude.log | head -30; exit 1; }
TC=$(dirname "$(dirname "$(readlink -f "$(command -v lean)")")")/lib/lean
LEAN_PATH="$SEAT/harness:$TC" lean PDDivisionDDecimationLaw.harness.lean > harness.log 2>&1 && echo "HARNESS PASS" || echo "HARNESS FAIL"
echo "errors: $(grep -c 'error' harness.log)  axioms-of lines: $(grep -c 'depends on axioms\|does not depend on any axioms' harness.log)"
echo "#print axioms in deliverable: $(grep -c '^#print axioms' "$SRC")"
grep "depends on axioms" harness.log | sed -E "s/.*depends on axioms: //" | sort | uniq -c
test "$(grep -c 'error' harness.log)" = 0

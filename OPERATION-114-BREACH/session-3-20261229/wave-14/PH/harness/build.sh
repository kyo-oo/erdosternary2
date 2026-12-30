#!/bin/sh
# PH harness: (1) regenerate the prelude HarnessPH.lean from the REAL sources (byte-exact statements,
# gen_prelude.py); (2) copy of a deliverable whose import block (and ONLY its import block) is replaced
# by `import HarnessPH`; (3) kernel-check on core Lean 4.33 (no Mathlib in this sandbox).
# Usage: build.sh <deliverable.lean>
set -e
export PATH="$HOME/.elan/bin:$PATH"
SEAT=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-14/PH/harness
SRC="$1"
B=$(basename "$SRC" .lean)
python3 -I "$SEAT/gen_prelude.py"
cd "$SEAT"
lean -o HarnessPH.olean HarnessPH.lean
awk 'BEGIN{done=0} /^import /{ if(!done){print "import HarnessPH"; done=1}; next } /^import /{next} {print }' "$SRC" > "$B.harness.lean"
diff "$SRC" "$B.harness.lean" | grep '^[<>]' | grep -v 'import ' && { echo "UNEXPECTED DIFF"; exit 1; } || true
grep -v -E '^\s*--' "$SRC" | grep -n -E "\b(sorry|admit|native_decide|set_option)\b|^axiom " && { echo "HYGIENE FAIL"; exit 1; } || true
TC=$(dirname "$(dirname "$(readlink -f "$(command -v lean)")")")/lib/lean
LEAN_PATH="$SEAT:$TC" lean "$B.harness.lean" > "$B.harness.log" 2>&1 && echo "HARNESS PASS" || echo "HARNESS FAIL"
echo "errors: $(grep -c 'error' "$B.harness.log")  axiom-report lines: $(grep -c 'depends on axioms\|does not depend on any axioms' "$B.harness.log")"
grep -n "error" "$B.harness.log" | head -${2:-14}

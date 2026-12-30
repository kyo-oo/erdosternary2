#!/bin/bash
# Seat R3 harness builder (test device only).
# Usage: build_harness.sh [path-to-law-file]   (default: the law file in place)
# Concatenates harness_header.lean with the law file minus its first 9 lines
# (the comment header and `import ErdosTernary2`) and compiles with local Lean 4 core.
export PATH="$HOME/.elan/bin:$PATH"
SEAT=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-13/R3
LAW=${1:-/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/S3ResidueNavigationLaw.lean}
sed -n '9p' "$LAW" | grep -q '^import ErdosTernary2$' || { echo "line 9 of law file is not the import"; exit 2; }
cat "$SEAT/harness_header.lean" > "$SEAT/Harness.lean"
tail -n +10 "$LAW" >> "$SEAT/Harness.lean"
lean "$SEAT/Harness.lean" > "$SEAT/Harness.out" 2>&1
echo "exit=$?"
echo "errors: $(grep -c 'error' "$SEAT/Harness.out")  warnings: $(grep -c 'warning' "$SEAT/Harness.out")  sorryAx: $(grep -c 'sorryAx' "$SEAT/Harness.out")  print-axiom lines: $(grep -c 'depends on axioms' "$SEAT/Harness.out")"

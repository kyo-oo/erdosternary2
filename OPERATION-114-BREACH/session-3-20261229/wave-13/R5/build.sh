#!/bin/bash
# R5 harness builder: stand-in header + body of S5WorldtraceTailLaw.lean (+ body of the companion).
# `import` lines are dropped (the header replaces them by axiom stand-ins), everything else is verbatim.
# Usage: bash build.sh            -> main law file body + companion body (the companion imports the main file)
#        bash build.sh main       -> only the main law file body
set -u
export PATH="$HOME/.elan/bin:$PATH"
SEAT=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-13/R5
LAWS=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new
MODE="${1:-both}"
OUT="$SEAT/harness_$MODE.lean"
cat "$SEAT/harness_header.lean" > "$OUT"
grep -v '^import ' "$LAWS/S5WorldtraceTailLaw.lean" >> "$OUT"
if [ "$MODE" = "both" ]; then
  echo "" >> "$OUT"
  grep -v '^import ' "$LAWS/S5WorldtraceCarryRead.lean" >> "$OUT"
fi
cd "$SEAT" && lean "$OUT" > "$SEAT/harness_$MODE.out" 2>&1
echo "mode=$MODE exit=$? errors=$(grep -c 'error' "$SEAT/harness_$MODE.out") sorryAx=$(grep -c 'sorryAx' "$SEAT/harness_$MODE.out") axiom_prints=$(grep -c 'depends on axioms\|does not depend' "$SEAT/harness_$MODE.out")"
grep -n "error" "$SEAT/harness_$MODE.out" | head -${2:-12}

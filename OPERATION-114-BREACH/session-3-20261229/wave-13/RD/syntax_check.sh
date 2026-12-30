#!/bin/sh
# RD syntactic audit of the repaired steps (see syntax_check/gen_syncheck.py).  Exit status 0 iff every
# check passes; the only remaining errors must be the two `unsolved goals` left by `rewrite` + `synRefl`.
export PATH="$HOME/.elan/bin:$PATH"
SEAT=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-13/RD
cd "$SEAT"
python3 -I syntax_check/gen_syncheck.py harness/PDDivisionDDecimationLaw.harness.lean syntax_check/synall.lean || exit 1
TC=$(dirname "$(dirname "$(readlink -f "$(command -v lean)")")")/lib/lean
LEAN_PATH="$SEAT/harness:$TC" lean syntax_check/synall.lean > syntax_check/syncheck.log 2>&1
echo "errors: $(grep -c 'error' syntax_check/syncheck.log) (expected 2: the two goals left open on purpose)"
grep "error" syntax_check/syncheck.log | sed -E 's/.*error: //' | sort | uniq -c
# every check that reports a failure throws its own message; none may appear
if grep -q "not a structural subterm\|not a syntactic reflexivity\|has not been implemented\|unknown tactic" syntax_check/syncheck.log; then echo "SYNTAX CHECK FAIL"; exit 1; fi
test "$(grep -c 'error' syntax_check/syncheck.log)" = 2 && echo "SYNTAX CHECK PASS"

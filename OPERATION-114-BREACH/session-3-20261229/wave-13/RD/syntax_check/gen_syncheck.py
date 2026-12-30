#!/usr/bin/env python3
"""RD syntactic audit of the REPAIRED steps (scratch tool; NOT a deliverable).  Produces a copy of the
harness copy of the deliverable in which every repaired `rw` is split so that, right before each
rewrite rule is applied, a `synGoal`/`synHyp` check asserts that the rule's left-hand side occurs
STRUCTURALLY (Expr structural equality, no defeq) in its target, and in which the goal-closing rewrites
end with `rewrite` + `synRefl` (the remaining goal must be `a = a` / `a ↔ a` with structurally equal
sides).  This is the property that failed on the GitHub kernel lane (patterns `3 ^ (k+1)` vs numerals
matched locally only through defeq).  Run by syntax_check.sh."""
import sys
harness_copy, out = sys.argv[1], sys.argv[2]
s = open(harness_copy, encoding='utf-8').read()
reps = [
 ("      rw [op114_pd_classes_0, Nat.mod_eq_of_lt hx] at hmem\n      exact hmem",
  "      rw [op114_pd_classes_0] at hmem\n      synHyp hmem ~ (x % 3 ^ (0 + 1))\n      rw [Nat.mod_eq_of_lt hx] at hmem\n      synHyp hmem ~ (x)\n      exact hmem"),
 ("  rw [h1, h2, h27]",
  "  rewrite [h1, h2]\n  synGoal (3 ^ (2 + 1))\n  rewrite [h27]\n  synRefl"),
 ("  rw [h9, op114_pd_rows_stabilise 1 s u hs, op114_pd_cut_diagonal 1 u]",
  "  synGoal (9)\n  rw [h9]\n  synGoal (gstNavigationConstant s u % 3 ^ (1 + 1))\n  rw [op114_pd_rows_stabilise 1 s u hs]\n  synGoal (gstNavigationConstant 1 u % 3 ^ (1 + 1))\n  rewrite [op114_pd_cut_diagonal 1 u]\n  synRefl"),
 ("    rw [Nat.pow_zero, Nat.div_one, hp9, ← h9]\n    exact GSTHypothesisKill.head9_mod3 u",
  "    rw [Nat.pow_zero, Nat.div_one]\n    synGoal (3 ^ (1 + 1))\n    rw [hp9]\n    synGoal (gstNavigationConstant s u % 9)\n    rw [← h9]\n    exact GSTHypothesisKill.head9_mod3 u"),
 ("    rw [hp9, ← h9] at h1\n    exact h1",
  "    synHyp h1 ~ (3 ^ (1 + 1))\n    rw [hp9] at h1\n    synHyp h1 ~ (gstNavigationConstant s u % 9)\n    rw [← h9] at h1\n    exact h1"),
]
for a, b in reps:
    assert s.count(a) == 1, 'repair site not found (exactly once): ' + a[:60]
    s = s.replace(a, b)
body = '\n'.join(l for l in s.split('\n') if not l.startswith('import '))
open(out, 'w', encoding='utf-8').write(open('syntax_check/SynCheck.lean', encoding='utf-8').read()
                                       + '\nsection SynCheck\n' + body + '\nend SynCheck\n')
print('sites: %d | checks: synGoal %d synHyp %d synRefl %d' % (len(reps), s.count('synGoal'), s.count('synHyp'), s.count('synRefl')))

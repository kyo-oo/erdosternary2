-- syntactic-containment checker (scratch tool; NOT part of the deliverable): succeeds only if the
-- elaborated term `t` occurs STRUCTURALLY (Expr structural equality, no defeq) in the goal or in
-- the type of hypothesis `h`.
import Lean
import HarnessRD
open Lean Elab Tactic Meta in
partial def subTerm? (e pat : Expr) : Bool :=
  e == pat || match e with
    | .app f a => subTerm? f pat || subTerm? a pat
    | .lam _ d b _ | .forallE _ d b _ => subTerm? d pat || subTerm? b pat
    | .letE _ t v b _ => subTerm? t pat || subTerm? v pat || subTerm? b pat
    | .mdata _ b | .proj _ _ b => subTerm? b pat
    | _ => false
open Lean Elab Tactic Meta in
elab (name := synGoal) "synGoal" t:term : tactic => withMainContext do
  let pat ← instantiateMVars (← withRef t <| elabTerm t none)
  let ty ← instantiateMVars (← getMainTarget)
  let found := subTerm? ty pat
  unless found do throwError "pattern not a structural subterm of the goal:{indentExpr pat}{indentExpr ty}"
open Lean Elab Tactic Meta in
elab (name := synHyp) "synHyp" h:ident "~" t:term : tactic => withMainContext do
  let pat ← instantiateMVars (← withRef t <| elabTerm t none)
  let fvarId ← getFVarId h
  let ty ← instantiateMVars (← inferType (.fvar fvarId))
  let found := subTerm? ty pat
  unless found do throwError "pattern not a structural subterm of {h}:{indentExpr pat}{indentExpr ty}"
open Lean Elab Tactic Meta in
elab (name := synRefl) "synRefl" : tactic => withMainContext do
  -- the goal must be `Eq/Iff a a` with STRUCTURALLY equal sides (no defeq)
  let ty := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let args := ty.getAppArgs
  let lhs := if ty.getAppFn.isConstOf ``Eq then args[1]? |>.getD (.bvar 0) else args[0]? |>.getD (.bvar 0)
  let rhs := if ty.getAppFn.isConstOf ``Eq then args[2]? |>.getD (.bvar 1) else args[1]? |>.getD (.bvar 1)
  if !(ty.getAppFn.isConstOf ``Eq || ty.getAppFn.isConstOf ``Iff) || lhs != rhs then
    throwError "goal is not a syntactic reflexivity:{indentExpr ty}"

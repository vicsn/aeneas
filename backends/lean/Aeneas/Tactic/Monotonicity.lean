module
public import Lean
public meta import Lean
-- For the definition of [admissible]
import all Init.Internal.Order.Basic
public section

/-!
# The `aeneas_monotonicity` tactic

Lean proves the monotonicity of a `partial_fixpoint` definition with the
`monotonicity` tactic, which fails when a recursive call is an argument of a
function which is not known to be monotone. This happens with the methods of a trait
implementation which give the implementation to a generic function, for instance:

```lean
def Elements.Insts.Butterflies.quad (self : Elements) (pos dist : Usize) : Result Elements :=
  two_layers ({ xor := Elements.Insts.Butterflies.xor,
                quad := Elements.Insts.Butterflies.quad } : Butterflies Elements) self pos dist
partial_fixpoint monotonicity by aeneas_monotonicity
```

`aeneas_monotonicity` applies the steps of `monotonicity`, and when they fail
it unfolds the function at the head of the goal (`two_layers` above) and reduces the
projections of structure literals. It handles the fixed points which result from unfolding
a `partial_fixpoint` definition (for instance a loop) with `monotone_fix`.

The tactic only builds a proof term: the kernel checks it.
-/

namespace Aeneas.Monotonicity

open Lean Lean.Order

/-- A fixed point is monotone in its functional. -/
theorem monotone_fix {γ : Sort u} [PartialOrder γ] {α : Sort v} [CCPO α]
  (F : γ → α → α) (hF : ∀ g, monotone (F g)) (hmono : monotone F) :
  monotone (fun g => fix (F g) (hF g)) := by
  intro g1 g2 hle
  apply fix_induct (hF g1) (fun x => x ⊑ fix (F g2) (hF g2))
  · exact fun (c : α → Prop) hc h => csup_le hc h
  · intro x hx
    rw [fix_eq (hF g2)]
    exact PartialOrder.rel_trans (hmono g1 g2 hle x) (hF g2 _ _ hx)

open Meta Elab Tactic

/-- Make progress on a goal `monotone (fun f => e)` on which the
    `monotonicity` steps fail: unfold the head of `e` and reduce the result,
    or apply [monotone_fix] if `e` is a fixed point. -/
meta def unfoldStuck (goal : MVarId) : MetaM (Option (List MVarId)) := goal.withContext do
  let type ← goal.getType
  match_expr type with
  | Lean.Order.monotone _α _inst _β _instβ f =>
    let f ← instantiateMVars f
    let f := f.headBeta
    let f ← if f.isLambda then pure f else etaExpand f
    let body := f.bindingBody!
    -- A fixed point, maybe applied to arguments
    if body.isAppOf ``Lean.Order.fix then
      let thm := if body.getAppNumArgs > 4 then ``monotone_apply else ``monotone_fix
      return some (← goal.apply (← mkConstWithFreshMVarLevels thm))
    let body? ← withLocalDeclD f.bindingName! f.bindingDomain! fun x => do
      let e := body.instantiate1 x
      let e' ← withTransparency .all <| whnfCore e
      let e' ← if e' != e then pure (some e') else withTransparency .all <| unfoldDefinition? e
      match e' with
      | none => return none
      | some e' =>
        let e' ← withTransparency .all <| whnfCore e'
        return some (e'.abstract #[x])
    let some body := body? | return none
    let f' := f.updateLambdaE! f.bindingDomain! body
    return some [← goal.replaceTargetDefEq (mkApp type.appFn! f')]
  | _ => return none

/-- Prove a monotonicity goal. [fuel] bounds the number of unfoldings along a branch. -/
meta partial def solve (fuel : Nat) (goal : MVarId) : MetaM Unit := do
  if ← goal.isAssigned then return
  let goals? ← try some <$> Lean.Meta.Monotonicity.solveMonoStep (goal := goal)
    catch ex =>
      if fuel == 0 then throw ex
      let some goals ← unfoldStuck goal | throw ex
      goals.forM (solve (fuel - 1))
      pure none
  if let some goals := goals? then goals.forM (solve fuel)

/-- Prove the monotonicity goal of a `partial_fixpoint` definition, unfolding the
    functions which are not known to be monotone. -/
syntax (name := aeneasMonotonicity) "aeneas_monotonicity" : tactic

@[tactic aeneasMonotonicity]
meta def evalAeneasMonotonicity : Tactic := fun _ =>
  liftMetaTactic fun goal => do
    solve 64 goal
    return []

end Aeneas.Monotonicity

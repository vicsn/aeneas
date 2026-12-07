module
public import Aeneas
public import OptionMethods.OptionMethods
public section

open Aeneas Aeneas.Std Result

namespace option_methods

/-! Proofs for the `Option::as_ref` and `Option::as_mut` examples. -/

attribute [local step_simps]
  as_ref_len.closure.Insts.CoreOpsFunctionFnOnceTupleShared1VecU32Usize.call_once
  core.option.Option.map_some core.option.Option.map_none

/-- `as_ref` then `map`: the length of the payload, and `none` on `none`. -/
theorem as_ref_len_some (v : alloc.vec.Vec U32) :
    as_ref_len (some v) ⦃ o => o = some v.len ⦄ := by
  unfold as_ref_len
  step*

theorem as_ref_len_none : as_ref_len none ⦃ o => o = none ⦄ := by
  unfold as_ref_len
  step*

/-- `as_mut` writes `42` into `some`, and leaves `none`. -/
theorem as_mut_example_some (v : U32) : as_mut_example (some v) ⦃ y => y = some 42#u32 ⦄ := by
  unfold as_mut_example
  step*

theorem as_mut_example_none : as_mut_example none ⦃ y => y = none ⦄ := by
  unfold as_mut_example
  step*

/-- `as_mut` on a field: the payload is incremented. -/
theorem as_mut_incr_some (v : U32) (h : v.val + 1 ≤ U32.max) :
    as_mut_incr { count := some v } ⦃ c => ∃ w, c.count = some w ∧ w.val = v.val + 1 ⦄ := by
  unfold as_mut_incr
  step*

theorem as_mut_incr_none : as_mut_incr { count := none } ⦃ c => c.count = none ⦄ := by
  unfold as_mut_incr
  step*

end option_methods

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


/-! Proofs for the `Option::as_deref_mut` examples. -/

attribute [local step_simps] core.ops.deref.DerefMutBoxInst alloc.boxed.Box.deref_mut
  alloc.vec.Vec.deref_mut

/-- `as_deref_mut` through `DerefMut` for `Box`: the payload is incremented. -/
theorem as_deref_mut_box_some (v : U32) (h : v.val + 1 ≤ U32.max) :
    as_deref_mut_box (some v) ⦃ y => ∃ w, y = some w ∧ w.val = v.val + 1 ⦄ := by
  unfold as_deref_mut_box
  step*

theorem as_deref_mut_box_none : as_deref_mut_box none ⦃ y => y = none ⦄ := by
  unfold as_deref_mut_box
  step*

/-- `as_deref_mut` through `DerefMut` for `Vec`: the first element becomes `7`. -/
theorem as_deref_mut_vec_some (v : alloc.vec.Vec U32) (h : 0 < v.length) :
    as_deref_mut_vec (some v) ⦃ y => ∃ w, y = some w ∧ w.val = v.val.set 0 7#u32 ⦄ := by
  unfold as_deref_mut_vec
  step*
  · simp_all [alloc.vec.Vec.val]
  · simp_all [alloc.vec.Vec.val]

theorem as_deref_mut_vec_none : as_deref_mut_vec none ⦃ y => y = none ⦄ := by
  unfold as_deref_mut_vec
  step*

/-! Proofs for the `Option::get_or_insert_with` examples. -/

attribute [local step_simps]
  get_or_insert_with_example.closure.Insts.CoreOpsFunctionFnOnceTupleU32.call_once

/-- On `none`, the closure gives `5`; in both cases the option becomes `some 7`. -/
theorem get_or_insert_with_example_none :
    get_or_insert_with_example none ⦃ r x => r = 5#u32 ∧ x = some 7#u32 ⦄ := by
  unfold get_or_insert_with_example
  step*

theorem get_or_insert_with_example_some (v : U32) :
    get_or_insert_with_example (some v) ⦃ r x => r = v ∧ x = some 7#u32 ⦄ := by
  unfold get_or_insert_with_example
  step*

/-- On `some`, the closure, which panics, does not run. -/
theorem get_or_insert_with_some_some (v : U32) :
    get_or_insert_with_some (some v) ⦃ r x => r = v ∧ x = some v ⦄ := by
  unfold get_or_insert_with_some
  step*

/-! Proofs for the `Option::unwrap_or_default` example. -/

theorem unwrap_or_default_example_none : unwrap_or_default_example none ⦃ r => r = 0#u32 ⦄ := by
  unfold unwrap_or_default_example
  step*
  rfl

theorem unwrap_or_default_example_some (v : U32) :
    unwrap_or_default_example (some v) ⦃ r => r = v ⦄ := by
  unfold unwrap_or_default_example
  step*

/-! Proofs for the `Option::copied` example. -/

theorem copied_example_spec (x : Option U32) : copied_example x ⦃ y => y = x ⦄ := by
  unfold copied_example
  step*

/-! Proofs for the `Option::filter` example. -/

attribute [local step_simps]
  filter_even.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I32Bool.call_once

theorem filter_even_none : filter_even none ⦃ y => y = none ⦄ := by
  unfold filter_even
  step*

/-- `filter` keeps an even payload, and drops an odd one. -/
theorem filter_even_some (v : I32) :
    filter_even (some v) ⦃ y => y = if v.val.tmod 2 = 0 then some v else none ⦄ := by
  unfold filter_even
  step*

/-! Proofs for the `Option::and_then` example. -/

attribute [local step_simps]
  sq_then.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32.call_once

theorem sq_then_none : sq_then none ⦃ y => y = none ⦄ := by
  unfold sq_then
  step*

/-- `and_then` squares the payload, and gives `none` on overflow. -/
theorem sq_then_some (v : U32) :
    sq_then (some v) ⦃ y => match y with
      | some w => w.val = v.val * v.val
      | none => U32.max < v.val * v.val ⦄ := by
  unfold sq_then
  step*
  have := U32.checked_mul_bv_spec v v
  split <;> simp_all

/-! Proofs for the `Clone` examples. -/

theorem clone_scalar_some (v : U32) : clone_scalar (some v) ⦃ y => y = some v ⦄ := by
  unfold clone_scalar
  step*

theorem clone_scalar_none : clone_scalar none ⦃ y => y = none ⦄ := by
  unfold clone_scalar
  step*

attribute [local step_simps] core.clone.CloneTuple2.clone

theorem clone_pair_some (v : U32 × Bool) : clone_pair (some v) ⦃ y => y = some v ⦄ := by
  unfold clone_pair
  step*

theorem clone_pair_none : clone_pair none ⦃ y => y = none ⦄ := by
  unfold clone_pair
  step*

theorem clone_from_scalar_some_some (v w : U32) :
    clone_from_scalar (some v) (some w) ⦃ z => z = some w ⦄ := by
  unfold clone_from_scalar
  step*

theorem clone_from_scalar_some_none (v : U32) :
    clone_from_scalar (some v) none ⦃ z => z = none ⦄ := by
  unfold clone_from_scalar
  step*

theorem clone_from_scalar_none (y : Option U32) : clone_from_scalar none y ⦃ z => z = y ⦄ := by
  unfold clone_from_scalar
  cases y <;> step*

/-! Proofs for the `PartialEq` examples. -/

theorem eq_scalar_spec (x y : Option U32) : eq_scalar x y ⦃ b => b ↔ x = y ⦄ := by
  unfold eq_scalar
  step*

theorem ne_scalar_spec (x y : Option U32) : ne_scalar x y ⦃ b => b ↔ x ≠ y ⦄ := by
  unfold ne_scalar
  step*

attribute [local step_simps]
  filter_eq.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once

/-- `filter` with `==`: the payload is kept if it is the one of `w`. -/
theorem filter_eq_some (v : U32) (w : Option U32) :
    filter_eq (some v) w ⦃ y => y = if w = some v then some v else none ⦄ := by
  unfold filter_eq
  step*

theorem filter_eq_none (w : Option U32) : filter_eq none w ⦃ y => y = none ⦄ := by
  unfold filter_eq
  step*

end option_methods

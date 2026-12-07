module
public import Aeneas
public import RefOps.RefOps
public section

open Aeneas Aeneas.Std Result

/-! Proofs about the extracted `tests/src/ref-ops.rs`, using the specification theorems of the
models of the operators with operands taken by reference through `step`. -/

namespace ref_ops

theorem xor_assign_ref_spec (x y : U8) : xor_assign_ref x y ⦃ z => z = x ^^^ y ⦄ := by
  unfold xor_assign_ref
  step*

theorem add_assign_ref_spec (x y : U32) (h : x.val + y.val ≤ U32.max) :
    add_assign_ref x y ⦃ z => z.val = x.val + y.val ⦄ := by
  unfold add_assign_ref
  step*

theorem sub_assign_ref_spec (x y : I64) (h1 : I64.min ≤ x.val - y.val) (h2 : x.val - y.val ≤ I64.max) :
    sub_assign_ref x y ⦃ z => z.val = x.val - y.val ⦄ := by
  unfold sub_assign_ref
  step*

theorem mul_ref_ref_spec (x y : U16) (h : x.val * y.val ≤ U16.max) :
    mul_ref_ref x y ⦃ z => z.val = x.val * y.val ⦄ := by
  unfold mul_ref_ref
  step*

theorem div_val_ref_spec (x y : Usize) (h : y.val ≠ 0) :
    div_val_ref x y ⦃ z => z.val = x.val / y.val ⦄ := by
  unfold div_val_ref
  step*

theorem rem_ref_val_spec (x y : I32) (h : y.val ≠ 0) :
    rem_ref_val x y ⦃ z => z.val = Int.tmod x.val y.val ⦄ := by
  unfold rem_ref_val
  step*

theorem and_or_ref_spec (x y z : U64) : and_or_ref x y z ⦃ r => r = (x &&& y) ||| z ⦄ := by
  unfold and_or_ref
  step*

end ref_ops

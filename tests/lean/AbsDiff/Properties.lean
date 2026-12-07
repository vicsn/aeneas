module
public import Aeneas
public import AbsDiff.AbsDiff
public section

open Aeneas Aeneas.Std Result

/-! Proofs about the extracted `tests/src/abs-diff.rs`. `abs_diff` can't fail: its models are pure
functions, and the generated code returns `ok (core.num.U32.abs_diff x y)`. `step` uses the
specification theorems when `abs_diff` is called in the middle of a function; at the end of a
function, `simp` rewrites with them (they are `@[simp]`). -/

namespace abs_diff

/-- The first example of the documentation of `u32::abs_diff`: `100.abs_diff(80) = 20`. -/
theorem abs_diff_u32_doc : abs_diff_u32 100#u32 80#u32 ⦃ z => z.val = 20 ⦄ := by
  unfold abs_diff_u32
  step*
  simp

theorem abs_diff_u32_spec (x y : U32) :
    abs_diff_u32 x y ⦃ z => z.val = if x.val < y.val then y.val - x.val else x.val - y.val ⦄ := by
  unfold abs_diff_u32
  step*
  simp

/-- An example of the documentation of `i32::abs_diff`: `(-100).abs_diff(80) = 180`. -/
theorem abs_diff_i32_doc : abs_diff_i32 (-100)#i32 80#i32 ⦃ z => z.val = 180 ⦄ := by
  unfold abs_diff_i32
  step*
  simp

theorem abs_diff_i32_spec (x y : I32) :
    abs_diff_i32 x y ⦃ z =>
      z.val = (if x.val < y.val then y.val - x.val else x.val - y.val).toNat ⦄ := by
  unfold abs_diff_i32
  step*
  simp

theorem abs_diff_u8_spec (x y : U8) :
    abs_diff_u8 x y ⦃ z => z.val = if x.val < y.val then y.val - x.val else x.val - y.val ⦄ := by
  unfold abs_diff_u8
  step*
  simp

theorem abs_diff_i8_spec (x y : I8) :
    abs_diff_i8 x y ⦃ z =>
      z.val = (if x.val < y.val then y.val - x.val else x.val - y.val).toNat ⦄ := by
  unfold abs_diff_i8
  step*
  simp

theorem abs_diff_usize_spec (x y : Usize) :
    abs_diff_usize x y ⦃ z => z.val = if x.val < y.val then y.val - x.val else x.val - y.val ⦄ := by
  unfold abs_diff_usize
  step*
  simp

theorem abs_diff_i64_spec (x y : I64) :
    abs_diff_i64 x y ⦃ z =>
      z.val = (if x.val < y.val then y.val - x.val else x.val - y.val).toNat ⦄ := by
  unfold abs_diff_i64
  step*
  simp

end abs_diff

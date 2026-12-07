module
public import Aeneas
public import VecMethods.VecMethods
public section

open Aeneas Aeneas.Std Result

/-! Proofs for `Vec::is_empty` examples. -/

namespace vec_methods

/-- A new vector is empty… -/
theorem new_is_empty_spec : new_is_empty ⦃ b => b = true ⦄ := by
  unfold new_is_empty
  step*

/-- …and is not empty after a `push`. -/
theorem pushed_is_empty_spec : pushed_is_empty ⦃ b => b = false ⦄ := by
  unfold pushed_is_empty
  step*

/-- `is_empty` guarding an index: its spec gives the bound needed to index the vector. -/
theorem first_or_spec (v : alloc.vec.Vec Std.U32) (d : Std.U32) :
    first_or v d ⦃ x => x = if v.length = 0 then d else v.val[0]! ⦄ := by
  unfold first_or
  step*
  grind

/-! Proofs for `Vec::truncate` examples. -/

/-- `truncate` keeps the first `len` elements of any vector. -/
theorem truncate_vec_spec (v : alloc.vec.Vec Std.I32) (len : Std.Usize) :
    truncate_vec v len ⦃ v' => v'.val = v.val.take len.val ⦄ := by
  unfold truncate_vec
  step*

/-- Truncating `[1, 2, 3]` keeps its first `len` elements. -/
theorem truncate_three_spec (len : Std.Usize) :
    truncate_three len ⦃ v => v.val = [1#i32, 2#i32, 3#i32].take len.val ⦄ := by
  unfold truncate_three
  step*

end vec_methods

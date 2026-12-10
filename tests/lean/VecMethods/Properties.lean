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

/-! Proofs for `Vec::split_off` examples. -/

/-- `['a', 'b', 'c']` split at `1`: `['a']` stays, `['b', 'c']` is returned. -/
theorem split_off_example_spec :
    split_off_example ⦃ vec vec2 => vec.val = ['a'] ∧ vec2.val = ['b', 'c'] ⦄ := by
  unfold split_off_example
  step*
  simp_all

/-- `split_off` returns the elements from `at` on, and the vector keeps the others. -/
theorem split_off_at_spec (v : alloc.vec.Vec Std.U32) (at' : Std.Usize) (h : at'.val ≤ v.length) :
    split_off_at v at' ⦃ w v' => w.val = v.val.drop at'.val ∧ v'.val = v.val.take at'.val ⦄ := by
  unfold split_off_at
  step*

/-! Proofs for `Default for Vec` examples. -/

/-- `Vec::default` is the empty vector… -/
theorem default_vec_spec : default_vec ⦃ v => v.val = [] ⦄ := by
  unfold default_vec
  step*

/-- …also through a generic function… -/
theorem default_generic_vec_spec : default_generic_vec ⦃ v => v.val = [] ⦄ := by
  unfold default_generic_vec default_generic
  step*

/-- …and through `derive(Default)`. -/
theorem default_buffer_spec : default_buffer ⦃ b => b.data.val = [] ∧ b.count = 0#u32 ⦄ := by
  unfold default_buffer Buffer.Insts.CoreDefaultDefault.default
  step*
  simp_all
  rfl

/-! Proofs for `Vec::resize` examples. -/

/-- Growing `[1]` to 3 with `2` gives `[1, 2, 2]`. -/
theorem resize_grow_example_spec : resize_grow_example ⦃ v => v.val = [1#u32, 2#u32, 2#u32] ⦄ := by
  unfold resize_grow_example
  step*
  simp_all

/-- Shrinking `[1, 2, 3]` to 2 gives `[1, 2]`. -/
theorem resize_shrink_example_spec : resize_shrink_example ⦃ v => v.val = [1#u32, 2#u32] ⦄ := by
  unfold resize_shrink_example
  step*
  simp_all

/-- `put_zeros` appends `count` zeros. -/
theorem put_zeros_spec (v : alloc.vec.Vec Std.U8) (count : Std.Usize)
    (h : v.length + count.val ≤ Std.Usize.max) :
    put_zeros v count ⦃ v' => v'.val = v.val ++ List.replicate count.val 0#u8 ⦄ := by
  unfold put_zeros
  step*
  simp_all

/-- `shrink_to` keeps a prefix. -/
theorem shrink_to_spec (v : alloc.vec.Vec Std.U8) (len : Std.Usize) (h : len.val ≤ v.length) :
    shrink_to v len ⦃ v' => v'.val = v.val.take len.val ⦄ := by
  unfold shrink_to
  step*
  simp_all

end vec_methods

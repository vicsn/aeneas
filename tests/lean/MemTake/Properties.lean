module
public import Aeneas
public import MemTake.MemTake
public section

open Aeneas Aeneas.Std Result

namespace mem_take

/-! Proofs for `mem::take` examples. -/

/-- Taking `[1, 2]` returns it and leaves an empty vector. -/
theorem take_two_spec :
    take_two ⦃ old_v v => old_v.val = [1#i32, 2#i32] ∧ v.val = [] ⦄ := by
  unfold take_two
  step* +inferPost

/-- `get_and_reset` returns the buffer and leaves it empty. -/
@[step]
theorem get_and_reset_spec {T : Type} (b : Buffer T) :
    b.get_and_reset ⦃ old b' => old = b.buf ∧ b'.buf.val = [] ⦄ := by
  unfold Buffer.get_and_reset
  step* +inferPost

/-- The example of `get_and_reset`. -/
theorem get_and_reset_example_spec :
    get_and_reset_example ⦃ old buffer => old.val = [0#i32, 1#i32] ∧ buffer.buf.val = [] ⦄ := by
  unfold get_and_reset_example
  step* +inferPost

/-- Taking a scalar leaves `0`. -/
theorem take_u32_spec (x : Std.U32) :
    take_u32 x ⦃ old x' => old = x ∧ x' = 0#u32 ⦄ := by
  unfold take_u32 core.mem.take
  simp
  rfl

end mem_take

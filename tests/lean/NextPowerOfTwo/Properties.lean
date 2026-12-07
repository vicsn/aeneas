module
public import Aeneas
public import NextPowerOfTwo.NextPowerOfTwo
public section

open Aeneas Aeneas.Std Result

/-! Proofs about the extracted `tests/src/next-power-of-two.rs`, using the specification theorems
of the models of `next_power_of_two` and `checked_next_power_of_two` through `step`. The simproc
`reduceNextPowerOfTwo` evaluates `Nat.nextPowerOfTwo` on literals. -/

namespace next_power_of_two

/-- The examples of the documentation of `u8::next_power_of_two`. -/
theorem npot_u8_doc_2 : npot_u8 2#u8 ⦃ z => z.val = 2 ⦄ := by
  unfold npot_u8
  step*
  simp_all

theorem npot_u8_doc_3 : npot_u8 3#u8 ⦃ z => z.val = 4 ⦄ := by
  unfold npot_u8
  step*
  simp_all

theorem npot_u8_doc_0 : npot_u8 0#u8 ⦃ z => z.val = 1 ⦄ := by
  unfold npot_u8
  step*
  simp_all

theorem npot_u8_spec (x : U8) (h : x.val ≤ 128) :
    npot_u8 x ⦃ z => z.val = x.val.nextPowerOfTwo ⦄ := by
  unfold npot_u8
  step*

theorem npot_usize_spec (x : Usize) (h : x.val ≤ 2 ^ 31) :
    npot_usize x ⦃ z => z.val = x.val.nextPowerOfTwo ⦄ := by
  unfold npot_usize
  step*

theorem npot_u32_doc : npot_u32 1000#u32 ⦃ z => z.val = 1024 ⦄ := by
  unfold npot_u32
  step*
  simp_all

theorem checked_npot_u8_spec (x : U8) :
    checked_npot_u8 x ⦃ r => match r with
      | some z => z.val = x.val.nextPowerOfTwo
      | none => U8.max < x.val.nextPowerOfTwo ⦄ := by
  unfold checked_npot_u8
  step*
  exact core.num.U8.checked_next_power_of_two.spec x

theorem checked_npot_u64_spec (x : U64) :
    checked_npot_u64 x ⦃ r => match r with
      | some z => z.val = x.val.nextPowerOfTwo
      | none => U64.max < x.val.nextPowerOfTwo ⦄ := by
  unfold checked_npot_u64
  step*
  exact core.num.U64.checked_next_power_of_two.spec x

end next_power_of_two

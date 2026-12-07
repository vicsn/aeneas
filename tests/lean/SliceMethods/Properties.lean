module
public import Aeneas
public import SliceMethods.SliceMethods
public section

open Aeneas Aeneas.Std Result

namespace slice_methods

/-! Proofs for `slice::first` examples. -/

/-- `first` is the head of the slice. -/
theorem first_of_spec (s : Slice Std.I32) : first_of s ⦃ o => o = s.val.head? ⦄ := by
  unfold first_of
  step*

/-- `first` guarding a slice: the first element, or `d` for an empty slice. -/
theorem first_or_spec (s : Slice Std.U32) (d : Std.U32) :
    first_or s d ⦃ x => x = s.val.headD d ⦄ := by
  unfold first_or
  step*
  · simp_all
  · simp_all

/-! Proofs for `slice::split_first` examples. -/

/-- `split_first` is the head of the slice and the length of its tail. -/
theorem split_first_parts_spec (s : Slice Std.I32) :
    split_first_parts s ⦃ r => match r with
      | none => s.val = []
      | some (x, n) => s.val.head? = some x ∧ n.val = s.length - 1 ⦄ := by
  unfold split_first_parts
  step*
  obtain ⟨x, tl⟩ := p
  obtain ⟨hs, hl⟩ := o_post1 x tl ‹_›
  step*
  simp_all

/-- The first element plus the length of the rest. -/
theorem split_first_sum_spec (s : Slice Std.U64) (h : ∀ x ∈ s.val, x.val + s.length ≤ U64.max) :
    split_first_sum s ⦃ r => r.val = match s.val with
      | [] => 0
      | x :: _ => x.val + (s.length - 1) ⦄ := by
  unfold split_first_sum
  step*
  obtain ⟨x, tl⟩ := p
  obtain ⟨hs, hl⟩ := o_post1 x tl ‹_›
  have hx := h x (by simp [hs])
  step*
  simp_all

/-! Proofs for `slice::split_last` examples. -/

/-- `split_last` is the last element of the slice and the length of the rest. -/
theorem split_last_parts_spec (s : Slice Std.I32) :
    split_last_parts s ⦃ r => match r with
      | none => s.val = []
      | some (x, n) => s.val.getLast? = some x ∧ n.val = s.length - 1 ⦄ := by
  unfold split_last_parts
  step*
  obtain ⟨x, init⟩ := p
  obtain ⟨hs, hl⟩ := o_post1 x init ‹_›
  step*
  simp_all

end slice_methods

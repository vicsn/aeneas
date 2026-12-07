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

end slice_methods

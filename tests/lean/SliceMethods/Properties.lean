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

/-! Proofs for `slice::copy_within` examples. -/

/-- `copy_within` writes the elements `start..end` from `dest` on. -/
theorem copy_within_range_spec (s : Slice Std.U8) (start «end» dest : Std.Usize)
    (h0 : start.val ≤ «end».val) (h1 : «end».val ≤ s.length)
    (h2 : dest.val + («end».val - start.val) ≤ s.length) :
    copy_within_range s start «end» dest ⦃ s' =>
      s'.val = s.val.setSlice! dest.val ((s.val.drop start.val).take («end».val - start.val)) ⦄ := by
  unfold copy_within_range
  step*

/-- Moving the bytes after a 4-byte header to the front, then truncating, keeps these bytes. -/
theorem strip_header_spec (v : alloc.vec.Vec Std.U8) (n : Std.Usize) (h : 4 + n.val ≤ v.length) :
    strip_header v n ⦃ v' => v'.val = (v.val.drop 4).take n.val ⦄ := by
  unfold strip_header
  step*
  · simp_all
    scalar_tac
  · have hn : n.val ≤ v.val.length - 4 := by scalar_tac
    have hm : min n.val v.val.length = n.val := by scalar_tac
    simp_all [List.setSlice!]

end slice_methods

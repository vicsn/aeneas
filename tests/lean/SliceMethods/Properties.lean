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

/-! Proofs for `slice::binary_search_by` examples. -/

/-- `binary_search_by` with `|probe| probe.cmp(&seek)` on a strictly sorted slice: `Ok i` iff
    `s[i] = seek`, and `Err i` is the index where `seek` can be inserted. -/
theorem search_by_spec (s : Slice Std.U32) (seek : Std.U32)
    (hsorted : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j → s.val[i].val < s.val[j].val) :
    search_by s seek ⦃ r => match r with
      | .Ok i => ∃ (h : i.val < s.length), s.val[i.val] = seek
      | .Err i => i.val ≤ s.length ∧
        (∀ k (hk : k < s.length), k < i.val → s.val[k].val < seek.val) ∧
        (∀ k (hk : k < s.length), i.val ≤ k → seek.val < s.val[k].val) ⦄ := by
  unfold search_by
  apply WP.spec_mono (core.slice.Slice.binary_search_by.spec _ s seek (fun y => compare y.val seek.val)
    (by simp [search_by.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Ordering.call_mut, lift])
    (by
      intro i j hi hj hij
      have := hsorted i j hi hj hij
      simp only [Nat.compare_eq_gt, Nat.compare_eq_lt]
      constructor
      · intro h; scalar_tac
      · intro h; scalar_tac))
  rintro (i | i) h
  · obtain ⟨hi, h⟩ := h
    simp only [Nat.compare_eq_eq] at h
    exact ⟨hi, UScalar.eq_of_val_eq h⟩
  · simpa [Nat.compare_eq_gt, Nat.compare_eq_lt] using h

/-! Proofs for `slice::binary_search` examples. -/

/-- `binary_search` on a strictly sorted slice: `Ok i` iff `s[i] = x`. -/
theorem search_spec (s : Slice Std.U32) (x : Std.U32)
    (hsorted : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
      core.cmp.impls.OrdU32.cmp s.val[i] s.val[j] = .lt) :
    search s x ⦃ r => match r with
      | .Ok i => ∃ (h : i.val < s.length), s.val[i.val] = x
      | .Err i => i.val ≤ s.length ∧ x ∉ s.val ⦄ := by
  have hcmp : ∀ a b, core.cmp.OrdU32.cmp a b = ok (core.cmp.impls.OrdU32.cmp a b) :=
    fun _ _ => rfl
  unfold search
  step*
  split
  · simp_all
  · simp_all

/-- The digest at the position `pos` of the sorted `positions`, if any. -/
theorem digest_at_spec (positions : Slice Std.U64) (pos : Std.U64) (digests : Slice Std.U32)
    (hlen : positions.length ≤ digests.length)
    (hsorted : ∀ i j (hi : i < positions.length) (hj : j < positions.length), i < j →
      core.cmp.impls.OrdU64.cmp positions.val[i] positions.val[j] = .lt) :
    digest_at positions pos digests ⦃ o => match o with
      | none => pos ∉ positions.val
      | some d => ∃ i, ∃ (hi : i < positions.length) (hd : i < digests.length),
        positions.val[i] = pos ∧ d = digests.val[i] ⦄ := by
  have hcmp : ∀ a b, core.cmp.OrdU64.cmp a b = ok (core.cmp.impls.OrdU64.cmp a b) :=
    fun _ _ => rfl
  unfold digest_at
  step*

/-! Proofs for `slice::partition_point` examples. -/

/-- On a sorted slice, `partition_point` counts the elements below `x`. -/
theorem count_below_spec (s : Slice Std.U32) (x : Std.U32)
    (hsorted : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
      s.val[i].val ≤ s.val[j].val) :
    count_below s x ⦃ n => n.val = (s.val.takeWhile (fun y => decide (y < x))).length ⦄ := by
  have hf : ∀ y ∈ s.val,
      count_below.closure.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool.call_mut x y =
        ok (decide (y < x), x) := by
    simp [count_below.closure.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool.call_mut]
  have hpart : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
      decide (s.val[j] < x) = true → decide (s.val[i] < x) = true := by
    intro i j hi hj hij h
    have := hsorted i j hi hj hij
    simp only [decide_eq_true_eq] at h ⊢
    scalar_tac
  unfold count_below
  step*

end slice_methods

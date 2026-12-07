module
public import Aeneas
public import RangeContains.RangeContains
public section

open Aeneas Aeneas.Std Result

/-! Proofs about the extracted `tests/src/range-contains.rs`, using the specification theorems of
the models of `contains` and of the `RangeBounds` implementations through `step`. -/

namespace range_contains

theorem range_contains_spec (r : core.ops.range.Range U64) (x : U64) :
    range_contains r x ⦃ b => b = decide (r.start.val ≤ x.val ∧ x.val < r.«end».val) ⦄ := by
  unfold range_contains
  step*

/-- An example of the documentation of `Range::contains`: `!(3..5).contains(&5)`. -/
theorem range_contains_doc : range_contains ⟨3#u64, 5#u64⟩ 5#u64 ⦃ b => b = false ⦄ := by
  unfold range_contains
  step*

theorem in_range_spec (i a b : Usize) :
    in_range i a b ⦃ r => r = decide (a.val ≤ i.val ∧ i.val < b.val) ⦄ := by
  unfold in_range
  step*

theorem range_inclusive_contains_spec (x : I32) :
    range_inclusive_contains x ⦃ b => b = decide (3 ≤ x.val ∧ x.val ≤ 5) ⦄ := by
  unfold range_inclusive_contains
  step*
  simp_all

theorem range_inclusive_contains_gen_spec (r : core.ops.range.RangeInclusive U8) (x : U8)
    (h : r.exhausted = false) :
    range_inclusive_contains_gen r x ⦃ b => b = decide (r.start.val ≤ x.val ∧ x.val ≤ r.«end».val) ⦄ := by
  unfold range_inclusive_contains_gen
  step*

theorem range_from_contains_spec (r : core.ops.range.RangeFrom U32) (x : U32) :
    range_from_contains r x ⦃ b => b = decide (r.start.val ≤ x.val) ⦄ := by
  unfold range_from_contains
  step*

theorem range_to_contains_spec (r : core.ops.range.RangeTo I32) (x : I32) :
    range_to_contains r x ⦃ b => b = decide (x.val < r.«end».val) ⦄ := by
  unfold range_to_contains
  step*

theorem bound_code_unbounded : bound_code .Unbounded ⦃ z => z.val = 0 ⦄ := by
  unfold bound_code
  step*

theorem range_start_spec (r : core.ops.range.Range U32) (h : r.start.val + 1 ≤ U32.max) :
    range_start r ⦃ z => z.val = r.start.val + 1 ⦄ := by
  unfold range_start bound_code
  step*

theorem range_end_spec (r : core.ops.range.Range U32) (h : r.«end».val + 100 ≤ U32.max) :
    range_end r ⦃ z => z.val = r.«end».val + 100 ⦄ := by
  unfold range_end bound_code
  step*

theorem range_to_start_spec (r : core.ops.range.RangeTo U32) :
    range_to_start r ⦃ z => z.val = 0 ⦄ := by
  unfold range_to_start bound_code
  step*

theorem range_from_end_spec (r : core.ops.range.RangeFrom U32) :
    range_from_end r ⦃ z => z.val = 0 ⦄ := by
  unfold range_from_end bound_code
  step*

theorem range_full_end_spec (r : core.ops.range.RangeFull) :
    range_full_end r ⦃ z => z.val = 0 ⦄ := by
  unfold range_full_end bound_code
  step*

theorem range_inclusive_end_spec (r : core.ops.range.RangeInclusive U32)
    (h : r.exhausted = false) (h1 : r.«end».val + 1 ≤ U32.max) :
    range_inclusive_end r ⦃ z => z.val = r.«end».val + 1 ⦄ := by
  unfold range_inclusive_end bound_code
  step*

theorem start_code_range_spec (r : core.ops.range.Range U32) (h : r.start.val + 1 ≤ U32.max) :
    start_code (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds U32) r
    ⦃ z => z.val = r.start.val + 1 ⦄ := by
  unfold start_code bound_code
  step*

theorem cloned_end_spec (r : core.ops.range.Range U32) :
    cloned_end r ⦃ b => b = .Excluded r.«end» ⦄ := by
  unfold cloned_end
  step*

end range_contains

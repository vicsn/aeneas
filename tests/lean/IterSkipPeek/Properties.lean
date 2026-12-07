module
public import Aeneas
public import IterSkipPeek.IterSkipPeek
public section

open Aeneas Aeneas.Std Result

/-! Proofs about the extracted `tests/src/iter-skip-peek.rs`, using the specification theorems of
the models of `zip`, `Skip`, `Peekable` and `ExactSizeIterator::len` through `step`. -/

namespace iter_skip_peek

theorem zip_first_spec (xs ys : Slice U8) :
    zip_first xs ys ⦃ r => r = (xs.val[0]?).bind (fun x => (ys.val[0]?).map (x, ·)) ⦄ := by
  unfold zip_first
  step*
  · obtain ⟨itf, its⟩ := it
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter_eq,
      Result.ok.injEq] at it_post it_post1
    subst it_post it_post1
    simp_all
    cases h : xs.val[0]?
    · rfl
    · simp_all
  · obtain ⟨itf, its⟩ := it
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter_eq,
      Result.ok.injEq] at it_post it_post1
    subst it_post it_post1
    simp_all

theorem skip_first_spec (xs : Slice U8) (m : Usize) :
    skip_first xs m ⦃ r => r = xs.val[m.val]? ⦄ := by
  unfold skip_first
  step*

theorem peekable_next_spec (xs : Slice U8) (h : 0 < xs.length) :
    peekable_next xs ⦃ r => r = xs.val[0] ⦄ := by
  unfold peekable_next
  step*
  · simp_all
  · simp_all

theorem first_or_zero_spec (xs : Slice U8) :
    first_or_zero xs ⦃ r => r = (xs.val[0]?).getD 0#u8 ⦄ := by
  unfold first_or_zero
  step*
  · simp_all
  · simp_all
    rw [← o_post.1]
    rfl

theorem lens_spec (xs : Slice U8) :
    lens xs ⦃ r => r.1.val = xs.length ∧ r.2.val = xs.length - 1 ⦄ := by
  unfold lens
  step*
  simp_all
  agrind

end iter_skip_peek

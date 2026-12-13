/- Sorting slices -/
module
public import Aeneas.Std.Slice
public import Aeneas.Std.Core.Cmp
public import Aeneas.Std.Scalar.EqOrd
public import Mathlib.Order.Defs.LinearOrder
import Aeneas.Std.Scalar.Notations
public section

namespace Aeneas.Std

open Result WP

/-! # `slice::sort_unstable`

Rust's `sort_unstable` (`sort::unstable::sort(self, &mut T::lt)`) compares the elements with
`PartialOrd::lt`. It sorts the slice if `lt` is a strict weak order on its elements; the order of
equal elements is unspecified. Otherwise the result is an unspecified permutation, or a panic.

The model fails unless `lt` returns on all pairs of elements of the slice and is a strict weak order
on them. Then it returns a sorted permutation of the slice chosen with `Classical.choose`, which
does not reveal which one of the sorted permutations it is when equal elements differ: when
equal elements are equal (for instance for a key which is injective on the slice), there is only
one sorted permutation (`sort_unstable.spec_injective`). Rust does not compare the elements of a
slice of length at most 1; the model still requires `lt` to return on them, which only makes it
fail in more cases.
-/

/-- `lt` returns on all pairs of elements of `l`, and is a strict weak order on them: it is
    asymmetric, and "not greater than" (`lt b a = ok false`) is transitive. -/
def core.slice.Slice.sort_unstable.Lawful {T : Type _} (lt : T → T → Result Bool) (l : List T) :
    Prop :=
  (∀ a ∈ l, ∀ b ∈ l, ∃ r, lt a b = ok r) ∧
  (∀ a ∈ l, ∀ b ∈ l, ¬ (lt a b = ok true ∧ lt b a = ok true)) ∧
  (∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, lt b a = ok false → lt c b = ok false → lt c a = ok false)

/-- `l` is sorted for `lt`: no element is less than an element before it. -/
def core.slice.Slice.sort_unstable.Sorted {T : Type _} (lt : T → T → Result Bool) (l : List T) :
    Prop :=
  l.Pairwise (fun a b => lt b a = ok false)

/-- A list has a sorted permutation for a strict weak order on its elements. -/
theorem core.slice.Slice.sort_unstable.exists_sorted {T : Type _} (lt : T → T → Result Bool)
    (l : List T) (h : Lawful lt l) : ∃ l' : List T, l'.Perm l ∧ Sorted lt l' := by
  classical
  obtain ⟨hret, hasym, htrans⟩ := h
  let le : {a // a ∈ l} → {a // a ∈ l} → Bool := fun a b => decide (lt b.1 a.1 = ok false)
  have trans : ∀ a b c, le a b → le b c → le a c := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at *
    exact htrans a.1 a.2 b.1 b.2 c.1 c.2 hab hbc
  have total : ∀ a b, (le a b || le b a) := by
    intro a b
    obtain ⟨r1, h1⟩ := hret a.1 a.2 b.1 b.2
    obtain ⟨r2, h2⟩ := hret b.1 b.2 a.1 a.2
    have := hasym a.1 a.2 b.1 b.2
    simp only [le, Bool.or_eq_true, decide_eq_true_eq, h1, h2, Result.ok.injEq] at *
    cases r1 <;> cases r2 <;> simp_all
  refine ⟨(l.attach.mergeSort le).map Subtype.val, ?_, ?_⟩
  · have := (List.mergeSort_perm l.attach le).map Subtype.val
    simpa using this
  · have := List.pairwise_mergeSort trans total l.attach
    simp only [Sorted, List.pairwise_map]
    exact this.imp (fun h => by simpa [le] using h)

/-- Model of `slice::sort_unstable`
    (<https://doc.rust-lang.org/std/primitive.slice.html#method.sort_unstable>): a sorted
    permutation of the slice, if `PartialOrd::lt` is a strict weak order on its elements; a
    failure otherwise. -/
@[rust_fun "core::slice::{[@T]}::sort_unstable"]
noncomputable def core.slice.Slice.sort_unstable {T : Type _} (OrdInst : core.cmp.Ord T)
    (s : Slice T) : Result (Slice T) :=
  open Classical in
  if h : core.slice.Slice.sort_unstable.Lawful OrdInst.partialOrdInst.lt s.val then
    let l := Classical.choose (core.slice.Slice.sort_unstable.exists_sorted _ _ h)
    have hl := Classical.choose_spec (core.slice.Slice.sort_unstable.exists_sorted _ _ h)
    ok (Slice.from l (by rw [hl.1.length_eq]; scalar_tac))
  else fail .panic

/-- `sort_unstable` for an `lt` which is a strict weak order on the elements of the slice: a sorted
    permutation of the slice. -/
theorem core.slice.Slice.sort_unstable.spec_lawful {T : Type _} (OrdInst : core.cmp.Ord T)
    (s : Slice T) (h : Lawful OrdInst.partialOrdInst.lt s.val) :
    core.slice.Slice.sort_unstable OrdInst s
    ⦃ s' => s'.val.Perm s.val ∧ Sorted OrdInst.partialOrdInst.lt s'.val ⦄ := by
  unfold core.slice.Slice.sort_unstable
  simp only [h, ↓reduceDIte, spec_ok, Slice.from_val]
  exact Classical.choose_spec (exists_sorted _ _ h)

/-- `sort_unstable` for an `lt` which compares a key into a linear order: a permutation of the
    slice, sorted by the key. -/
@[step]
theorem core.slice.Slice.sort_unstable.spec {T : Type _} {α : Type _} [LinearOrder α]
    (OrdInst : core.cmp.Ord T) (key : T → α) (s : Slice T)
    (hlt : ∀ a ∈ s.val, ∀ b ∈ s.val,
      OrdInst.partialOrdInst.lt a b = ok (decide (key a < key b))) :
    core.slice.Slice.sort_unstable OrdInst s
    ⦃ s' => s'.val.Perm s.val ∧ s'.val.Pairwise (fun a b => key a ≤ key b) ⦄ := by
  have hlaw : Lawful OrdInst.partialOrdInst.lt s.val := by
    refine ⟨fun a ha b hb => ⟨_, hlt a ha b hb⟩, fun a ha b hb => ?_,
      fun a ha b hb c hc hab hbc => ?_⟩
    · simp only [hlt a ha b hb, hlt b hb a ha, Result.ok.injEq, decide_eq_true_eq]
      intro ⟨h1, h2⟩
      exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · simp only [hlt _ hb _ ha, hlt _ hc _ hb, hlt _ hc _ ha, Result.ok.injEq,
        decide_eq_false_iff_not, not_lt] at *
      exact le_trans hab hbc
  apply spec_mono (spec_lawful OrdInst s hlaw)
  intro s' ⟨hperm, hsorted⟩
  refine ⟨hperm, ?_⟩
  apply List.Pairwise.imp_of_mem _ hsorted
  intro a b ha hb hab
  have ha' := hperm.subset ha
  have hb' := hperm.subset hb
  simp only [hlt _ hb' _ ha', Result.ok.injEq, decide_eq_false_iff_not, not_lt] at hab
  exact hab

/-- `sort_unstable` for an `lt` which compares a key into a linear order, injective on the elements
    of the slice (for instance, the elements are distinct and the key is the identity): the result
    is unique, and it is the result of `List.mergeSort`. -/
theorem core.slice.Slice.sort_unstable.spec_injective {T : Type _} {α : Type _} [LinearOrder α]
    (OrdInst : core.cmp.Ord T) (key : T → α) (s : Slice T)
    (hlt : ∀ a ∈ s.val, ∀ b ∈ s.val,
      OrdInst.partialOrdInst.lt a b = ok (decide (key a < key b)))
    (hinj : ∀ a ∈ s.val, ∀ b ∈ s.val, key a = key b → a = b) :
    core.slice.Slice.sort_unstable OrdInst s
    ⦃ s' => s'.val = s.val.mergeSort (fun a b => decide (key a ≤ key b)) ⦄ := by
  apply spec_mono (spec OrdInst key s hlt)
  intro s' ⟨hperm, hsorted⟩
  have hms := List.mergeSort_perm s.val (fun a b => decide (key a ≤ key b))
  apply List.Perm.eq_of_pairwise (le := fun a b => key a ≤ key b)
  · intro a b ha hb hab hba
    exact hinj a (hperm.subset ha) b (hms.subset hb) (le_antisymm hab hba)
  · exact hsorted
  · have := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) s.val
    exact this.imp (fun h => by simpa using h)
  · exact hperm.trans hms.symm

/-- The default `PartialOrd::lt` through `partial_cmp`, for a `partial_cmp` which calls a `cmp`
    comparing a key: `lt` compares the key. This is the case of the `PartialOrd` implementations
    which call `Ord::cmp`, as `partial_cmp(self, other) { Some(self.cmp(other)) }`. -/
theorem core.cmp.PartialOrd.lt.trait_default_of_cmp {T : Type _} {α : Type _} [LinearOrder α]
    (OrdInst : core.cmp.Ord T) (key : T → α) (a b : T)
    (hpc : OrdInst.partialOrdInst.partial_cmp a b = (do
      let o ← OrdInst.cmp a b
      ok (some o)))
    (hcmp : OrdInst.cmp a b = ok (compare (key a) (key b))) :
    core.cmp.PartialOrd.lt.trait_default OrdInst.partialOrdInst a b =
      ok (decide (key a < key b)) := by
  simp [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default,
    core.cmp.PartialOrd.lt_body, hpc, hcmp]
  exact compare_lt_iff_lt

/-- `sort_unstable` for an `Ord` whose `lt` is the default method through `partial_cmp`, whose
    `partial_cmp` calls `cmp`, and whose `cmp` compares a key into a linear order. -/
theorem core.slice.Slice.sort_unstable.spec_of_cmp {T : Type _} {α : Type _} [LinearOrder α]
    (OrdInst : core.cmp.Ord T) (key : T → α) (s : Slice T)
    (hlt : OrdInst.partialOrdInst.lt = core.cmp.PartialOrd.lt.trait_default OrdInst.partialOrdInst)
    (hpc : ∀ a b, OrdInst.partialOrdInst.partial_cmp a b = (do
      let o ← OrdInst.cmp a b
      ok (some o)))
    (hcmp : ∀ a ∈ s.val, ∀ b ∈ s.val, OrdInst.cmp a b = ok (compare (key a) (key b))) :
    core.slice.Slice.sort_unstable OrdInst s
    ⦃ s' => s'.val.Perm s.val ∧ s'.val.Pairwise (fun a b => key a ≤ key b) ⦄ :=
  spec OrdInst key s (fun a ha b hb => by
    rw [hlt]
    exact core.cmp.PartialOrd.lt.trait_default_of_cmp OrdInst key a b (hpc a b) (hcmp a ha b hb))

/-! ## Examples -/

/-- Sorting `[3, 1, 2]` gives `[1, 2, 3]`. -/
example (s : Slice U32) (hs : s.val = [3#u32, 1#u32, 2#u32]) :
    core.slice.Slice.sort_unstable core.cmp.OrdU32 s ⦃ s' => s'.val = [1#u32, 2#u32, 3#u32] ⦄ := by
  apply spec_mono (core.slice.Slice.sort_unstable.spec core.cmp.OrdU32 (fun x : U32 => x.val) s
    (fun a _ b _ => by simp [core.cmp.impls.PartialOrdU32.lt]))
  intro s' ⟨hperm, hsorted⟩
  rw [hs] at hperm
  apply List.Perm.eq_of_pairwise (le := fun a b : U32 => a.val ≤ b.val) _ hsorted (by decide)
    (hperm.trans (by decide))
  intro a b _ _ hab hba
  exact UScalar.eq_of_val_eq (by omega)

end Aeneas.Std

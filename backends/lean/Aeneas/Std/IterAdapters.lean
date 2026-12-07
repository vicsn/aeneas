module
public import Aeneas.Std.Core.Iter
public import Aeneas.Std.SliceIter
public section

@[expose] section

namespace Aeneas.Std

open Result WP

/-! # More iterator models

`core::iter::zip`, the `Skip` and `Peekable` adapters, and `ExactSizeIterator::len` on slice
iterators. -/

/-! ## `core::iter::zip` -/

/-- Model of `core::iter::zip` (<https://doc.rust-lang.org/std/iter/fn.zip.html>):
    `ZipImpl::new(a.into_iter(), b.into_iter())`. -/
@[rust_fun "core::iter::adapters::zip::zip"]
def core.iter.adapters.zip.zip {A B ItemA IntoIterA ItemB IntoIterB : Type _}
    (intoIterAInst : core.iter.traits.collect.IntoIterator A ItemA IntoIterA)
    (intoIterBInst : core.iter.traits.collect.IntoIterator B ItemB IntoIterB)
    (a : A) (b : B) : Result (core.iter.adapters.zip.Zip IntoIterA IntoIterB) := do
  let a ← intoIterAInst.into_iter a
  let b ← intoIterBInst.into_iter b
  ok ⟨a, b⟩

/-- `zip` calls `into_iter` on both arguments. -/
@[step]
theorem core.iter.adapters.zip.zip.spec {A B ItemA IntoIterA ItemB IntoIterB : Type _}
    (intoIterAInst : core.iter.traits.collect.IntoIterator A ItemA IntoIterA)
    (intoIterBInst : core.iter.traits.collect.IntoIterator B ItemB IntoIterB)
    (a : A) (b : B)
    (ha : ∃ a', intoIterAInst.into_iter a = ok a') (hb : ∃ b', intoIterBInst.into_iter b = ok b') :
    core.iter.adapters.zip.zip intoIterAInst intoIterBInst a b
    ⦃ z => intoIterAInst.into_iter a = ok z.fst ∧ intoIterBInst.into_iter b = ok z.snd ⦄ := by
  obtain ⟨a', ha⟩ := ha
  obtain ⟨b', hb⟩ := hb
  simp [core.iter.adapters.zip.zip, ha, hb, spec_ok]

/-! ## Slice iterators -/

@[simp]
theorem SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter_eq {T : Type _}
    (s : Slice T) :
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s = ok ⟨s, 0⟩ := rfl

@[step]
theorem core.slice.Slice.iter.spec {T : Type _} (s : Slice T) :
    core.slice.Slice.iter s ⦃ it => it.slice = s ∧ it.i = 0 ⦄ := by
  simp [core.slice.Slice.iter, spec_ok]

/-- `next` on a slice iterator: the item at index `i`, if any. -/
@[step]
theorem core.slice.iter.IteratorSliceIter.next.spec {T : Type _} (it : core.slice.iter.Iter T) :
    core.slice.iter.IteratorSliceIter.next it
    ⦃ r => r.1 = it.slice.val[it.i]? ∧ r.2.slice = it.slice ∧
      r.2.i = if it.i < it.slice.length then it.i + 1 else it.i ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : it.i < it.slice.len.val
  · simp only [h, ↓reduceDIte, spec_ok, true_and]
    refine ⟨?_, by scalar_tac⟩
    rw [List.getElem?_eq_getElem (show it.i < it.slice.val.length by scalar_tac)]
    rfl
  · simp only [h, ↓reduceDIte, spec_ok, true_and]
    refine ⟨?_, by simp only [show ¬ it.i < it.slice.length by scalar_tac, ↓reduceIte]⟩
    rw [List.getElem?_eq_none (by scalar_tac)]

/-- `next` on the zip of two slice iterators: the pair of their current items, if both exist. -/
@[step]
theorem core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next_slice.spec
    {T U : Type _} (z : core.iter.adapters.zip.Zip (core.slice.iter.Iter T) (core.slice.iter.Iter U)) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter T) (core.iter.traits.iterator.IteratorSliceIter U) z
    ⦃ r => r.1 = (z.fst.slice.val[z.fst.i]?).bind (fun a => (z.snd.slice.val[z.snd.i]?).map (a, ·)) ∧
      r.2.fst.slice = z.fst.slice ∧ r.2.snd.slice = z.snd.slice ⦄ := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  apply spec_bind (core.slice.iter.IteratorSliceIter.next.spec z.fst)
  intro ⟨oa, a'⟩ ⟨ha, ha', _⟩
  cases oa with
  | none =>
    simp only at ha ha'
    simp [spec_ok, ← ha, ha']
  | some a =>
    simp only
    apply spec_bind (core.slice.iter.IteratorSliceIter.next.spec z.snd)
    intro ⟨ob, b'⟩ ⟨hb, hb', _⟩
    simp only at ha hb ha' hb'
    cases ob with
    | none => simp [spec_ok, ← ha, ← hb, ha', hb']
    | some b => simp [spec_ok, ← ha, ← hb, ha', hb']

/-! ## `Skip` -/

/-- Model of `core::iter::Skip` (<https://doc.rust-lang.org/std/iter/struct.Skip.html>). -/
@[rust_type "core::iter::adapters::skip::Skip"]
structure core.iter.adapters.skip.Skip (I : Type u) where
  iter : I
  n : Usize

/-- Model of `Iterator::skip` (<https://doc.rust-lang.org/std/iter/trait.Iterator.html#method.skip>). -/
def core.iter.traits.iterator.Iterator.skip.default {Self : Type _} (self : Self) (n : Usize) :
    Result (core.iter.adapters.skip.Skip Self) :=
  ok ⟨self, n⟩

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::skip"]
def core.iter.traits.iterator.Iterator.skip.trait_default {Self Item : Type _}
    (_IteratorInst : core.iter.traits.iterator.Iterator Self Item) (self : Self) (n : Usize) :
    Result (core.iter.adapters.skip.Skip Self) :=
  core.iter.traits.iterator.Iterator.skip.default self n

/-- `Iterator::nth` (default method): drops `n` items, then returns the next one. It stops at
    the first `None`, as `advance_by` does. -/
def core.iter.traits.iterator.Iterator.nthNat {I Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator I Item) (it : I) :
    Nat → Result (Option Item × I)
  | 0 => IteratorInst.next it
  | n + 1 => do
    let (o, it) ← IteratorInst.next it
    match o with
    | none => ok (none, it)
    | some _ => core.iter.traits.iterator.Iterator.nthNat IteratorInst it n

/-- Model of `Iterator::next` on `Skip<I>`:
```rust
if self.n > 0 { self.iter.nth(mem::take(&mut self.n)) } else { self.iter.next() }
``` -/
@[rust_fun
  "core::iter::adapters::skip::{core::iter::traits::iterator::Iterator<core::iter::adapters::skip::Skip<@I>, @Clause0_Item>}::next"]
def core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next {I Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator I Item)
    (self : core.iter.adapters.skip.Skip I) :
    Result (Option Item × core.iter.adapters.skip.Skip I) := do
  if self.n.val > 0 then
    let (o, it) ← core.iter.traits.iterator.Iterator.nthNat IteratorInst self.iter self.n.val
    ok (o, ⟨it, 0#usize⟩)
  else
    let (o, it) ← IteratorInst.next self.iter
    ok (o, ⟨it, self.n⟩)

@[reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<core::iter::adapters::skip::Skip<@I>, @Clause0_Item>"]
impl_def core.iter.traits.iterator.IteratorSkip {I Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator I Item) :
    core.iter.traits.iterator.Iterator (core.iter.adapters.skip.Skip I) Item := {
  next := core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next IteratorInst
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.iter.traits.iterator.IteratorSkip IteratorInst)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.iter.traits.iterator.IteratorSkip IteratorInst)
  take := core.iter.traits.iterator.Iterator.take.trait_default
    (core.iter.traits.iterator.IteratorSkip IteratorInst)
}

@[step]
theorem core.iter.traits.iterator.Iterator.skip.trait_default.spec {Self Item : Type _}
    (inst : core.iter.traits.iterator.Iterator Self Item) (self : Self) (n : Usize) :
    core.iter.traits.iterator.Iterator.skip.trait_default inst self n
    ⦃ s => s.iter = self ∧ s.n = n ⦄ := by
  simp [core.iter.traits.iterator.Iterator.skip.trait_default,
    core.iter.traits.iterator.Iterator.skip.default, spec_ok]

/-- `nth` on a slice iterator whose index is in bounds: the item at `i + n`. -/
theorem core.iter.traits.iterator.Iterator.nthNat_slice {T : Type _} (s : Slice T) (n : Nat) :
    ∀ (i : Nat), i ≤ s.length →
    core.iter.traits.iterator.Iterator.nthNat (core.iter.traits.iterator.IteratorSliceIter T)
      ⟨s, i⟩ n
    ⦃ r => r.1 = s.val[i + n]? ∧ r.2.slice = s ∧ r.2.i = min (i + n + 1) s.length ⦄ := by
  induction n with
  | zero =>
    intro i hi
    simp only [core.iter.traits.iterator.Iterator.nthNat, core.slice.iter.IteratorSliceIter.next]
    by_cases h : i < s.len.val
    · simp only [h, ↓reduceDIte, spec_ok, Nat.add_zero, true_and]
      refine ⟨?_, by scalar_tac⟩
      rw [List.getElem?_eq_getElem (show i < s.val.length by scalar_tac)]
      rfl
    · simp only [h, ↓reduceDIte, spec_ok, Nat.add_zero, true_and]
      refine ⟨?_, by scalar_tac⟩
      rw [List.getElem?_eq_none (by scalar_tac)]
  | succ n ih =>
    intro i hi
    simp only [core.iter.traits.iterator.Iterator.nthNat, core.slice.iter.IteratorSliceIter.next]
    by_cases h : i < s.len.val
    · simp only [h, ↓reduceDIte, bind_ok]
      have := ih (i + 1) (by scalar_tac)
      simp only [core.iter.traits.iterator.IteratorSliceIter] at this
      apply spec_mono this
      intro r hr
      refine ⟨?_, hr.2.1, ?_⟩
      · rw [hr.1]; congr 1; agrind
      · rw [hr.2.2]; agrind
    · simp only [h, ↓reduceDIte, bind_ok, uncurry, spec_ok, true_and]
      refine ⟨?_, by scalar_tac⟩
      rw [List.getElem?_eq_none (by scalar_tac)]

/-- `Skip::next` on a slice iterator: the item `n` positions after the current one. -/
@[step]
theorem core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next_slice.spec
    {T : Type _} (sk : core.iter.adapters.skip.Skip (core.slice.iter.Iter T))
    (hi : sk.iter.i ≤ sk.iter.slice.length) :
    core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.traits.iterator.IteratorSliceIter T) sk
    ⦃ r => r.1 = sk.iter.slice.val[sk.iter.i + sk.n.val]? ∧ r.2.iter.slice = sk.iter.slice ∧
      r.2.iter.i = min (sk.iter.i + sk.n.val + 1) sk.iter.slice.length ∧ r.2.n.val = 0 ⦄ := by
  unfold core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next
  split
  · apply spec_bind (core.iter.traits.iterator.Iterator.nthNat_slice _ _ _ hi)
    intro ⟨o, it⟩ hr
    simp only [uncurry, spec_ok]
    exact ⟨hr.1, hr.2.1, hr.2.2, by simp⟩
  · have h0 : sk.n.val = 0 := by scalar_tac
    have := core.iter.traits.iterator.Iterator.nthNat_slice sk.iter.slice 0 sk.iter.i hi
    simp only [core.iter.traits.iterator.Iterator.nthNat] at this
    apply spec_bind this
    intro ⟨o, it⟩ hr
    simp only [uncurry, spec_ok, h0]
    simp only [Nat.add_zero] at hr
    exact ⟨hr.1, hr.2.1, hr.2.2, trivial⟩

/-! ## `Peekable` -/

/-- Model of `core::iter::Peekable` (<https://doc.rust-lang.org/std/iter/struct.Peekable.html>):
    `peeked` is `some o` once `peek` called `next` on the inner iterator, which returned `o`. -/
@[rust_type "core::iter::adapters::peekable::Peekable"]
structure core.iter.adapters.peekable.Peekable (I : Type u) (Item : Type v) where
  iter : I
  peeked : Option (Option Item)

/-- Model of `Iterator::peekable`
    (<https://doc.rust-lang.org/std/iter/trait.Iterator.html#method.peekable>). -/
def core.iter.traits.iterator.Iterator.peekable.default {Self Item : Type _} (self : Self) :
    Result (core.iter.adapters.peekable.Peekable Self Item) :=
  ok ⟨self, none⟩

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::peekable"]
def core.iter.traits.iterator.Iterator.peekable.trait_default {Self Item : Type _}
    (_IteratorInst : core.iter.traits.iterator.Iterator Self Item) (self : Self) :
    Result (core.iter.adapters.peekable.Peekable Self Item) :=
  core.iter.traits.iterator.Iterator.peekable.default self

/-- Model of `Peekable::peek` (<https://doc.rust-lang.org/std/iter/struct.Peekable.html#method.peek>):
```rust
let iter = &mut self.iter;
self.peeked.get_or_insert_with(|| iter.next()).as_ref()
``` -/
@[rust_fun
  "core::iter::adapters::peekable::{core::iter::adapters::peekable::Peekable<@I, @Clause0_Item>}::peek"]
def core.iter.adapters.peekable.Peekable.peek {I Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator I Item)
    (self : core.iter.adapters.peekable.Peekable I Item) :
    Result (Option Item × core.iter.adapters.peekable.Peekable I Item) :=
  match self.peeked with
  | some o => ok (o, self)
  | none => do
    let (o, it) ← IteratorInst.next self.iter
    ok (o, ⟨it, some o⟩)

/-- Model of `Iterator::next` on `Peekable<I>`:
```rust
match self.peeked.take() { Some(v) => v, None => self.iter.next() }
``` -/
@[rust_fun
  "core::iter::adapters::peekable::{core::iter::traits::iterator::Iterator<core::iter::adapters::peekable::Peekable<@I, @Clause0_Item>, @Clause0_Item>}::next"]
def core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next
    {I Item : Type _} (IteratorInst : core.iter.traits.iterator.Iterator I Item)
    (self : core.iter.adapters.peekable.Peekable I Item) :
    Result (Option Item × core.iter.adapters.peekable.Peekable I Item) :=
  match self.peeked with
  | some o => ok (o, ⟨self.iter, none⟩)
  | none => do
    let (o, it) ← IteratorInst.next self.iter
    ok (o, ⟨it, none⟩)

@[reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<core::iter::adapters::peekable::Peekable<@I, @Clause0_Item>, @Clause0_Item>"]
impl_def core.iter.traits.iterator.IteratorPeekable {I Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator I Item) :
    core.iter.traits.iterator.Iterator (core.iter.adapters.peekable.Peekable I Item) Item := {
  next := core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next IteratorInst
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.iter.traits.iterator.IteratorPeekable IteratorInst)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.iter.traits.iterator.IteratorPeekable IteratorInst)
  take := core.iter.traits.iterator.Iterator.take.trait_default
    (core.iter.traits.iterator.IteratorPeekable IteratorInst)
}

@[step]
theorem core.iter.traits.iterator.Iterator.peekable.trait_default.spec {Self Item : Type _}
    (inst : core.iter.traits.iterator.Iterator Self Item) (self : Self) :
    core.iter.traits.iterator.Iterator.peekable.trait_default inst self
    ⦃ p => p.iter = self ∧ p.peeked = none ⦄ := by
  simp [core.iter.traits.iterator.Iterator.peekable.trait_default,
    core.iter.traits.iterator.Iterator.peekable.default, spec_ok]

/-- `peek` returns the peeked item, or calls `next` once and remembers its result. `nextPost`
    describes the inner `next` (it is only needed when nothing was peeked). -/
theorem core.iter.adapters.peekable.Peekable.peek.spec {I Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator I Item)
    (p : core.iter.adapters.peekable.Peekable I Item) (nextPost : Option Item × I → Prop)
    (hnext : p.peeked = none → IteratorInst.next p.iter ⦃ nextPost ⦄) :
    core.iter.adapters.peekable.Peekable.peek IteratorInst p
    ⦃ r => match p.peeked with
      | some o => r = (o, p)
      | none => ∃ o it, nextPost (o, it) ∧ r = (o, ⟨it, some o⟩) ⦄ := by
  unfold core.iter.adapters.peekable.Peekable.peek
  cases h : p.peeked
  · apply spec_bind (hnext h)
    intro ⟨o, it⟩ ho
    simp only [uncurry, spec_ok]
    exact ⟨o, it, ho, rfl⟩
  · simp [spec_ok]

/-- `next` returns the peeked item, or calls the inner `next`. -/
theorem core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next.spec
    {I Item : Type _} (IteratorInst : core.iter.traits.iterator.Iterator I Item)
    (p : core.iter.adapters.peekable.Peekable I Item) (nextPost : Option Item × I → Prop)
    (hnext : p.peeked = none → IteratorInst.next p.iter ⦃ nextPost ⦄) :
    core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next IteratorInst p
    ⦃ r => match p.peeked with
      | some o => r = (o, ⟨p.iter, none⟩)
      | none => ∃ o it, nextPost (o, it) ∧ r = (o, ⟨it, none⟩) ⦄ := by
  unfold core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next
  cases h : p.peeked
  · apply spec_bind (hnext h)
    intro ⟨o, it⟩ ho
    simp only [uncurry, spec_ok]
    exact ⟨o, it, ho, rfl⟩
  · simp [spec_ok]

/-- `peek` on a slice iterator. -/
@[step]
theorem core.iter.adapters.peekable.Peekable.peek_slice.spec {T : Type _}
    (p : core.iter.adapters.peekable.Peekable (core.slice.iter.Iter T) T) :
    core.iter.adapters.peekable.Peekable.peek (core.iter.traits.iterator.IteratorSliceIter T) p
    ⦃ r => match p.peeked with
      | some o => r = (o, p)
      | none => r.1 = p.iter.slice.val[p.iter.i]? ∧ r.2.peeked = some r.1 ∧
          r.2.iter.slice = p.iter.slice ∧
          r.2.iter.i = if p.iter.i < p.iter.slice.length then p.iter.i + 1 else p.iter.i ⦄ := by
  apply spec_mono (core.iter.adapters.peekable.Peekable.peek.spec _ p _
    (fun _ => core.slice.iter.IteratorSliceIter.next.spec p.iter))
  intro r hr
  cases h : p.peeked
  · simp only [h] at hr
    obtain ⟨o, it, ⟨h1, h2, h3⟩, rfl⟩ := hr
    exact ⟨h1, rfl, h2, h3⟩
  · simp_all

/-- `next` on a peekable slice iterator. -/
@[step]
theorem core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next_slice.spec
    {T : Type _} (p : core.iter.adapters.peekable.Peekable (core.slice.iter.Iter T) T) :
    core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.traits.iterator.IteratorSliceIter T) p
    ⦃ r => r.2.peeked = none ∧ match p.peeked with
      | some o => r.1 = o ∧ r.2.iter = p.iter
      | none => r.1 = p.iter.slice.val[p.iter.i]? ∧ r.2.iter.slice = p.iter.slice ∧
          r.2.iter.i = if p.iter.i < p.iter.slice.length then p.iter.i + 1 else p.iter.i ⦄ := by
  apply spec_mono (core.iter.adapters.peekable.Peekable.Insts.CoreIterTraitsIteratorIterator.next.spec
    _ p _ (fun _ => core.slice.iter.IteratorSliceIter.next.spec p.iter))
  intro r hr
  cases h : p.peeked
  · simp only [h] at hr
    obtain ⟨o, it, ⟨h1, h2, h3⟩, rfl⟩ := hr
    exact ⟨rfl, h1, h2, h3⟩
  · simp only [h] at hr
    subst hr
    exact ⟨rfl, rfl, rfl⟩

/-! ## `ExactSizeIterator::len` on slice iterators -/

/-- Model of `ExactSizeIterator::len` on `slice::Iter`
    (<https://doc.rust-lang.org/std/iter/trait.ExactSizeIterator.html#method.len>): the number of
    remaining items. -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::exact_size::ExactSizeIterator<core::slice::iter::Iter<'0, @T>, &'_ @T>}::len"]
def core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT.len {T : Type _}
    (it : core.slice.iter.Iter T) : Result Usize :=
  ok (Usize.ofNatCore (it.slice.length - it.i) (by scalar_tac))

@[step]
theorem core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT.len.spec
    {T : Type _} (it : core.slice.iter.Iter T) :
    core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT.len it
    ⦃ n => n.val = it.slice.length - it.i ⦄ := by
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT.len, spec_ok]

end Aeneas.Std

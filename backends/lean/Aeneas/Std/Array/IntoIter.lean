/- `core::array::iter::IntoIter`: the iterator of an array by value -/
module
public import Aeneas.Std.Array.Array
public import Aeneas.Std.Core.Iter
public section

@[expose] section

namespace Aeneas.Std

open Result

/-- Model of `array::IntoIter<T, N>` (<https://doc.rust-lang.org/std/array/struct.IntoIter.html>):
    the array and the index of the next item. Rust keeps the range of the items which are still
    alive; the model only consumes items from the front. -/
@[rust_type "core::array::iter::IntoIter" (body := .opaque)]
structure core.array.iter.IntoIter (T : Type u) (N : Usize) where
  data : Array T N
  i : Nat

/-- Model of `IntoIterator::into_iter` for `[T; N]`
    (<https://doc.rust-lang.org/std/primitive.array.html#impl-IntoIterator-for-%5BT;+N%5D>): an
    iterator over all the items. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type _} {N : Usize}
    (a : Array T N) : Result (core.array.iter.IntoIter T N) :=
  ok ⟨a, 0⟩

/-- Model of `Iterator::next` on `array::IntoIter<T, N>`: the item at index `i`, if any. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type _} {N : Usize}
    (it : core.array.iter.IntoIter T N) : Result ((Option T) × core.array.iter.IntoIter T N) :=
  if h : it.i < it.data.val.length then ok (some it.data.val[it.i], { it with i := it.i + 1 })
  else ok (none, it)

/-- Model of `ExactSizeIterator::len` on `array::IntoIter<T, N>`: the number of remaining items. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::exact_size::ExactSizeIterator<core::array::iter::IntoIter<@T, @N>, @T>}::len"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsExact_sizeExactSizeIterator.len {T : Type _}
    {N : Usize} (it : core.array.iter.IntoIter T N) : Result Usize :=
  ok (Usize.ofNatCore (N.val - it.i) (by have := N.hBounds; scalar_tac))

@[reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>"]
impl_def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator (T : Type _) (N : Usize) :
    core.iter.traits.iterator.Iterator (core.array.iter.IntoIter T N) T := {
  next := core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N)
  take := core.iter.traits.iterator.Iterator.take.trait_default
    (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N)
}

@[reducible, rust_trait_impl
  "core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (T : Type _) (N : Usize) :
    core.iter.traits.collect.IntoIterator (Array T N) T (core.array.iter.IntoIter T N) := {
  iteratorInst := core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N
  into_iter := Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
}

@[reducible, rust_trait_impl
  "core::iter::traits::exact_size::ExactSizeIterator<core::array::iter::IntoIter<@T, @N>, @T>"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsExact_sizeExactSizeIterator (T : Type _)
    (N : Usize) :
    core.iter.traits.exact_size.ExactSizeIterator (core.array.iter.IntoIter T N) T := {
  iteratorInst := core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N
  len := core.array.iter.IntoIter.Insts.CoreIterTraitsExact_sizeExactSizeIterator.len
}

@[step]
theorem Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter.spec {T : Type _}
    {N : Usize} (a : Array T N) :
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter a
    ⦃ it => it.data = a ∧ it.i = 0 ⦄ := by
  simp [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, WP.spec_ok]

@[step]
theorem core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next.spec {T : Type _}
    {N : Usize} (it : core.array.iter.IntoIter T N) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it
    ⦃ r => r.1 = it.data.val[it.i]? ∧ r.2.data = it.data ∧
      r.2.i = if it.i < N.val then it.i + 1 else it.i ⦄ := by
  unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  by_cases h : it.i < it.data.val.length
  · have h' : it.i < N.val := by simpa using h
    simp [h', WP.spec_ok]
  · have h' : ¬ it.i < N.val := by simpa using h
    simp [h', WP.spec_ok]

@[step]
theorem core.array.iter.IntoIter.Insts.CoreIterTraitsExact_sizeExactSizeIterator.len.spec
    {T : Type _} {N : Usize} (it : core.array.iter.IntoIter T N) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsExact_sizeExactSizeIterator.len it
    ⦃ n => n.val = N.val - it.i ⦄ := by
  simp [core.array.iter.IntoIter.Insts.CoreIterTraitsExact_sizeExactSizeIterator.len, WP.spec_ok]

end Aeneas.Std

end

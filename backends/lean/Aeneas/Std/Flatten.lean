module
public import Aeneas.Std.Alloc
public import Aeneas.Tactic.Solver.ScalarTac
public import Aeneas.Std.SliceIter
public import Aeneas.Std.Range
public import Aeneas.Std.Core.Iter
public section

/-! # Conversions between slices, arrays and vectors, and the iterator adapter `Skip` -/

namespace Aeneas.Std

open Result

/-! ## `RangeBounds` for `RangeFrom` -/

/-- `start..` includes `start`. -/
@[expose, rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::start_bound"]
def core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound
    {T : Type _} (r : core.ops.range.RangeFrom T) : Result (core.ops.range.Bound T) :=
  ok (.Included r.start)

/-- `start..` has no end. -/
@[expose, rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::end_bound"]
def core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound
    {T : Type _} (_ : core.ops.range.RangeFrom T) : Result (core.ops.range.Bound T) :=
  ok .Unbounded

/-! ## `IntoIterator` for `&mut [T]` and `&mut Vec<T>` -/

/-- `(&mut [T]).into_iter()` is `iter_mut`. -/
@[expose, rust_fun
  "core::slice::iter::{core::iter::traits::collect::IntoIterator<&'a mut [@T], &'a mut @T, core::slice::iter::IterMut<'a, @T>>}::into_iter"]
def MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
    {T : Type _} (s : Slice T) :
    Result ((core.slice.iter.IterMut T) × (core.slice.iter.IterMut T → Slice T)) :=
  core.slice.Slice.iter_mut s

/-- `(&mut Vec<T>).into_iter()` is `iter_mut` over the elements. -/
@[expose, rust_fun
  "alloc::vec::{core::iter::traits::collect::IntoIterator<&'a mut alloc::vec::Vec<@T>, &'a mut @T, core::slice::iter::IterMut<'a, @T>>}::into_iter"
  (keepParams := [true, false])]
def MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
    {T : Type _} (v : alloc.vec.Vec T) :
    Result ((core.slice.iter.IterMut T) × (core.slice.iter.IterMut T → alloc.vec.Vec T)) :=
  let (s, back) := alloc.vec.Vec.deref_mut v
  ok ({ slice := s }, fun it => back it.slice)

/-! ## Views and conversions -/

/-- `impl AsMut<[T]> for Vec<T>`: the elements as a mutable slice. -/
@[expose, rust_fun "alloc::vec::{core::convert::AsMut<alloc::vec::Vec<@T>, [@T]>}::as_mut"
  (keepParams := [true, false])]
def alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut
    {T : Type _} (v : alloc.vec.Vec T) :
    Result ((Slice T) × (Slice T → alloc.vec.Vec T)) :=
  ok (alloc.vec.Vec.deref_mut v)

/-- `Vec::into_boxed_slice`
(<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.into_boxed_slice>). -/
@[expose, rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::into_boxed_slice"
  (keepParams := [true, false])]
def alloc.vec.Vec.into_boxed_slice {T : Type _} (v : alloc.vec.Vec T) : Result (Slice T) :=
  ok (alloc.vec.Vec.deref v)

/-- `impl TryFrom<Box<[T]>> for Box<[T; N]>`: the array if the length is `N`, else the slice. -/
@[expose, rust_fun
  "alloc::boxed::convert::{core::convert::TryFrom<Box<[@T; @N]>, Box<[@T]>, Box<[@T]>>}::try_from"]
def BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from
    {T : Type _} (N : Usize) (s : Slice T) :
    Result (core.result.Result (Array T N) (Slice T)) :=
  if h : s.val.length = N.val then ok (.Ok (.from s.val h)) else ok (.Err s)

/-- The elements of the arrays of a slice, one array after the other. -/
@[expose] def core.slice.SliceArray.flatten {T : Type _} {N : Usize} (s : Slice (Array T N)) :
    List T :=
  s.val.flatMap (fun a => a.val)

/-- `<[[T; N]]>::as_flattened`
(<https://doc.rust-lang.org/std/primitive.slice.html#method.as_flattened>). It panics if the length
overflows, which only happens for zero-sized elements. -/
@[expose, rust_fun "core::slice::{[[@T; @N]]}::as_flattened"]
def core.slice.SliceArray.as_flattened {T : Type _} {N : Usize} (s : Slice (Array T N)) :
    Result (Slice T) :=
  if h : (core.slice.SliceArray.flatten s).length ≤ Usize.max then
    ok (.from (core.slice.SliceArray.flatten s) h)
  else fail .panic

/-- The slice of arrays `s`, whose elements are replaced by those of the flat slice `flat`. -/
@[expose] def core.slice.SliceArray.unflatten {T : Type _} {N : Usize} (s : Slice (Array T N))
    (flat : Slice T) : Slice (Array T N) :=
  .from (s.val.mapIdx (fun i a =>
      if h : ((flat.val.drop (i * N.val)).take N.val).length = N.val
      then .from ((flat.val.drop (i * N.val)).take N.val) h else a))
    (by simp only [List.length_mapIdx]; exact s.property)

/-- `<[[T; N]]>::as_flattened_mut`
(<https://doc.rust-lang.org/std/primitive.slice.html#method.as_flattened_mut>). -/
@[expose, rust_fun "core::slice::{[[@T; @N]]}::as_flattened_mut"]
def core.slice.SliceArray.as_flattened_mut {T : Type _} {N : Usize} (s : Slice (Array T N)) :
    Result ((Slice T) × (Slice T → Slice (Array T N))) := do
  let flat ← core.slice.SliceArray.as_flattened s
  ok (flat, core.slice.SliceArray.unflatten s)

/-! ## `Skip` -/

/-- `core::iter::adapters::skip::Skip`: the iterator, and the number of elements to skip before the
next one. -/
@[rust_type "core::iter::adapters::skip::Skip" (body := .opaque)]
structure core.iter.adapters.skip.Skip (I : Type _) where
  iter : I
  n : Nat

/-- `Iterator::skip`. -/
@[expose] def core.iter.traits.iterator.Iterator.skip.default {Self : Type _}
    (self : Self) (n : Usize) : Result (core.iter.adapters.skip.Skip Self) :=
  ok ⟨ self, n.val ⟩

/-- `Iterator::skip`, as a method of a trait implementation. -/
@[expose, trait_default, rust_fun "core::iter::traits::iterator::Iterator::skip"]
def core.iter.traits.iterator.Iterator.skip.trait_default {Self Item : Type _}
    (_IteratorInst : core.iter.traits.iterator.Iterator Self Item) :
    Self → Usize → Result (core.iter.adapters.skip.Skip Self) :=
  core.iter.traits.iterator.Iterator.skip.default

/-- Drop `n` elements, then return the next one: what `Iterator::nth` does by default. We assume
that an implementation which overrides `nth` agrees. -/
@[expose] def core.iter.adapters.skip.nth {I Item : Type _}
    (inst : core.iter.traits.iterator.Iterator I Item) : Nat → I → Result ((Option Item) × I)
  | 0, it => inst.next it
  | n + 1, it => do
    let (o, it) ← inst.next it
    match o with
    | none => ok (none, it)
    | some _ => core.iter.adapters.skip.nth inst n it

@[expose, rust_fun
  "core::iter::adapters::skip::{core::iter::traits::iterator::Iterator<core::iter::adapters::skip::Skip<@I>, @Clause0_Item>}::next"]
def core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next
    {I : Type _} {Clause0_Item : Type _}
    (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
    (self : core.iter.adapters.skip.Skip I) :
    Result ((Option Clause0_Item) × (core.iter.adapters.skip.Skip I)) := do
  let (o, iter) ← core.iter.adapters.skip.nth traitsiteratorIteratorInst self.n self.iter
  ok (o, ⟨ iter, 0 ⟩)

end Aeneas.Std

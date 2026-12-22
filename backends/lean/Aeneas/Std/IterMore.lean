/- `Iterator::flatten`, `all` over a slice, `<[T; N]>::map`, `contains` on ranges, `Vec::drain`,
`<[V]>::concat` and `NonZeroUsize::MIN` -/
module
public import Aeneas.Std.Core
public import Aeneas.Std.Slice
public import Aeneas.Std.SliceIter
public import Aeneas.Std.Range
public import Aeneas.Std.Alloc
public section

@[expose] section

namespace Aeneas.Std

open Result Error

/-! ## Flatten -/

/-- Model of `core::iter::adapters::flatten::Flatten`, iterated from the front only: the outer
iterator, or `none` once it is exhausted, as Rust fuses it, and the inner iterator being
consumed. -/
@[rust_type "core::iter::adapters::flatten::Flatten"]
structure core.iter.adapters.flatten.Flatten (I : Type _) (Item : Type _) (InnerItem : Type _)
    (InnerIter : Type _) where
  iter : Option I
  front : Option InnerIter

@[rust_fun
  "core::iter::adapters::flatten::{core::iter::adapters::flatten::Flatten<@I, @Clause0_Item, @Clause1_Item, @Clause1_IntoIter>}::new"]
def core.iter.adapters.flatten.Flatten.new {I Item InnerItem InnerIter : Type _}
    (_ : core.iter.traits.iterator.Iterator I Item)
    (_ : core.iter.traits.collect.IntoIterator Item InnerItem InnerIter) (iter : I) :
    Result (core.iter.adapters.flatten.Flatten I Item InnerItem InnerIter) :=
  ok ⟨some iter, none⟩

/-- The next item of the inner iterator or, when it has none, of the next one that has. -/
@[rust_fun
  "core::iter::adapters::flatten::{core::iter::traits::iterator::Iterator<core::iter::adapters::flatten::Flatten<@I, @Clause0_Item, @Clause2_Item, @U>, @Clause2_Item>}::next"]
def core.iter.adapters.flatten.IteratorFlatten.next {I InnerIter Item InnerItem : Type _}
    (iterInst : core.iter.traits.iterator.Iterator I Item)
    (intoInst : core.iter.traits.collect.IntoIterator Item InnerItem InnerIter)
    (innerInst : core.iter.traits.iterator.Iterator InnerIter InnerItem)
    (self : core.iter.adapters.flatten.Flatten I Item InnerItem InnerIter) :
    Result (Option InnerItem × core.iter.adapters.flatten.Flatten I Item InnerItem InnerIter) := do
  match self.front with
  | some front =>
    let (x, front) ← innerInst.next front
    match x with
    | some x => ok (some x, { self with front := some front })
    | none =>
      core.iter.adapters.flatten.IteratorFlatten.next iterInst intoInst innerInst
        { self with front := none }
  | none =>
    match self.iter with
    | none => ok (none, self)
    | some iter =>
      let (x, iter) ← iterInst.next iter
      match x with
      | none => ok (none, ⟨none, none⟩)
      | some x =>
        let front ← intoInst.into_iter x
        core.iter.adapters.flatten.IteratorFlatten.next iterInst intoInst innerInst
          ⟨some iter, some front⟩
partial_fixpoint

/-! ## all -/

/-- Whether `f` accepts every item. It stops after the first that `f` rejects. -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::all"]
def core.slice.iter.IteratorSliceIter.all {T F : Type _}
    (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T) (f : F) :
    Result (Bool × core.slice.iter.Iter T) := do
  let (x, it) ← core.slice.iter.IteratorSliceIter.next it
  match x with
  | none => ok (true, it)
  | some x =>
    let (b, f) ← inst.call_mut f x
    if b then core.slice.iter.IteratorSliceIter.all inst it f else ok (false, it)
partial_fixpoint

/-! ## map -/

/-- The results of `f` on the elements of a list, in order. -/
def core.array.Array.map.loop {T F U : Type _} (inst : core.ops.function.FnMut F T U) :
    (l : List T) → F → Result { l' : List U // l'.length = l.length }
  | [], _ => ok ⟨[], rfl⟩
  | x :: l, f => do
    let (y, f) ← inst.call_mut f x
    let l' ← core.array.Array.map.loop inst l f
    ok ⟨y :: l'.val, congrArg Nat.succ l'.property⟩

@[rust_fun "core::array::{[@T; @N]}::map"]
def core.array.Array.map {T F U : Type _} {N : Usize} (inst : core.ops.function.FnMut F T U)
    (a : Array T N) (f : F) : Result (Array U N) := do
  let l ← core.array.Array.map.loop inst a.val f
  ok (.from l.val (l.property.trans a.property))

/-! ## contains -/

@[rust_fun "core::ops::range::{core::ops::range::Range<@Idx>}::contains"]
def core.ops.range.Range.contains {Idx U : Type _} (_ : core.cmp.PartialOrd Idx Idx)
    (inst1 : core.cmp.PartialOrd Idx U) (inst2 : core.cmp.PartialOrd U Idx)
    (r : core.ops.range.Range Idx) (x : U) : Result Bool := do
  let b ← inst1.le r.start x
  if b then inst2.lt x r.end else ok false

/-- An exhausted range excludes its end. -/
@[rust_fun "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
def core.ops.range.RangeInclusive.contains {Idx U : Type _} (_ : core.cmp.PartialOrd Idx Idx)
    (inst1 : core.cmp.PartialOrd Idx U) (inst2 : core.cmp.PartialOrd U Idx)
    (r : core.ops.range.RangeInclusive Idx) (x : U) : Result Bool := do
  let b ← inst1.le r.start x
  if b then
    if r.exhausted then inst2.lt x r.end else inst2.le x r.end
  else ok false

/-! ## drain -/

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFull, @T>}::start_bound"]
def core.ops.range.RangeBoundsRangeFull.start_bound (T : Type _) (_ : core.ops.range.RangeFull) :
    Result (core.ops.range.Bound T) := ok .Unbounded

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFull, @T>}::end_bound"]
def core.ops.range.RangeBoundsRangeFull.end_bound (T : Type _) (_ : core.ops.range.RangeFull) :
    Result (core.ops.range.Bound T) := ok .Unbounded

/-- Model of `alloc::vec::Drain`: the items it has left. -/
@[rust_type "alloc::vec::drain::Drain"]
structure alloc.vec.drain.Drain (T : Type _) (A : Type _) where
  items : List T

@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::next"]
def alloc.vec.drain.IteratorDrain.next {T A : Type _} (self : alloc.vec.drain.Drain T A) :
    Result (Option T × alloc.vec.drain.Drain T A) :=
  match self.items with
  | [] => ok (none, self)
  | x :: items => ok (some x, ⟨items⟩)

/-- Removes a range of the elements and gives them to the iterator. It panics if the range does not
fit. The vector is the one after the drop of the iterator, which is not leaked. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::drain"]
def alloc.vec.Vec.drain {T : Type _} (A : Type _) {R : Type _}
    (inst : core.ops.range.RangeBounds R Usize) (v : alloc.vec.Vec T) (range : R) :
    Result (alloc.vec.drain.Drain T A × alloc.vec.Vec T) := do
  let s ← inst.start_bound range
  let e ← inst.end_bound range
  let start := match s with
    | .Included i => i.val
    | .Excluded i => i.val + 1
    | .Unbounded => 0
  let stop := match e with
    | .Included i => i.val + 1
    | .Excluded i => i.val
    | .Unbounded => v.val.length
  if start ≤ stop ∧ stop ≤ v.val.length then
    if h : (v.val.take start ++ v.val.drop stop).length ≤ Usize.max then
      ok (⟨(v.val.take stop).drop start⟩, .from (v.val.take start ++ v.val.drop stop) h)
    else fail .panic
  else fail .panic

/-! ## concat -/

@[rust_fun "alloc::slice::{core::borrow::Borrow<alloc::vec::Vec<@T>, [@T]>}::borrow"]
def alloc.slice.BorrowVecSlice.borrow {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) :
    Result (Slice T) := ok (alloc.vec.Vec.deref v)

@[rust_trait "alloc::slice::Concat"]
structure alloc.slice.Concat (Self : Type _) (Item : Type _) (Self_Output : Type _) where
  concat : Self → Result Self_Output

/-- The clones of the elements of the lists `l`, after `acc`. -/
def alloc.slice.ConcatSliceVec.loop {T V : Type _} (cloneInst : core.clone.Clone T)
    (borrowInst : core.borrow.Borrow V (Slice T)) : List V → List T → Result (List T)
  | [], acc => ok acc
  | v :: l, acc => do
    let s ← borrowInst.borrow v
    let s ← Slice.clone cloneInst.clone s
    alloc.slice.ConcatSliceVec.loop cloneInst borrowInst l (acc ++ s.val)

@[rust_fun "alloc::slice::{alloc::slice::Concat<[@V], @T, alloc::vec::Vec<@T>>}::concat"]
def alloc.slice.ConcatSliceVec.concat {T V : Type _} (cloneInst : core.clone.Clone T)
    (borrowInst : core.borrow.Borrow V (Slice T)) (s : Slice V) : Result (alloc.vec.Vec T) := do
  let l ← alloc.slice.ConcatSliceVec.loop cloneInst borrowInst s.val []
  if h : l.length ≤ Usize.max then ok (.from l h) else fail .panic

@[rust_fun "alloc::slice::{[@T]}::concat"]
def alloc.slice.Slice.concat {T Item Output : Type _}
    (inst : alloc.slice.Concat (Slice T) Item Output) (s : Slice T) : Result Output :=
  inst.concat s

/-! ## Integers -/

@[rust_fun "core::num::{usize}::saturating_mul" -canFail]
def core.num.Usize.saturating_mul (x y : Usize) : Usize :=
  ⟨ BitVec.ofNat _ (Min.min Usize.max (x.val * y.val)) ⟩

/-- `core::num::niche_types::NonZeroUsizeInner`, the representation of `NonZero<usize>`. -/
@[reducible, rust_type "core::num::niche_types::NonZeroUsizeInner"]
def core.num.niche_types.NonZeroUsizeInner : Type := Usize

@[rust_const
  "core::num::nonzero::{core::num::nonzero::NonZero<usize, core::num::niche_types::NonZeroUsizeInner>}::MIN"]
def core.num.nonzero.NonZeroUsize.MIN :
    core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner := 1#usize

end Aeneas.Std

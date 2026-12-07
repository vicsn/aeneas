module
public import Aeneas.Std.Core.Core
public import Aeneas.Std.Core.Cmp
public import Aeneas.Std.Range
public import Aeneas.Std.Scalar.EqOrd
public section

@[expose] section

namespace Aeneas.Std

open Result ScalarElab

/-! # `core::ops::Bound`, `RangeBounds` and `contains`

Models of `core::ops::Bound` (<https://doc.rust-lang.org/std/ops/enum.Bound.html>), of the
`RangeBounds` implementations of `Range`, `RangeFrom`, `RangeTo`, `RangeFull` and
`RangeInclusive` (<https://doc.rust-lang.org/std/ops/trait.RangeBounds.html>), and of the
`contains` methods of the ranges (<https://doc.rust-lang.org/std/ops/struct.Range.html#method.contains>).

The shared borrows of `Bound<&T>` are erased: `start_bound` and `end_bound` return a `Bound T`.
-/

/-- Model of `core::ops::Bound` (<https://doc.rust-lang.org/std/ops/enum.Bound.html>). -/
@[rust_type "core::ops::range::Bound"]
inductive core.ops.range.Bound (T : Type u) where
| Included : T → core.ops.range.Bound T
| Excluded : T → core.ops.range.Bound T
| Unbounded : core.ops.range.Bound T

/-- Model of `Bound<&T>::cloned` (<https://doc.rust-lang.org/std/ops/enum.Bound.html#method.cloned>). -/
@[rust_fun "core::ops::range::{core::ops::range::Bound<&'0 @T>}::cloned"]
def core.ops.range.BoundShared0T.cloned {T : Type _} (cloneInst : core.clone.Clone T)
    (_cloneInst1 : core.clone.Clone T) (b : core.ops.range.Bound T) :
    Result (core.ops.range.Bound T) :=
  match b with
  | .Included x => do let x ← cloneInst.clone x; ok (.Included x)
  | .Excluded x => do let x ← cloneInst.clone x; ok (.Excluded x)
  | .Unbounded => ok .Unbounded

/-- Model of the trait `core::ops::RangeBounds`. -/
@[rust_trait "core::ops::range::RangeBounds"]
structure core.ops.range.RangeBounds (Self : Type _) (T : Type _) where
  start_bound : Self → Result (core.ops.range.Bound T)
  end_bound : Self → Result (core.ops.range.Bound T)

/-- Model of the default method `RangeBounds::contains`:
```rust
(match self.start_bound() {
    Included(start) => start <= item,
    Excluded(start) => start < item,
    Unbounded => true,
}) && (match self.end_bound() {
    Included(end) => item <= end,
    Excluded(end) => item < end,
    Unbounded => true,
})
``` -/
def core.ops.range.RangeBounds.contains.default {Self T U : Type _}
    (start_bound end_bound : Self → Result (core.ops.range.Bound T))
    (partialOrdTUInst : core.cmp.PartialOrd T U) (partialOrdUTInst : core.cmp.PartialOrd U T)
    (self : Self) (item : U) : Result Bool := do
  let s ← start_bound self
  let b ← match s with
    | .Included start => partialOrdTUInst.le start item
    | .Excluded start => partialOrdTUInst.lt start item
    | .Unbounded => ok true
  if b then
    let e ← end_bound self
    match e with
    | .Included «end» => partialOrdUTInst.le item «end»
    | .Excluded «end» => partialOrdUTInst.lt item «end»
    | .Unbounded => ok true
  else ok false

/-! ## `RangeBounds` implementations -/

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::Range<@T>, @T>}::start_bound"]
def core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound {T : Type _}
    (self : core.ops.range.Range T) : Result (core.ops.range.Bound T) :=
  ok (.Included self.start)

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::Range<@T>, @T>}::end_bound"]
def core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound {T : Type _}
    (self : core.ops.range.Range T) : Result (core.ops.range.Bound T) :=
  ok (.Excluded self.«end»)

@[reducible, rust_trait_impl "core::ops::range::RangeBounds<core::ops::range::Range<@T>, @T>"]
def core.ops.range.Range.Insts.CoreOpsRangeRangeBounds (T : Type _) :
    core.ops.range.RangeBounds (core.ops.range.Range T) T := {
  start_bound := core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound := core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound
}

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::start_bound"]
def core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound {T : Type _}
    (self : core.ops.range.RangeFrom T) : Result (core.ops.range.Bound T) :=
  ok (.Included self.start)

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::end_bound"]
def core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound {T : Type _}
    (_self : core.ops.range.RangeFrom T) : Result (core.ops.range.Bound T) :=
  ok .Unbounded

@[reducible, rust_trait_impl "core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>"]
def core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds (T : Type _) :
    core.ops.range.RangeBounds (core.ops.range.RangeFrom T) T := {
  start_bound := core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound := core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound
}

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeTo<@T>, @T>}::start_bound"]
def core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound {T : Type _}
    (_self : core.ops.range.RangeTo T) : Result (core.ops.range.Bound T) :=
  ok .Unbounded

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeTo<@T>, @T>}::end_bound"]
def core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound {T : Type _}
    (self : core.ops.range.RangeTo T) : Result (core.ops.range.Bound T) :=
  ok (.Excluded self.«end»)

@[reducible, rust_trait_impl "core::ops::range::RangeBounds<core::ops::range::RangeTo<@T>, @T>"]
def core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds (T : Type _) :
    core.ops.range.RangeBounds (core.ops.range.RangeTo T) T := {
  start_bound := core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound := core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound
}

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFull, @T>}::start_bound"]
def core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound (T : Type _)
    (_self : core.ops.range.RangeFull) : Result (core.ops.range.Bound T) :=
  ok .Unbounded

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFull, @T>}::end_bound"]
def core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound (T : Type _)
    (_self : core.ops.range.RangeFull) : Result (core.ops.range.Bound T) :=
  ok .Unbounded

@[reducible, rust_trait_impl "core::ops::range::RangeBounds<core::ops::range::RangeFull, @T>"]
def core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds (T : Type _) :
    core.ops.range.RangeBounds core.ops.range.RangeFull T := {
  start_bound := core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound T
  end_bound := core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound T
}

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeInclusive<@T>, @T>}::start_bound"]
def core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound {T : Type _}
    (self : core.ops.range.RangeInclusive T) : Result (core.ops.range.Bound T) :=
  ok (.Included self.start)

/-- `end_bound` of `a..=b` is `Included(b)`, or `Excluded(b)` once the iterator is exhausted. -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeInclusive<@T>, @T>}::end_bound"]
def core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound {T : Type _}
    (self : core.ops.range.RangeInclusive T) : Result (core.ops.range.Bound T) :=
  if self.exhausted then ok (.Excluded self.«end») else ok (.Included self.«end»)

@[reducible, rust_trait_impl
  "core::ops::range::RangeBounds<core::ops::range::RangeInclusive<@T>, @T>"]
def core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds (T : Type _) :
    core.ops.range.RangeBounds (core.ops.range.RangeInclusive T) T := {
  start_bound := core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound := core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound
}

/-! ## `contains`

The inherent `contains` methods of the ranges call `RangeBounds::contains`. -/

/-- Model of `Range::contains` (<https://doc.rust-lang.org/std/ops/struct.Range.html#method.contains>). -/
@[rust_fun "core::ops::range::{core::ops::range::Range<@Idx>}::contains"]
def core.ops.range.Range.contains {Idx U : Type _} (_partialOrdInst : core.cmp.PartialOrd Idx Idx)
    (partialOrdIdxUInst : core.cmp.PartialOrd Idx U) (partialOrdUIdxInst : core.cmp.PartialOrd U Idx)
    (self : core.ops.range.Range Idx) (item : U) : Result Bool :=
  core.ops.range.RangeBounds.contains.default
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound
    partialOrdIdxUInst partialOrdUIdxInst self item

/-- Model of `RangeFrom::contains`
    (<https://doc.rust-lang.org/std/ops/struct.RangeFrom.html#method.contains>). -/
@[rust_fun "core::ops::range::{core::ops::range::RangeFrom<@Idx>}::contains"]
def core.ops.range.RangeFrom.contains {Idx U : Type _} (_partialOrdInst : core.cmp.PartialOrd Idx Idx)
    (partialOrdIdxUInst : core.cmp.PartialOrd Idx U) (partialOrdUIdxInst : core.cmp.PartialOrd U Idx)
    (self : core.ops.range.RangeFrom Idx) (item : U) : Result Bool :=
  core.ops.range.RangeBounds.contains.default
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound
    partialOrdIdxUInst partialOrdUIdxInst self item

/-- Model of `RangeTo::contains`
    (<https://doc.rust-lang.org/std/ops/struct.RangeTo.html#method.contains>). -/
@[rust_fun "core::ops::range::{core::ops::range::RangeTo<@Idx>}::contains"]
def core.ops.range.RangeTo.contains {Idx U : Type _} (_partialOrdInst : core.cmp.PartialOrd Idx Idx)
    (partialOrdIdxUInst : core.cmp.PartialOrd Idx U) (partialOrdUIdxInst : core.cmp.PartialOrd U Idx)
    (self : core.ops.range.RangeTo Idx) (item : U) : Result Bool :=
  core.ops.range.RangeBounds.contains.default
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound
    partialOrdIdxUInst partialOrdUIdxInst self item

/-- Model of `RangeInclusive::contains`
    (<https://doc.rust-lang.org/std/ops/struct.RangeInclusive.html#method.contains>). -/
@[rust_fun "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
def core.ops.range.RangeInclusive.contains {Idx U : Type _}
    (_partialOrdInst : core.cmp.PartialOrd Idx Idx)
    (partialOrdIdxUInst : core.cmp.PartialOrd Idx U) (partialOrdUIdxInst : core.cmp.PartialOrd U Idx)
    (self : core.ops.range.RangeInclusive Idx) (item : U) : Result Bool :=
  core.ops.range.RangeBounds.contains.default
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound
    partialOrdIdxUInst partialOrdUIdxInst self item

/-! ## Specifications -/

@[step]
theorem core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound.spec {T : Type _}
    (r : core.ops.range.Range T) :
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound r ⦃ b => b = .Included r.start ⦄ := by
  simp [core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound, WP.spec_ok]

@[step]
theorem core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound.spec {T : Type _}
    (r : core.ops.range.Range T) :
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound r ⦃ b => b = .Excluded r.«end» ⦄ := by
  simp [core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound, WP.spec_ok]

@[step]
theorem core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound.spec {T : Type _}
    (r : core.ops.range.RangeFrom T) :
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound r
    ⦃ b => b = .Included r.start ⦄ := by
  simp [core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound, WP.spec_ok]

@[step]
theorem core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound.spec {T : Type _}
    (r : core.ops.range.RangeFrom T) :
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound r ⦃ b => b = .Unbounded ⦄ := by
  simp [core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound, WP.spec_ok]

@[step]
theorem core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound.spec {T : Type _}
    (r : core.ops.range.RangeTo T) :
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound r ⦃ b => b = .Unbounded ⦄ := by
  simp [core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound, WP.spec_ok]

@[step]
theorem core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound.spec {T : Type _}
    (r : core.ops.range.RangeTo T) :
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound r ⦃ b => b = .Excluded r.«end» ⦄ := by
  simp [core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound, WP.spec_ok]

@[step]
theorem core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound.spec (T : Type _)
    (r : core.ops.range.RangeFull) :
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound T r
    ⦃ b => b = .Unbounded ⦄ := by
  simp [core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound, WP.spec_ok]

@[step]
theorem core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound.spec (T : Type _)
    (r : core.ops.range.RangeFull) :
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound T r
    ⦃ b => b = .Unbounded ⦄ := by
  simp [core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound, WP.spec_ok]

@[step]
theorem core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound.spec {T : Type _}
    (r : core.ops.range.RangeInclusive T) :
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound r
    ⦃ b => b = .Included r.start ⦄ := by
  simp [core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound, WP.spec_ok]

@[step]
theorem core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound.spec {T : Type _}
    (r : core.ops.range.RangeInclusive T) :
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound r
    ⦃ b => b = if r.exhausted then .Excluded r.«end» else .Included r.«end» ⦄ := by
  unfold core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound
  split
  · simp_all [WP.spec_ok]
  · simp_all [WP.spec_ok]

@[step]
theorem core.ops.range.BoundShared0T.cloned.spec {T : Type _} (inst inst1 : core.clone.Clone T)
    (b : core.ops.range.Bound T) (hclone : ∀ x, inst.clone x = ok x := by simp) :
    core.ops.range.BoundShared0T.cloned inst inst1 b ⦃ b' => b' = b ⦄ := by
  cases b
  · simp [core.ops.range.BoundShared0T.cloned, hclone, WP.spec_ok]
  · simp [core.ops.range.BoundShared0T.cloned, hclone, WP.spec_ok]
  · simp [core.ops.range.BoundShared0T.cloned, WP.spec_ok]

scalar
/-- `(a..b).contains(&x)` for the integers: `a ≤ x < b`. -/
@[step]
theorem core.ops.range.Range.contains.«%S».spec (r : core.ops.range.Range «%S») (x : «%S») :
    core.ops.range.Range.contains core.cmp.PartialOrd'S core.cmp.PartialOrd'S core.cmp.PartialOrd'S r x
    ⦃ b => b = decide (r.start.val ≤ x.val ∧ x.val < r.«end».val) ⦄ := by
  simp only [core.ops.range.Range.contains, core.ops.range.RangeBounds.contains.default,
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound, liftFun2,
    core.cmp.impls.PartialOrd'S.le, core.cmp.impls.PartialOrd'S.lt]
  by_cases h : r.start.val ≤ x.val
  · simp [h, WP.spec_ok]
  · simp [h, WP.spec_ok]

scalar
/-- `(a..).contains(&x)` for the integers: `a ≤ x`. -/
@[step]
theorem core.ops.range.RangeFrom.contains.«%S».spec (r : core.ops.range.RangeFrom «%S») (x : «%S») :
    core.ops.range.RangeFrom.contains core.cmp.PartialOrd'S core.cmp.PartialOrd'S
      core.cmp.PartialOrd'S r x
    ⦃ b => b = decide (r.start.val ≤ x.val) ⦄ := by
  simp only [core.ops.range.RangeFrom.contains, core.ops.range.RangeBounds.contains.default,
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
    liftFun2, core.cmp.impls.PartialOrd'S.le]
  by_cases h : r.start.val ≤ x.val
  · simp [h, WP.spec_ok]
  · simp [h, WP.spec_ok]

scalar
/-- `(..b).contains(&x)` for the integers: `x < b`. -/
@[step]
theorem core.ops.range.RangeTo.contains.«%S».spec (r : core.ops.range.RangeTo «%S») (x : «%S») :
    core.ops.range.RangeTo.contains core.cmp.PartialOrd'S core.cmp.PartialOrd'S
      core.cmp.PartialOrd'S r x
    ⦃ b => b = decide (x.val < r.«end».val) ⦄ := by
  simp only [core.ops.range.RangeTo.contains, core.ops.range.RangeBounds.contains.default,
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound,
    liftFun2, core.cmp.impls.PartialOrd'S.lt]
  simp [WP.spec_ok]

scalar
/-- `(a..=b).contains(&x)` for the integers: `a ≤ x ≤ b` (`a ≤ x < b` once the range is exhausted
    by iteration). -/
@[step]
theorem core.ops.range.RangeInclusive.contains.«%S».spec (r : core.ops.range.RangeInclusive «%S»)
    (x : «%S») :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrd'S core.cmp.PartialOrd'S
      core.cmp.PartialOrd'S r x
    ⦃ b => b = decide (r.start.val ≤ x.val ∧
      if r.exhausted then x.val < r.«end».val else x.val ≤ r.«end».val) ⦄ := by
  simp only [core.ops.range.RangeInclusive.contains, core.ops.range.RangeBounds.contains.default,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound,
    liftFun2, core.cmp.impls.PartialOrd'S.le, core.cmp.impls.PartialOrd'S.lt]
  by_cases h : r.start.val ≤ x.val
  · by_cases he : r.exhausted
    · simp [h, he, WP.spec_ok]
    · simp [h, he, WP.spec_ok]
  · simp [h, WP.spec_ok]

end Aeneas.Std

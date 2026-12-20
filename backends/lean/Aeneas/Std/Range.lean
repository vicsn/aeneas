/- Arrays/slices -/
module
public import Lean
public import Lean.Meta.Tactic.Simp
public import Init.Data.List.Basic
public import Mathlib.Tactic.Linarith
public import Aeneas.Std.Scalar.Core
public import Aeneas.Tactic.Solver.ScalarTac
public import Aeneas.Tactic.Step.Init
public section

namespace Aeneas

namespace Std

@[rust_type "core::ops::range::Range"]
structure core.ops.range.Range (Idx : Type u) where
  mk ::
  start: Idx
  «end»: Idx

@[rust_type "core::ops::range::RangeTo"]
structure core.ops.range.RangeTo (Idx : Type u) where
  mk ::
  «end»: Idx

/-- `core::ops::range::RangeToInclusive` (`..=end`,
    <https://doc.rust-lang.org/std/ops/struct.RangeToInclusive.html>). -/
@[rust_type "core::ops::range::RangeToInclusive"]
structure core.ops.range.RangeToInclusive (Idx : Type u) where
  mk ::
  «end»: Idx

/-- `core::ops::range::RangeFull`

    The Rust struct is a unit struct: it carries no bounds, so indexing a slice
    with it yields the whole slice. -/
@[expose, reducible, rust_type "core::ops::range::RangeFull"]
def core.ops.range.RangeFull := Unit

/-- `core::ops::range::RangeInclusive` (`a..=b`).

    Modelled with the three logical fields of the Rust struct: `start`, `«end»`,
    and the `exhausted` flag (set once `a..=a` yields its single element).
    `is_empty` is `exhausted || start > «end»`. -/
@[rust_type "core::ops::range::RangeInclusive"]
structure core.ops.range.RangeInclusive (Idx : Type u) where
  mk ::
  start : Idx
  «end» : Idx
  exhausted : Bool

/-- `core::ops::range::Bound` (<https://doc.rust-lang.org/std/ops/enum.Bound.html>). -/
@[rust_type "core::ops::range::Bound"]
inductive core.ops.range.Bound (T : Type u) where
| Included : T → core.ops.range.Bound T
| Excluded : T → core.ops.range.Bound T
| Unbounded : core.ops.range.Bound T

/-- `core::ops::range::RangeBounds` (<https://doc.rust-lang.org/std/ops/trait.RangeBounds.html>).

    The Rust methods return `Bound<&T>`: the shared borrow is erased. -/
@[rust_trait "core::ops::range::RangeBounds"]
structure core.ops.range.RangeBounds (Self : Type u) (T : Type v) where
  start_bound : Self → Result (core.ops.range.Bound T)
  end_bound : Self → Result (core.ops.range.Bound T)

/-- Model of `RangeBounds::start_bound` for `Range`: `start..end` includes `start`. -/
@[expose, rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::Range<@T>, @T>}::start_bound"]
def core.ops.range.RangeBoundsRange.start_bound {T : Type u} (r : core.ops.range.Range T) :
    Result (core.ops.range.Bound T) :=
  .ok (.Included r.start)

/-- Model of `RangeBounds::end_bound` for `Range`: `start..end` excludes `end`. -/
@[expose, rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::Range<@T>, @T>}::end_bound"]
def core.ops.range.RangeBoundsRange.end_bound {T : Type u} (r : core.ops.range.Range T) :
    Result (core.ops.range.Bound T) :=
  .ok (.Excluded r.end)

@[expose, reducible,
  rust_trait_impl "core::ops::range::RangeBounds<core::ops::range::Range<@T>, @T>"]
def core.ops.range.RangeBoundsRange (T : Type u) :
    core.ops.range.RangeBounds (core.ops.range.Range T) T := {
  start_bound := core.ops.range.RangeBoundsRange.start_bound
  end_bound := core.ops.range.RangeBoundsRange.end_bound
}

end Std

end Aeneas

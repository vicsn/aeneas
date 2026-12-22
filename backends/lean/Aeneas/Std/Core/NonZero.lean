module
public import Aeneas.Std.Scalar
public meta import Aeneas.Extract.Extract
public section

/-! # `core::num::nonzero`

`NonZero<T>` is modeled by `T`: `new` checks that the value is not zero, and `get` returns it.
The niche representation of the value has no observable operations.
-/

namespace Aeneas.Std

open Result

/-- Model of the trait `core::num::nonzero::ZeroablePrimitive` (`core/src/num/nonzero.rs`): the
primitive types that have a `NonZero` variant. `zero` says whether a value is zero. -/
@[rust_trait "core::num::nonzero::ZeroablePrimitive"]
structure core.num.nonzero.ZeroablePrimitive (Self NonZeroInner : Type) where
  zero : Self → Bool

/-- `core::num::niche_types::NonZeroU64Inner`, the representation of `NonZero<u64>`. -/
@[expose, reducible, rust_type "core::num::niche_types::NonZeroU64Inner"]
def core.num.niche_types.NonZeroU64Inner : Type := U64

/-- `impl ZeroablePrimitive for u64`. -/
@[expose, reducible, rust_trait_impl "core::num::nonzero::ZeroablePrimitive<u64, core::num::niche_types::NonZeroU64Inner>"]
def core.num.nonzero.ZeroablePrimitiveU64 :
    core.num.nonzero.ZeroablePrimitive U64 core.num.niche_types.NonZeroU64Inner :=
  ⟨fun n => decide (n = 0#u64)⟩

/-- `core::num::niche_types::NonZeroU8Inner`, the representation of `NonZero<u8>`. -/
@[expose, reducible, rust_type "core::num::niche_types::NonZeroU8Inner"]
def core.num.niche_types.NonZeroU8Inner : Type := U8

/-- `impl ZeroablePrimitive for u8`. -/
@[expose, reducible, rust_trait_impl "core::num::nonzero::ZeroablePrimitive<u8, core::num::niche_types::NonZeroU8Inner>"]
def core.num.nonzero.ZeroablePrimitiveU8 :
    core.num.nonzero.ZeroablePrimitive U8 core.num.niche_types.NonZeroU8Inner :=
  ⟨fun n => decide (n = 0#u8)⟩

/-- `core::num::niche_types::NonZeroU16Inner`, the representation of `NonZero<u16>`. -/
@[expose, reducible, rust_type "core::num::niche_types::NonZeroU16Inner"]
def core.num.niche_types.NonZeroU16Inner : Type := U16

/-- `impl ZeroablePrimitive for u16`. -/
@[expose, reducible, rust_trait_impl "core::num::nonzero::ZeroablePrimitive<u16, core::num::niche_types::NonZeroU16Inner>"]
def core.num.nonzero.ZeroablePrimitiveU16 :
    core.num.nonzero.ZeroablePrimitive U16 core.num.niche_types.NonZeroU16Inner :=
  ⟨fun n => decide (n = 0#u16)⟩

/-- `core::num::niche_types::NonZeroU32Inner`, the representation of `NonZero<u32>`. -/
@[expose, reducible, rust_type "core::num::niche_types::NonZeroU32Inner"]
def core.num.niche_types.NonZeroU32Inner : Type := U32

/-- `impl ZeroablePrimitive for u32`. -/
@[expose, reducible, rust_trait_impl "core::num::nonzero::ZeroablePrimitive<u32, core::num::niche_types::NonZeroU32Inner>"]
def core.num.nonzero.ZeroablePrimitiveU32 :
    core.num.nonzero.ZeroablePrimitive U32 core.num.niche_types.NonZeroU32Inner :=
  ⟨fun n => decide (n = 0#u32)⟩

/-- `core::num::niche_types::NonZeroU128Inner`, the representation of `NonZero<u128>`. -/
@[expose, reducible, rust_type "core::num::niche_types::NonZeroU128Inner"]
def core.num.niche_types.NonZeroU128Inner : Type := U128

/-- `impl ZeroablePrimitive for u128`. -/
@[expose, reducible, rust_trait_impl "core::num::nonzero::ZeroablePrimitive<u128, core::num::niche_types::NonZeroU128Inner>"]
def core.num.nonzero.ZeroablePrimitiveU128 :
    core.num.nonzero.ZeroablePrimitive U128 core.num.niche_types.NonZeroU128Inner :=
  ⟨fun n => decide (n = 0#u128)⟩

/-- `core::num::niche_types::NonZeroUsizeInner`, the representation of `NonZero<usize>`. -/
@[expose, reducible, rust_type "core::num::niche_types::NonZeroUsizeInner"]
def core.num.niche_types.NonZeroUsizeInner : Type := Usize

/-- `impl ZeroablePrimitive for usize`. -/
@[expose, reducible, rust_trait_impl "core::num::nonzero::ZeroablePrimitive<usize, core::num::niche_types::NonZeroUsizeInner>"]
def core.num.nonzero.ZeroablePrimitiveUsize :
    core.num.nonzero.ZeroablePrimitive Usize core.num.niche_types.NonZeroUsizeInner :=
  ⟨fun n => decide (n = 0#usize)⟩

/-- Model of `core::num::NonZero<T>`: the value, which is not zero. -/
@[expose, reducible, rust_type "core::num::nonzero::NonZero"]
def core.num.nonzero.NonZero (T _Inner : Type) : Type := T

/-- Model of `NonZero::new`: `None` for zero, otherwise the value. -/
@[expose, rust_fun "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::new"]
def core.num.nonzero.NonZero.new {T I : Type} (inst : core.num.nonzero.ZeroablePrimitive T I)
    (n : T) : Result (Option (core.num.nonzero.NonZero T I)) :=
  ok (if inst.zero n then none else some n)

/-- Model of `NonZero::get`: the value. -/
@[expose, rust_fun "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::get"]
def core.num.nonzero.NonZero.get {T I : Type} (_inst : core.num.nonzero.ZeroablePrimitive T I)
    (n : core.num.nonzero.NonZero T I) : Result T :=
  ok n

end Aeneas.Std

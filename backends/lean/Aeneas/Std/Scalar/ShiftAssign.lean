/- Models of the shift and bitwise-or operator traits of the integer types -/
module
public import Aeneas.Std.Scalar.Bitwise
public import Aeneas.Std.Core.Ops
public section

namespace Aeneas.Std

open Result

/-!
# `ShrAssign<usize>` and `ShlAssign<usize>`

Rust implements `x >>= n` for an integer `x` as `*self = *self >> n`
(<https://doc.rust-lang.org/std/ops/trait.ShrAssign.html>). Aeneas calls these models only through a
trait bound: on a concrete integer, `x >>= n` is a primitive shift. The model is therefore the
primitive shift `x >>> n`, which fails when `n` is not less than the bit width, as the primitive
shift with overflow checks does.
-/

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<u8, usize>}::shr_assign"]
def core.ops.bit.ShrAssignU8Usize.shr_assign (x : U8) (n : Usize) : Result U8 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<u8, usize>"]
def core.ops.bit.ShrAssignU8Usize : core.ops.bit.ShrAssign U8 Usize := {
  shr_assign := core.ops.bit.ShrAssignU8Usize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignU8Usize.shr_assign_eq (x : U8) (n : Usize) :
    core.ops.bit.ShrAssignU8Usize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<u8, usize>}::shl_assign"]
def core.ops.bit.ShlAssignU8Usize.shl_assign (x : U8) (n : Usize) : Result U8 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<u8, usize>"]
def core.ops.bit.ShlAssignU8Usize : core.ops.bit.ShlAssign U8 Usize := {
  shl_assign := core.ops.bit.ShlAssignU8Usize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignU8Usize.shl_assign_eq (x : U8) (n : Usize) :
    core.ops.bit.ShlAssignU8Usize.shl_assign x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<u16, usize>}::shr_assign"]
def core.ops.bit.ShrAssignU16Usize.shr_assign (x : U16) (n : Usize) : Result U16 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<u16, usize>"]
def core.ops.bit.ShrAssignU16Usize : core.ops.bit.ShrAssign U16 Usize := {
  shr_assign := core.ops.bit.ShrAssignU16Usize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignU16Usize.shr_assign_eq (x : U16) (n : Usize) :
    core.ops.bit.ShrAssignU16Usize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<u16, usize>}::shl_assign"]
def core.ops.bit.ShlAssignU16Usize.shl_assign (x : U16) (n : Usize) : Result U16 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<u16, usize>"]
def core.ops.bit.ShlAssignU16Usize : core.ops.bit.ShlAssign U16 Usize := {
  shl_assign := core.ops.bit.ShlAssignU16Usize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignU16Usize.shl_assign_eq (x : U16) (n : Usize) :
    core.ops.bit.ShlAssignU16Usize.shl_assign x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<u32, usize>}::shr_assign"]
def core.ops.bit.ShrAssignU32Usize.shr_assign (x : U32) (n : Usize) : Result U32 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<u32, usize>"]
def core.ops.bit.ShrAssignU32Usize : core.ops.bit.ShrAssign U32 Usize := {
  shr_assign := core.ops.bit.ShrAssignU32Usize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignU32Usize.shr_assign_eq (x : U32) (n : Usize) :
    core.ops.bit.ShrAssignU32Usize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<u32, usize>}::shl_assign"]
def core.ops.bit.ShlAssignU32Usize.shl_assign (x : U32) (n : Usize) : Result U32 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<u32, usize>"]
def core.ops.bit.ShlAssignU32Usize : core.ops.bit.ShlAssign U32 Usize := {
  shl_assign := core.ops.bit.ShlAssignU32Usize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignU32Usize.shl_assign_eq (x : U32) (n : Usize) :
    core.ops.bit.ShlAssignU32Usize.shl_assign x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<u64, usize>}::shr_assign"]
def core.ops.bit.ShrAssignU64Usize.shr_assign (x : U64) (n : Usize) : Result U64 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<u64, usize>"]
def core.ops.bit.ShrAssignU64Usize : core.ops.bit.ShrAssign U64 Usize := {
  shr_assign := core.ops.bit.ShrAssignU64Usize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignU64Usize.shr_assign_eq (x : U64) (n : Usize) :
    core.ops.bit.ShrAssignU64Usize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<u64, usize>}::shl_assign"]
def core.ops.bit.ShlAssignU64Usize.shl_assign (x : U64) (n : Usize) : Result U64 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<u64, usize>"]
def core.ops.bit.ShlAssignU64Usize : core.ops.bit.ShlAssign U64 Usize := {
  shl_assign := core.ops.bit.ShlAssignU64Usize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignU64Usize.shl_assign_eq (x : U64) (n : Usize) :
    core.ops.bit.ShlAssignU64Usize.shl_assign x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<u128, usize>}::shr_assign"]
def core.ops.bit.ShrAssignU128Usize.shr_assign (x : U128) (n : Usize) : Result U128 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<u128, usize>"]
def core.ops.bit.ShrAssignU128Usize : core.ops.bit.ShrAssign U128 Usize := {
  shr_assign := core.ops.bit.ShrAssignU128Usize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignU128Usize.shr_assign_eq (x : U128) (n : Usize) :
    core.ops.bit.ShrAssignU128Usize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<u128, usize>}::shl_assign"]
def core.ops.bit.ShlAssignU128Usize.shl_assign (x : U128) (n : Usize) : Result U128 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<u128, usize>"]
def core.ops.bit.ShlAssignU128Usize : core.ops.bit.ShlAssign U128 Usize := {
  shl_assign := core.ops.bit.ShlAssignU128Usize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignU128Usize.shl_assign_eq (x : U128) (n : Usize) :
    core.ops.bit.ShlAssignU128Usize.shl_assign x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<usize, usize>}::shr_assign"]
def core.ops.bit.ShrAssignUsizeUsize.shr_assign (x : Usize) (n : Usize) : Result Usize := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<usize, usize>"]
def core.ops.bit.ShrAssignUsizeUsize : core.ops.bit.ShrAssign Usize Usize := {
  shr_assign := core.ops.bit.ShrAssignUsizeUsize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignUsizeUsize.shr_assign_eq (x : Usize) (n : Usize) :
    core.ops.bit.ShrAssignUsizeUsize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<usize, usize>}::shl_assign"]
def core.ops.bit.ShlAssignUsizeUsize.shl_assign (x : Usize) (n : Usize) : Result Usize := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<usize, usize>"]
def core.ops.bit.ShlAssignUsizeUsize : core.ops.bit.ShlAssign Usize Usize := {
  shl_assign := core.ops.bit.ShlAssignUsizeUsize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignUsizeUsize.shl_assign_eq (x : Usize) (n : Usize) :
    core.ops.bit.ShlAssignUsizeUsize.shl_assign x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<i8, usize>}::shr_assign"]
def core.ops.bit.ShrAssignI8Usize.shr_assign (x : I8) (n : Usize) : Result I8 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<i8, usize>"]
def core.ops.bit.ShrAssignI8Usize : core.ops.bit.ShrAssign I8 Usize := {
  shr_assign := core.ops.bit.ShrAssignI8Usize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignI8Usize.shr_assign_eq (x : I8) (n : Usize) :
    core.ops.bit.ShrAssignI8Usize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<i8, usize>}::shl_assign"]
def core.ops.bit.ShlAssignI8Usize.shl_assign (x : I8) (n : Usize) : Result I8 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<i8, usize>"]
def core.ops.bit.ShlAssignI8Usize : core.ops.bit.ShlAssign I8 Usize := {
  shl_assign := core.ops.bit.ShlAssignI8Usize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignI8Usize.shl_assign_eq (x : I8) (n : Usize) :
    core.ops.bit.ShlAssignI8Usize.shl_assign x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<i16, usize>}::shr_assign"]
def core.ops.bit.ShrAssignI16Usize.shr_assign (x : I16) (n : Usize) : Result I16 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<i16, usize>"]
def core.ops.bit.ShrAssignI16Usize : core.ops.bit.ShrAssign I16 Usize := {
  shr_assign := core.ops.bit.ShrAssignI16Usize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignI16Usize.shr_assign_eq (x : I16) (n : Usize) :
    core.ops.bit.ShrAssignI16Usize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<i16, usize>}::shl_assign"]
def core.ops.bit.ShlAssignI16Usize.shl_assign (x : I16) (n : Usize) : Result I16 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<i16, usize>"]
def core.ops.bit.ShlAssignI16Usize : core.ops.bit.ShlAssign I16 Usize := {
  shl_assign := core.ops.bit.ShlAssignI16Usize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignI16Usize.shl_assign_eq (x : I16) (n : Usize) :
    core.ops.bit.ShlAssignI16Usize.shl_assign x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<i32, usize>}::shr_assign"]
def core.ops.bit.ShrAssignI32Usize.shr_assign (x : I32) (n : Usize) : Result I32 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<i32, usize>"]
def core.ops.bit.ShrAssignI32Usize : core.ops.bit.ShrAssign I32 Usize := {
  shr_assign := core.ops.bit.ShrAssignI32Usize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignI32Usize.shr_assign_eq (x : I32) (n : Usize) :
    core.ops.bit.ShrAssignI32Usize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<i32, usize>}::shl_assign"]
def core.ops.bit.ShlAssignI32Usize.shl_assign (x : I32) (n : Usize) : Result I32 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<i32, usize>"]
def core.ops.bit.ShlAssignI32Usize : core.ops.bit.ShlAssign I32 Usize := {
  shl_assign := core.ops.bit.ShlAssignI32Usize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignI32Usize.shl_assign_eq (x : I32) (n : Usize) :
    core.ops.bit.ShlAssignI32Usize.shl_assign x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<i64, usize>}::shr_assign"]
def core.ops.bit.ShrAssignI64Usize.shr_assign (x : I64) (n : Usize) : Result I64 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<i64, usize>"]
def core.ops.bit.ShrAssignI64Usize : core.ops.bit.ShrAssign I64 Usize := {
  shr_assign := core.ops.bit.ShrAssignI64Usize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignI64Usize.shr_assign_eq (x : I64) (n : Usize) :
    core.ops.bit.ShrAssignI64Usize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<i64, usize>}::shl_assign"]
def core.ops.bit.ShlAssignI64Usize.shl_assign (x : I64) (n : Usize) : Result I64 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<i64, usize>"]
def core.ops.bit.ShlAssignI64Usize : core.ops.bit.ShlAssign I64 Usize := {
  shl_assign := core.ops.bit.ShlAssignI64Usize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignI64Usize.shl_assign_eq (x : I64) (n : Usize) :
    core.ops.bit.ShlAssignI64Usize.shl_assign x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<i128, usize>}::shr_assign"]
def core.ops.bit.ShrAssignI128Usize.shr_assign (x : I128) (n : Usize) : Result I128 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<i128, usize>"]
def core.ops.bit.ShrAssignI128Usize : core.ops.bit.ShrAssign I128 Usize := {
  shr_assign := core.ops.bit.ShrAssignI128Usize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignI128Usize.shr_assign_eq (x : I128) (n : Usize) :
    core.ops.bit.ShrAssignI128Usize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<i128, usize>}::shl_assign"]
def core.ops.bit.ShlAssignI128Usize.shl_assign (x : I128) (n : Usize) : Result I128 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<i128, usize>"]
def core.ops.bit.ShlAssignI128Usize : core.ops.bit.ShlAssign I128 Usize := {
  shl_assign := core.ops.bit.ShlAssignI128Usize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignI128Usize.shl_assign_eq (x : I128) (n : Usize) :
    core.ops.bit.ShlAssignI128Usize.shl_assign x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShrAssign<isize, usize>}::shr_assign"]
def core.ops.bit.ShrAssignIsizeUsize.shr_assign (x : Isize) (n : Usize) : Result Isize := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShrAssign<isize, usize>"]
def core.ops.bit.ShrAssignIsizeUsize : core.ops.bit.ShrAssign Isize Usize := {
  shr_assign := core.ops.bit.ShrAssignIsizeUsize.shr_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShrAssignIsizeUsize.shr_assign_eq (x : Isize) (n : Usize) :
    core.ops.bit.ShrAssignIsizeUsize.shr_assign x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::ShlAssign<isize, usize>}::shl_assign"]
def core.ops.bit.ShlAssignIsizeUsize.shl_assign (x : Isize) (n : Usize) : Result Isize := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::ShlAssign<isize, usize>"]
def core.ops.bit.ShlAssignIsizeUsize : core.ops.bit.ShlAssign Isize Usize := {
  shl_assign := core.ops.bit.ShlAssignIsizeUsize.shl_assign
}

@[simp, step_simps]
theorem core.ops.bit.ShlAssignIsizeUsize.shl_assign_eq (x : Isize) (n : Usize) :
    core.ops.bit.ShlAssignIsizeUsize.shl_assign x n = x <<< n := rfl


/-!
# `Shl<usize>`, `Shr<usize>` and `BitOrAssign`

Through a trait bound, `x << n` and `x >> n` call these methods, which are the primitive shifts,
and `x |= y` calls `bitor_assign`, which is the bitwise or.
-/

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<u8, usize, u8>}::shl"]
def core.ops.bit.ShlU8Usize.shl (x : U8) (n : Usize) : Result U8 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<u8, usize, u8>"]
def core.ops.bit.ShlU8Usize : core.ops.bit.Shl U8 Usize U8 := {
  shl := core.ops.bit.ShlU8Usize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlU8Usize.shl_eq (x : U8) (n : Usize) :
    core.ops.bit.ShlU8Usize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<u8, usize, u8>}::shr"]
def core.ops.bit.ShrU8Usize.shr (x : U8) (n : Usize) : Result U8 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<u8, usize, u8>"]
def core.ops.bit.ShrU8Usize : core.ops.bit.Shr U8 Usize U8 := {
  shr := core.ops.bit.ShrU8Usize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrU8Usize.shr_eq (x : U8) (n : Usize) :
    core.ops.bit.ShrU8Usize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<u8, u8>}::bitor_assign"]
def core.ops.bit.BitOrAssignU8.bitor_assign (x y : U8) : Result U8 := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<u8, u8>"]
def core.ops.bit.BitOrAssignU8 : core.ops.bit.BitOrAssign U8 U8 := {
  bitor_assign := core.ops.bit.BitOrAssignU8.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignU8.bitor_assign_eq (x y : U8) :
    core.ops.bit.BitOrAssignU8.bitor_assign x y = ok (x ||| y) := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<u16, usize, u16>}::shl"]
def core.ops.bit.ShlU16Usize.shl (x : U16) (n : Usize) : Result U16 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<u16, usize, u16>"]
def core.ops.bit.ShlU16Usize : core.ops.bit.Shl U16 Usize U16 := {
  shl := core.ops.bit.ShlU16Usize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlU16Usize.shl_eq (x : U16) (n : Usize) :
    core.ops.bit.ShlU16Usize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<u16, usize, u16>}::shr"]
def core.ops.bit.ShrU16Usize.shr (x : U16) (n : Usize) : Result U16 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<u16, usize, u16>"]
def core.ops.bit.ShrU16Usize : core.ops.bit.Shr U16 Usize U16 := {
  shr := core.ops.bit.ShrU16Usize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrU16Usize.shr_eq (x : U16) (n : Usize) :
    core.ops.bit.ShrU16Usize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<u16, u16>}::bitor_assign"]
def core.ops.bit.BitOrAssignU16.bitor_assign (x y : U16) : Result U16 := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<u16, u16>"]
def core.ops.bit.BitOrAssignU16 : core.ops.bit.BitOrAssign U16 U16 := {
  bitor_assign := core.ops.bit.BitOrAssignU16.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignU16.bitor_assign_eq (x y : U16) :
    core.ops.bit.BitOrAssignU16.bitor_assign x y = ok (x ||| y) := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<u32, usize, u32>}::shl"]
def core.ops.bit.ShlU32Usize.shl (x : U32) (n : Usize) : Result U32 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<u32, usize, u32>"]
def core.ops.bit.ShlU32Usize : core.ops.bit.Shl U32 Usize U32 := {
  shl := core.ops.bit.ShlU32Usize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlU32Usize.shl_eq (x : U32) (n : Usize) :
    core.ops.bit.ShlU32Usize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<u32, usize, u32>}::shr"]
def core.ops.bit.ShrU32Usize.shr (x : U32) (n : Usize) : Result U32 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<u32, usize, u32>"]
def core.ops.bit.ShrU32Usize : core.ops.bit.Shr U32 Usize U32 := {
  shr := core.ops.bit.ShrU32Usize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrU32Usize.shr_eq (x : U32) (n : Usize) :
    core.ops.bit.ShrU32Usize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<u32, u32>}::bitor_assign"]
def core.ops.bit.BitOrAssignU32.bitor_assign (x y : U32) : Result U32 := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<u32, u32>"]
def core.ops.bit.BitOrAssignU32 : core.ops.bit.BitOrAssign U32 U32 := {
  bitor_assign := core.ops.bit.BitOrAssignU32.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignU32.bitor_assign_eq (x y : U32) :
    core.ops.bit.BitOrAssignU32.bitor_assign x y = ok (x ||| y) := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<u64, usize, u64>}::shl"]
def core.ops.bit.ShlU64Usize.shl (x : U64) (n : Usize) : Result U64 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<u64, usize, u64>"]
def core.ops.bit.ShlU64Usize : core.ops.bit.Shl U64 Usize U64 := {
  shl := core.ops.bit.ShlU64Usize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlU64Usize.shl_eq (x : U64) (n : Usize) :
    core.ops.bit.ShlU64Usize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<u64, usize, u64>}::shr"]
def core.ops.bit.ShrU64Usize.shr (x : U64) (n : Usize) : Result U64 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<u64, usize, u64>"]
def core.ops.bit.ShrU64Usize : core.ops.bit.Shr U64 Usize U64 := {
  shr := core.ops.bit.ShrU64Usize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrU64Usize.shr_eq (x : U64) (n : Usize) :
    core.ops.bit.ShrU64Usize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<u64, u64>}::bitor_assign"]
def core.ops.bit.BitOrAssignU64.bitor_assign (x y : U64) : Result U64 := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<u64, u64>"]
def core.ops.bit.BitOrAssignU64 : core.ops.bit.BitOrAssign U64 U64 := {
  bitor_assign := core.ops.bit.BitOrAssignU64.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignU64.bitor_assign_eq (x y : U64) :
    core.ops.bit.BitOrAssignU64.bitor_assign x y = ok (x ||| y) := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<u128, usize, u128>}::shl"]
def core.ops.bit.ShlU128Usize.shl (x : U128) (n : Usize) : Result U128 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<u128, usize, u128>"]
def core.ops.bit.ShlU128Usize : core.ops.bit.Shl U128 Usize U128 := {
  shl := core.ops.bit.ShlU128Usize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlU128Usize.shl_eq (x : U128) (n : Usize) :
    core.ops.bit.ShlU128Usize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<u128, usize, u128>}::shr"]
def core.ops.bit.ShrU128Usize.shr (x : U128) (n : Usize) : Result U128 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<u128, usize, u128>"]
def core.ops.bit.ShrU128Usize : core.ops.bit.Shr U128 Usize U128 := {
  shr := core.ops.bit.ShrU128Usize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrU128Usize.shr_eq (x : U128) (n : Usize) :
    core.ops.bit.ShrU128Usize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<u128, u128>}::bitor_assign"]
def core.ops.bit.BitOrAssignU128.bitor_assign (x y : U128) : Result U128 := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<u128, u128>"]
def core.ops.bit.BitOrAssignU128 : core.ops.bit.BitOrAssign U128 U128 := {
  bitor_assign := core.ops.bit.BitOrAssignU128.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignU128.bitor_assign_eq (x y : U128) :
    core.ops.bit.BitOrAssignU128.bitor_assign x y = ok (x ||| y) := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<usize, usize, usize>}::shl"]
def core.ops.bit.ShlUsizeUsize.shl (x : Usize) (n : Usize) : Result Usize := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<usize, usize, usize>"]
def core.ops.bit.ShlUsizeUsize : core.ops.bit.Shl Usize Usize Usize := {
  shl := core.ops.bit.ShlUsizeUsize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlUsizeUsize.shl_eq (x : Usize) (n : Usize) :
    core.ops.bit.ShlUsizeUsize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<usize, usize, usize>}::shr"]
def core.ops.bit.ShrUsizeUsize.shr (x : Usize) (n : Usize) : Result Usize := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<usize, usize, usize>"]
def core.ops.bit.ShrUsizeUsize : core.ops.bit.Shr Usize Usize Usize := {
  shr := core.ops.bit.ShrUsizeUsize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrUsizeUsize.shr_eq (x : Usize) (n : Usize) :
    core.ops.bit.ShrUsizeUsize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<usize, usize>}::bitor_assign"]
def core.ops.bit.BitOrAssignUsize.bitor_assign (x y : Usize) : Result Usize := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<usize, usize>"]
def core.ops.bit.BitOrAssignUsize : core.ops.bit.BitOrAssign Usize Usize := {
  bitor_assign := core.ops.bit.BitOrAssignUsize.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignUsize.bitor_assign_eq (x y : Usize) :
    core.ops.bit.BitOrAssignUsize.bitor_assign x y = ok (x ||| y) := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<i8, usize, i8>}::shl"]
def core.ops.bit.ShlI8Usize.shl (x : I8) (n : Usize) : Result I8 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<i8, usize, i8>"]
def core.ops.bit.ShlI8Usize : core.ops.bit.Shl I8 Usize I8 := {
  shl := core.ops.bit.ShlI8Usize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlI8Usize.shl_eq (x : I8) (n : Usize) :
    core.ops.bit.ShlI8Usize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<i8, usize, i8>}::shr"]
def core.ops.bit.ShrI8Usize.shr (x : I8) (n : Usize) : Result I8 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<i8, usize, i8>"]
def core.ops.bit.ShrI8Usize : core.ops.bit.Shr I8 Usize I8 := {
  shr := core.ops.bit.ShrI8Usize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrI8Usize.shr_eq (x : I8) (n : Usize) :
    core.ops.bit.ShrI8Usize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<i8, i8>}::bitor_assign"]
def core.ops.bit.BitOrAssignI8.bitor_assign (x y : I8) : Result I8 := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<i8, i8>"]
def core.ops.bit.BitOrAssignI8 : core.ops.bit.BitOrAssign I8 I8 := {
  bitor_assign := core.ops.bit.BitOrAssignI8.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignI8.bitor_assign_eq (x y : I8) :
    core.ops.bit.BitOrAssignI8.bitor_assign x y = ok (x ||| y) := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<i16, usize, i16>}::shl"]
def core.ops.bit.ShlI16Usize.shl (x : I16) (n : Usize) : Result I16 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<i16, usize, i16>"]
def core.ops.bit.ShlI16Usize : core.ops.bit.Shl I16 Usize I16 := {
  shl := core.ops.bit.ShlI16Usize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlI16Usize.shl_eq (x : I16) (n : Usize) :
    core.ops.bit.ShlI16Usize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<i16, usize, i16>}::shr"]
def core.ops.bit.ShrI16Usize.shr (x : I16) (n : Usize) : Result I16 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<i16, usize, i16>"]
def core.ops.bit.ShrI16Usize : core.ops.bit.Shr I16 Usize I16 := {
  shr := core.ops.bit.ShrI16Usize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrI16Usize.shr_eq (x : I16) (n : Usize) :
    core.ops.bit.ShrI16Usize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<i16, i16>}::bitor_assign"]
def core.ops.bit.BitOrAssignI16.bitor_assign (x y : I16) : Result I16 := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<i16, i16>"]
def core.ops.bit.BitOrAssignI16 : core.ops.bit.BitOrAssign I16 I16 := {
  bitor_assign := core.ops.bit.BitOrAssignI16.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignI16.bitor_assign_eq (x y : I16) :
    core.ops.bit.BitOrAssignI16.bitor_assign x y = ok (x ||| y) := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<i32, usize, i32>}::shl"]
def core.ops.bit.ShlI32Usize.shl (x : I32) (n : Usize) : Result I32 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<i32, usize, i32>"]
def core.ops.bit.ShlI32Usize : core.ops.bit.Shl I32 Usize I32 := {
  shl := core.ops.bit.ShlI32Usize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlI32Usize.shl_eq (x : I32) (n : Usize) :
    core.ops.bit.ShlI32Usize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<i32, usize, i32>}::shr"]
def core.ops.bit.ShrI32Usize.shr (x : I32) (n : Usize) : Result I32 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<i32, usize, i32>"]
def core.ops.bit.ShrI32Usize : core.ops.bit.Shr I32 Usize I32 := {
  shr := core.ops.bit.ShrI32Usize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrI32Usize.shr_eq (x : I32) (n : Usize) :
    core.ops.bit.ShrI32Usize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<i32, i32>}::bitor_assign"]
def core.ops.bit.BitOrAssignI32.bitor_assign (x y : I32) : Result I32 := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<i32, i32>"]
def core.ops.bit.BitOrAssignI32 : core.ops.bit.BitOrAssign I32 I32 := {
  bitor_assign := core.ops.bit.BitOrAssignI32.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignI32.bitor_assign_eq (x y : I32) :
    core.ops.bit.BitOrAssignI32.bitor_assign x y = ok (x ||| y) := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<i64, usize, i64>}::shl"]
def core.ops.bit.ShlI64Usize.shl (x : I64) (n : Usize) : Result I64 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<i64, usize, i64>"]
def core.ops.bit.ShlI64Usize : core.ops.bit.Shl I64 Usize I64 := {
  shl := core.ops.bit.ShlI64Usize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlI64Usize.shl_eq (x : I64) (n : Usize) :
    core.ops.bit.ShlI64Usize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<i64, usize, i64>}::shr"]
def core.ops.bit.ShrI64Usize.shr (x : I64) (n : Usize) : Result I64 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<i64, usize, i64>"]
def core.ops.bit.ShrI64Usize : core.ops.bit.Shr I64 Usize I64 := {
  shr := core.ops.bit.ShrI64Usize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrI64Usize.shr_eq (x : I64) (n : Usize) :
    core.ops.bit.ShrI64Usize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<i64, i64>}::bitor_assign"]
def core.ops.bit.BitOrAssignI64.bitor_assign (x y : I64) : Result I64 := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<i64, i64>"]
def core.ops.bit.BitOrAssignI64 : core.ops.bit.BitOrAssign I64 I64 := {
  bitor_assign := core.ops.bit.BitOrAssignI64.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignI64.bitor_assign_eq (x y : I64) :
    core.ops.bit.BitOrAssignI64.bitor_assign x y = ok (x ||| y) := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<i128, usize, i128>}::shl"]
def core.ops.bit.ShlI128Usize.shl (x : I128) (n : Usize) : Result I128 := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<i128, usize, i128>"]
def core.ops.bit.ShlI128Usize : core.ops.bit.Shl I128 Usize I128 := {
  shl := core.ops.bit.ShlI128Usize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlI128Usize.shl_eq (x : I128) (n : Usize) :
    core.ops.bit.ShlI128Usize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<i128, usize, i128>}::shr"]
def core.ops.bit.ShrI128Usize.shr (x : I128) (n : Usize) : Result I128 := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<i128, usize, i128>"]
def core.ops.bit.ShrI128Usize : core.ops.bit.Shr I128 Usize I128 := {
  shr := core.ops.bit.ShrI128Usize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrI128Usize.shr_eq (x : I128) (n : Usize) :
    core.ops.bit.ShrI128Usize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<i128, i128>}::bitor_assign"]
def core.ops.bit.BitOrAssignI128.bitor_assign (x y : I128) : Result I128 := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<i128, i128>"]
def core.ops.bit.BitOrAssignI128 : core.ops.bit.BitOrAssign I128 I128 := {
  bitor_assign := core.ops.bit.BitOrAssignI128.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignI128.bitor_assign_eq (x y : I128) :
    core.ops.bit.BitOrAssignI128.bitor_assign x y = ok (x ||| y) := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shl<isize, usize, isize>}::shl"]
def core.ops.bit.ShlIsizeUsize.shl (x : Isize) (n : Usize) : Result Isize := x <<< n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shl<isize, usize, isize>"]
def core.ops.bit.ShlIsizeUsize : core.ops.bit.Shl Isize Usize Isize := {
  shl := core.ops.bit.ShlIsizeUsize.shl
}

@[simp, step_simps]
theorem core.ops.bit.ShlIsizeUsize.shl_eq (x : Isize) (n : Usize) :
    core.ops.bit.ShlIsizeUsize.shl x n = x <<< n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::Shr<isize, usize, isize>}::shr"]
def core.ops.bit.ShrIsizeUsize.shr (x : Isize) (n : Usize) : Result Isize := x >>> n

@[expose, reducible, rust_trait_impl "core::ops::bit::Shr<isize, usize, isize>"]
def core.ops.bit.ShrIsizeUsize : core.ops.bit.Shr Isize Usize Isize := {
  shr := core.ops.bit.ShrIsizeUsize.shr
}

@[simp, step_simps]
theorem core.ops.bit.ShrIsizeUsize.shr_eq (x : Isize) (n : Usize) :
    core.ops.bit.ShrIsizeUsize.shr x n = x >>> n := rfl

@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitOrAssign<isize, isize>}::bitor_assign"]
def core.ops.bit.BitOrAssignIsize.bitor_assign (x y : Isize) : Result Isize := ok (x ||| y)

@[expose, reducible, rust_trait_impl "core::ops::bit::BitOrAssign<isize, isize>"]
def core.ops.bit.BitOrAssignIsize : core.ops.bit.BitOrAssign Isize Isize := {
  bitor_assign := core.ops.bit.BitOrAssignIsize.bitor_assign
}

@[simp, step_simps]
theorem core.ops.bit.BitOrAssignIsize.bitor_assign_eq (x y : Isize) :
    core.ops.bit.BitOrAssignIsize.bitor_assign x y = ok (x ||| y) := rfl

end Aeneas.Std

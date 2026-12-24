module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public import Aeneas.Std.Scalar.Notations
public import Aeneas.Std.Scalar.Bitwise
public import Aeneas.Std.Scalar.Ops
public section

/-! # Rounding, distances and trailing zeros of `usize` -/

namespace Aeneas.Std

open Result

/-- `usize::next_power_of_two`
(<https://doc.rust-lang.org/std/primitive.usize.html#method.next_power_of_two>): the smallest power
of two greater than or equal to `x`. Like the other arithmetic operations, it fails on overflow,
which is what Rust does when overflow checks are enabled. -/
@[expose, rust_fun "core::num::{usize}::next_power_of_two"]
def core.num.Usize.next_power_of_two (x : Usize) : Result Usize :=
  UScalar.tryMk .Usize x.val.nextPowerOfTwo

/-- `usize::next_multiple_of`
(<https://doc.rust-lang.org/std/primitive.usize.html#method.next_multiple_of>): the smallest multiple
of `m` greater than or equal to `x`. Panics if `m` is zero, and fails on overflow. -/
@[expose, rust_fun "core::num::{usize}::next_multiple_of"]
def core.num.Usize.next_multiple_of (x m : Usize) : Result Usize :=
  if m.val = 0 then fail .panic
  else if x.val % m.val = 0 then ok x
  else UScalar.tryMk .Usize (x.val + (m.val - x.val % m.val))

/-- `usize::abs_diff` (<https://doc.rust-lang.org/std/primitive.usize.html#method.abs_diff>). -/
@[expose, rust_fun "core::num::{usize}::abs_diff"]
def core.num.Usize.abs_diff (x y : Usize) : Result Usize :=
  if x.val < y.val then y - x else x - y

/-- `usize::trailing_zeros`
(<https://doc.rust-lang.org/std/primitive.usize.html#method.trailing_zeros>): the position of the
lowest set bit, or the number of bits if `x` is zero. -/
@[expose, rust_fun "core::num::{usize}::trailing_zeros"]
def core.num.Usize.trailing_zeros (x : Usize) : Result U32 :=
  let bits := UScalarTy.Usize.numBits
  UScalar.tryMk .U32 (((List.range bits).find? (fun i => x.val.testBit i)).getD bits)

/-- `u64::trailing_zeros`
(<https://doc.rust-lang.org/std/primitive.u64.html#method.trailing_zeros>): the position of the
lowest set bit, or 64 if `x` is zero. -/
@[expose, rust_fun "core::num::{u64}::trailing_zeros"]
def core.num.U64.trailing_zeros (x : U64) : Result U32 :=
  UScalar.tryMk .U32 (((List.range 64).find? (fun i => x.val.testBit i)).getD 64)

/-- `u64::trailing_ones`
(<https://doc.rust-lang.org/std/primitive.u64.html#method.trailing_ones>): the position of the
lowest bit that is not set, or 64 if every bit is set. -/
@[expose, rust_fun "core::num::{u64}::trailing_ones"]
def core.num.U64.trailing_ones (x : U64) : Result U32 :=
  UScalar.tryMk .U32 (((List.range 64).find? (fun i => !x.val.testBit i)).getD 64)

/-- `u64::count_ones`
(<https://doc.rust-lang.org/std/primitive.u64.html#method.count_ones>): the number of set bits. -/
@[expose, rust_fun "core::num::{u64}::count_ones"]
def core.num.U64.count_ones (x : U64) : Result U32 :=
  UScalar.tryMk .U32 ((List.range 64).countP (fun i => x.val.testBit i))

/-- `u64::ilog2` (<https://doc.rust-lang.org/std/primitive.u64.html#method.ilog2>): the base 2
logarithm of `x`, rounded down. It panics if `x` is zero. -/
@[expose, rust_fun "core::num::{u64}::ilog2"]
def core.num.U64.ilog2 (x : U64) : Result U32 :=
  if x.val = 0 then fail .panic else UScalar.tryMk .U32 x.val.log2

/-- `impl BitXorAssign<&u8> for u8`: `x ^= &y`. -/
@[expose, rust_fun "core::ops::bit::{core::ops::bit::BitXorAssign<u8, &'0 u8>}::bitxor_assign"]
def U8.Insts.CoreOpsBitBitXorAssignShared0U8.bitxor_assign (x y : U8) : Result U8 :=
  ok (x ^^^ y)

end Aeneas.Std

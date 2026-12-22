module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public import Aeneas.Std.WP
public section

namespace Aeneas.Std

open ScalarElab Result Error WP

/-!
# Trailing zeros and integer logarithms
-/

/-- The number of trailing zeros of a natural number, at most `w`. -/
@[expose]
def Nat.trailingZeros : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, x => if x % 2 = 0 then Nat.trailingZeros w (x / 2) + 1 else 0

#guard Nat.trailingZeros 16 0 = 16
#guard Nat.trailingZeros 16 1 = 0
#guard Nat.trailingZeros 32 12 = 2
#guard Nat.trailingZeros 32 (2 ^ 31) = 31

@[expose, step_pure_def, rust_fun "core::num::{u8}::trailing_zeros" -canFail]
def core.num.U8.trailing_zeros (x : U8) : U32 :=
  ⟨ Nat.trailingZeros U8.numBits x.val ⟩

@[expose, step_pure_def, rust_fun "core::num::{u16}::trailing_zeros" -canFail]
def core.num.U16.trailing_zeros (x : U16) : U32 :=
  ⟨ Nat.trailingZeros U16.numBits x.val ⟩

@[expose, step_pure_def, rust_fun "core::num::{u32}::trailing_zeros" -canFail]
def core.num.U32.trailing_zeros (x : U32) : U32 :=
  ⟨ Nat.trailingZeros U32.numBits x.val ⟩

@[expose, step_pure_def, rust_fun "core::num::{u64}::trailing_zeros" -canFail]
def core.num.U64.trailing_zeros (x : U64) : U32 :=
  ⟨ Nat.trailingZeros U64.numBits x.val ⟩

@[expose, step_pure_def, rust_fun "core::num::{u128}::trailing_zeros" -canFail]
def core.num.U128.trailing_zeros (x : U128) : U32 :=
  ⟨ Nat.trailingZeros U128.numBits x.val ⟩

@[expose, step_pure_def, rust_fun "core::num::{usize}::trailing_zeros" -canFail]
def core.num.Usize.trailing_zeros (x : Usize) : U32 :=
  ⟨ Nat.trailingZeros Usize.numBits x.val ⟩

/-- `ilog2` panics on zero. -/
@[expose, rust_fun "core::num::{u8}::ilog2"]
def core.num.U8.ilog2 (x : U8) : Result U32 :=
  if x.val = 0 then fail .panic else ok ⟨ Nat.log2 x.val ⟩

/-- `ilog2` panics on zero. -/
@[expose, rust_fun "core::num::{u16}::ilog2"]
def core.num.U16.ilog2 (x : U16) : Result U32 :=
  if x.val = 0 then fail .panic else ok ⟨ Nat.log2 x.val ⟩

/-- `ilog2` panics on zero. -/
@[expose, rust_fun "core::num::{u32}::ilog2"]
def core.num.U32.ilog2 (x : U32) : Result U32 :=
  if x.val = 0 then fail .panic else ok ⟨ Nat.log2 x.val ⟩

/-- `ilog2` panics on zero. -/
@[expose, rust_fun "core::num::{u64}::ilog2"]
def core.num.U64.ilog2 (x : U64) : Result U32 :=
  if x.val = 0 then fail .panic else ok ⟨ Nat.log2 x.val ⟩

/-- `ilog2` panics on zero. -/
@[expose, rust_fun "core::num::{u128}::ilog2"]
def core.num.U128.ilog2 (x : U128) : Result U32 :=
  if x.val = 0 then fail .panic else ok ⟨ Nat.log2 x.val ⟩

/-- `ilog2` panics on zero. -/
@[expose, rust_fun "core::num::{usize}::ilog2"]
def core.num.Usize.ilog2 (x : Usize) : Result U32 :=
  if x.val = 0 then fail .panic else ok ⟨ Nat.log2 x.val ⟩

end Aeneas.Std

module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public import Aeneas.Tactic.Solver.ScalarTac
public section

namespace Aeneas.Std

open Result Error ScalarElab

/-! ## `{u8,...,usize,i8,...,isize}::abs_diff`

Rust defines `abs_diff` on every integer type
(<https://doc.rust-lang.org/std/primitive.u32.html#method.abs_diff>,
<https://doc.rust-lang.org/std/primitive.i32.html#method.abs_diff>). It returns `|self - other|`
as the unsigned integer of the same width, and never overflows nor panics: the standard library
computes `other - self` or `self - other` (wrapping, through the unsigned type, for the signed
integers), whichever is nonnegative. The models compute this difference directly. -/

/-- Model of `abs_diff` for every unsigned width. -/
@[expose] def UScalar.abs_diff {ty : UScalarTy} (x y : UScalar ty) : UScalar ty :=
  if x.val < y.val then UScalar.ofNatCore (y.val - x.val) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.hBounds)
  else UScalar.ofNatCore (x.val - y.val) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.hBounds)

/-- Model of `abs_diff` for every signed width. The result has the unsigned type `uty` of the
    same width (`IScalar.abs_diff_val` needs `uty.numBits = ity.numBits`). -/
@[expose] def IScalar.abs_diff {ity : IScalarTy} {uty : UScalarTy} (x y : IScalar ity) :
    UScalar uty :=
  ⟨ BitVec.ofNat uty.numBits
      (if x.val < y.val then (y.val - x.val).toNat else (x.val - y.val).toNat) ⟩

@[expose, rust_fun "core::num::{u8}::abs_diff" (canFail := false)]
def core.num.U8.abs_diff (x y : U8) : U8 := UScalar.abs_diff x y

@[expose, rust_fun "core::num::{u16}::abs_diff" (canFail := false)]
def core.num.U16.abs_diff (x y : U16) : U16 := UScalar.abs_diff x y

@[expose, rust_fun "core::num::{u32}::abs_diff" (canFail := false)]
def core.num.U32.abs_diff (x y : U32) : U32 := UScalar.abs_diff x y

@[expose, rust_fun "core::num::{u64}::abs_diff" (canFail := false)]
def core.num.U64.abs_diff (x y : U64) : U64 := UScalar.abs_diff x y

@[expose, rust_fun "core::num::{u128}::abs_diff" (canFail := false)]
def core.num.U128.abs_diff (x y : U128) : U128 := UScalar.abs_diff x y

@[expose, rust_fun "core::num::{usize}::abs_diff" (canFail := false)]
def core.num.Usize.abs_diff (x y : Usize) : Usize := UScalar.abs_diff x y

@[expose, rust_fun "core::num::{i8}::abs_diff" (canFail := false)]
def core.num.I8.abs_diff (x y : I8) : U8 := IScalar.abs_diff x y

@[expose, rust_fun "core::num::{i16}::abs_diff" (canFail := false)]
def core.num.I16.abs_diff (x y : I16) : U16 := IScalar.abs_diff x y

@[expose, rust_fun "core::num::{i32}::abs_diff" (canFail := false)]
def core.num.I32.abs_diff (x y : I32) : U32 := IScalar.abs_diff x y

@[expose, rust_fun "core::num::{i64}::abs_diff" (canFail := false)]
def core.num.I64.abs_diff (x y : I64) : U64 := IScalar.abs_diff x y

@[expose, rust_fun "core::num::{i128}::abs_diff" (canFail := false)]
def core.num.I128.abs_diff (x y : I128) : U128 := IScalar.abs_diff x y

@[expose, rust_fun "core::num::{isize}::abs_diff" (canFail := false)]
def core.num.Isize.abs_diff (x y : Isize) : Usize := IScalar.abs_diff x y

theorem UScalar.abs_diff_val {ty : UScalarTy} (x y : UScalar ty) :
    (UScalar.abs_diff x y).val = if x.val < y.val then y.val - x.val else x.val - y.val := by
  unfold UScalar.abs_diff
  split
  · simp only [UScalar.ofNatCore_val_eq]
  · simp only [UScalar.ofNatCore_val_eq]

theorem IScalar.abs_diff_val {ity : IScalarTy} {uty : UScalarTy} (x y : IScalar ity)
    (h : uty.numBits = ity.numBits) :
    (IScalar.abs_diff (uty := uty) x y).val =
      if x.val < y.val then (y.val - x.val).toNat else (x.val - y.val).toNat := by
  have hx := x.hBounds
  have hy := y.hBounds
  have hn := ity.numBits_nonzero
  have hpow : (2 : Int) ^ ity.numBits = 2 * 2 ^ (ity.numBits - 1) := by
    rw [← Int.pow_succ']; congr 1; agrind
  have hpow' : ((2 ^ uty.numBits : Nat) : Int) = 2 ^ ity.numBits := by
    rw [h]; simp
  simp only [IScalar.abs_diff, UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  split
  · agrind
  · agrind

theorem IScalar.abs_diff_val_toNat {ity : IScalarTy} {uty : UScalarTy} (x y : IScalar ity)
    (h : uty.numBits = ity.numBits) :
    (IScalar.abs_diff (uty := uty) x y).val =
      (if x.val < y.val then y.val - x.val else x.val - y.val).toNat := by
  rw [IScalar.abs_diff_val x y h]
  split
  · rfl
  · rfl

uscalar
/-- `core::num::{u8,...,usize}::abs_diff`: `|x - y|`. -/
@[simp, step_pure core.num.«%S».abs_diff x y]
theorem core.num.«%S».abs_diff.spec (x y : «%S») :
    (core.num.«%S».abs_diff x y).val = if x.val < y.val then y.val - x.val else x.val - y.val :=
  UScalar.abs_diff_val x y

/-- `core::num::{i8}::abs_diff`: `|x - y|`. -/
@[simp, step_pure core.num.I8.abs_diff x y]
theorem core.num.I8.abs_diff.spec (x y : I8) :
    (core.num.I8.abs_diff x y).val =
      (if x.val < y.val then y.val - x.val else x.val - y.val).toNat :=
  IScalar.abs_diff_val_toNat x y rfl

/-- `core::num::{i16}::abs_diff`: `|x - y|`. -/
@[simp, step_pure core.num.I16.abs_diff x y]
theorem core.num.I16.abs_diff.spec (x y : I16) :
    (core.num.I16.abs_diff x y).val =
      (if x.val < y.val then y.val - x.val else x.val - y.val).toNat :=
  IScalar.abs_diff_val_toNat x y rfl

/-- `core::num::{i32}::abs_diff`: `|x - y|`. -/
@[simp, step_pure core.num.I32.abs_diff x y]
theorem core.num.I32.abs_diff.spec (x y : I32) :
    (core.num.I32.abs_diff x y).val =
      (if x.val < y.val then y.val - x.val else x.val - y.val).toNat :=
  IScalar.abs_diff_val_toNat x y rfl

/-- `core::num::{i64}::abs_diff`: `|x - y|`. -/
@[simp, step_pure core.num.I64.abs_diff x y]
theorem core.num.I64.abs_diff.spec (x y : I64) :
    (core.num.I64.abs_diff x y).val =
      (if x.val < y.val then y.val - x.val else x.val - y.val).toNat :=
  IScalar.abs_diff_val_toNat x y rfl

/-- `core::num::{i128}::abs_diff`: `|x - y|`. -/
@[simp, step_pure core.num.I128.abs_diff x y]
theorem core.num.I128.abs_diff.spec (x y : I128) :
    (core.num.I128.abs_diff x y).val =
      (if x.val < y.val then y.val - x.val else x.val - y.val).toNat :=
  IScalar.abs_diff_val_toNat x y rfl

/-- `core::num::{isize}::abs_diff`: `|x - y|`. -/
@[simp, step_pure core.num.Isize.abs_diff x y]
theorem core.num.Isize.abs_diff.spec (x y : Isize) :
    (core.num.Isize.abs_diff x y).val =
      (if x.val < y.val then y.val - x.val else x.val - y.val).toNat :=
  IScalar.abs_diff_val_toNat x y rfl

end Aeneas.Std

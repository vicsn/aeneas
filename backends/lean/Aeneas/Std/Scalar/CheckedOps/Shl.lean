module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public import Aeneas.Std.Scalar.Bitwise
import Aeneas.Std.Scalar.Notations
public section

namespace Aeneas.Std

open Result Error ScalarElab

/-!
# Checked Shl

Checked shift left: `x << s`, or `None` if `s` is at least the number of bits of the type
(<https://doc.rust-lang.org/std/primitive.u64.html#method.checked_shl>). The bits shifted out are
lost, as for `<<`.
-/

@[expose] def UScalar.checked_shl {ty} (x : UScalar ty) (s : U32) : Option (UScalar ty) :=
  if s.val < ty.numBits then some ⟨ x.bv.shiftLeft s.val ⟩ else none

/- [core::num::{_}::checked_shl] -/
uscalar @[expose]
def core.num.«%S».checked_shl : «%S» → U32 → Option «%S» := @UScalar.checked_shl UScalarTy.«%S»

attribute [rust_fun "core::num::{u8}::checked_shl" -canFail] core.num.U8.checked_shl
attribute [rust_fun "core::num::{u16}::checked_shl" -canFail] core.num.U16.checked_shl
attribute [rust_fun "core::num::{u32}::checked_shl" -canFail] core.num.U32.checked_shl
attribute [rust_fun "core::num::{u64}::checked_shl" -canFail] core.num.U64.checked_shl
attribute [rust_fun "core::num::{u128}::checked_shl" -canFail] core.num.U128.checked_shl
attribute [rust_fun "core::num::{usize}::checked_shl" -canFail] core.num.Usize.checked_shl

theorem UScalar.checked_shl_bv_spec {ty} (x : UScalar ty) (s : U32) :
  match UScalar.checked_shl x s with
  | some z => s.val < ty.numBits ∧ z.val = (x.val <<< s.val) % UScalar.size ty ∧
    z.bv = x.bv <<< s.val
  | none => ty.numBits ≤ s.val := by
  unfold checked_shl
  by_cases h : s.val < ty.numBits
  · simp only [h, ↓reduceIte, true_and]
    refine ⟨?_, rfl⟩
    simp only [BitVec.shiftLeft_eq, val, UScalar.size]
    simp only [bv_toNat, BitVec.toNat_shiftLeft]
  · simp only [h, ↓reduceIte]
    omega

uscalar @[step_pure core.num.«%S».checked_shl x s]
theorem core.num.«%S».checked_shl_bv_spec (x : «%S») (s : U32) :
  match core.num.«%S».checked_shl x s with
  | some z => s.val < %BitWidth ∧ z.val = (x.val <<< s.val) % «%S».size ∧ z.bv = x.bv <<< s.val
  | none => %BitWidth ≤ s.val := by
  have := UScalar.checked_shl_bv_spec x s
  simp only [core.num.«%S».checked_shl]
  split at this <;> simp_all [«%S».size, «%S».numBits, «%S».bv]

example : core.num.U64.checked_shl 1#u64 3#u32 = some 8#u64 := by decide
example : core.num.U64.checked_shl 1#u64 63#u32 = some 9223372036854775808#u64 := by decide
example : core.num.U64.checked_shl 1#u64 64#u32 = none := by decide
example : core.num.U8.checked_shl 0x10#u8 4#u32 = some 0#u8 := by decide
example : core.num.U8.checked_shl 0x10#u8 129#u32 = none := by decide

end Aeneas.Std

module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public import Aeneas.Tactic.Solver.ScalarTac
public section

namespace Aeneas.Std

open Result Error ScalarElab

/-!
# Saturating Operations
-/

/-!
Saturating add: unsigned
-/
def UScalar.saturating_add {ty : UScalarTy} (x y : UScalar ty) : UScalar ty :=
  ⟨ BitVec.ofNat _ (Min.min (UScalar.max ty) (x.val + y.val)) ⟩

/- [core::num::{u8}::saturating_add] -/
uscalar def core.num.«%S».saturating_add := @UScalar.saturating_add UScalarTy.«%S»

/-!
Saturating add: signed
-/
def IScalar.saturating_add {ty : IScalarTy} (x y : IScalar ty) : IScalar ty :=
  ⟨ BitVec.ofInt _ (Max.max (IScalar.min ty) (Min.min (IScalar.max ty) (x.val + y.val))) ⟩

/- [core::num::{i8}::saturating_add] -/
iscalar def core.num.«%S».saturating_add := @IScalar.saturating_add IScalarTy.«%S»

/-!
Saturating sub: unsigned
-/
def UScalar.saturating_sub {ty : UScalarTy} (x y : UScalar ty) : UScalar ty :=
  ⟨ BitVec.ofNat _ (Max.max 0 (x.val - y.val)) ⟩

/- [core::num::{u8}::saturating_sub] -/
uscalar def core.num.«%S».saturating_sub := @UScalar.saturating_sub UScalarTy.«%S»

/-!
Saturating sub: signed
-/
def IScalar.saturating_sub {ty : IScalarTy} (x y : IScalar ty) : IScalar ty :=
  ⟨ BitVec.ofInt _ (Max.max (IScalar.min ty) (Min.min (IScalar.max ty) (x.val - y.val))) ⟩

/- [core::num::{i8}::saturating_sub] -/
iscalar def core.num.«%S».saturating_sub := @IScalar.saturating_sub IScalarTy.«%S»

/-!
# Saturating Operations: Theorems
-/

theorem UScalar.saturating_add_val {ty : UScalarTy} (x y : UScalar ty) :
    (UScalar.saturating_add x y).val = Min.min (UScalar.max ty) (x.val + y.val) := by
  have : Min.min (UScalar.max ty) (x.val + y.val) < 2 ^ ty.numBits := by
    have : UScalar.max ty < 2 ^ ty.numBits := by
      have := Nat.one_le_two_pow (n := ty.numBits)
      simp only [UScalar.max]
      omega
    omega
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt this

uscalar @[step_pure core.num.«%S».saturating_add x y]
theorem core.num.«%S».saturating_add_val_spec (x y : «%S») :
    (core.num.«%S».saturating_add x y).val = Min.min «%S».max (x.val + y.val) := by
  simp only [core.num.«%S».saturating_add, UScalar.saturating_add_val]
  simp [UScalar.max, «%S».max, «%S».numBits]

theorem UScalar.saturating_sub_val {ty : UScalarTy} (x y : UScalar ty) :
    (UScalar.saturating_sub x y).val = x.val - y.val := by
  have : x.val - y.val < 2 ^ ty.numBits := by
    have := x.hBounds
    omega
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt this

uscalar @[step_pure core.num.«%S».saturating_sub x y]
theorem core.num.«%S».saturating_sub_val_spec (x y : «%S») :
    (core.num.«%S».saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.«%S».saturating_sub, UScalar.saturating_sub_val]

end Aeneas.Std

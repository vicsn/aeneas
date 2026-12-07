module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public import Aeneas.Tactic.Solver.ScalarTac
import all Init.Data.Nat.Power2.Basic
public section

namespace Aeneas.Std

open Result Error ScalarElab Lean Meta

/-! ## `{u8,...,usize}::next_power_of_two` and `checked_next_power_of_two`

Rust defines both on the unsigned integers
(<https://doc.rust-lang.org/std/primitive.u32.html#method.next_power_of_two>,
<https://doc.rust-lang.org/std/primitive.u32.html#method.checked_next_power_of_two>).
`next_power_of_two` returns the smallest power of two greater than or equal to `self` (so `1`
for `0`). When this power doesn't fit in the type, it panics in debug mode and returns `0` in
release mode: like the arithmetic operators, the model fails. `checked_next_power_of_two` returns
`None` instead. Both models use `Nat.nextPowerOfTwo`. -/

/-- `n.nextPowerOfTwo = 2 ^ k` when `2 ^ k` is the least power of two `≥ n`. -/
theorem Nat.nextPowerOfTwo_eq_pow {n k : Nat} (h1 : n ≤ 2 ^ k) (h2 : k = 0 ∨ 2 ^ (k - 1) < n) :
    n.nextPowerOfTwo = 2 ^ k := by
  rw [Nat.nextPowerOfTwo_eq_iff]
  refine ⟨h1, ⟨k, rfl⟩, ?_⟩
  rintro m hm ⟨j, rfl⟩
  apply Nat.pow_le_pow_right (by decide)
  rcases h2 with h2 | h2
  · simp [h2]
  · have : 2 ^ (k - 1) < 2 ^ j := Nat.lt_of_lt_of_le h2 hm
    have := (Nat.pow_lt_pow_iff_right (by decide)).1 this
    agrind

theorem Nat.nextPowerOfTwo_eq_pow_of_ble {n k : Nat} (h1 : Nat.ble n (2 ^ k) = true)
    (h2 : (k == 0 || Nat.blt (2 ^ (k - 1)) n) = true) : n.nextPowerOfTwo = 2 ^ k := by
  apply Nat.nextPowerOfTwo_eq_pow
  · exact Nat.le_of_ble_eq_true h1
  · simp only [Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at h2
    exact h2

/-- Evaluates `Nat.nextPowerOfTwo n` when `n` is a literal. -/
simproc reduceNextPowerOfTwo (Nat.nextPowerOfTwo _) := fun e => do
  let_expr Nat.nextPowerOfTwo n ← e | return .continue
  let some nv ← Nat.fromExpr? n | return .continue
  let k := (List.range (nv.log2 + 2)).find? (fun k => nv ≤ 2 ^ k) |>.getD 0
  let kE := mkNatLit k
  let rhs := mkNatLit (2 ^ k)
  let proof := mkApp4 (mkConst ``Nat.nextPowerOfTwo_eq_pow_of_ble) n kE
    (← mkEqRefl (mkConst ``Bool.true)) (← mkEqRefl (mkConst ``Bool.true))
  return .visit { expr := rhs, proof? := some proof }

#guard Nat.nextPowerOfTwo 0 = 1
#guard Nat.nextPowerOfTwo 3 = 4

example : Nat.nextPowerOfTwo 0 = 1 := by simp
example : Nat.nextPowerOfTwo 3 = 4 := by simp
example : Nat.nextPowerOfTwo 128 = 128 := by simp
example : Nat.nextPowerOfTwo 4000000000 = 4294967296 := by simp

theorem Nat.nextPowerOfTwo_le_pow {n w : Nat} (h : n ≤ 2 ^ w) : n.nextPowerOfTwo ≤ 2 ^ w :=
  Nat.nextPowerOfTwo_le h ⟨w, rfl⟩

/-- Model of `next_power_of_two` for every unsigned width. -/
@[expose] def UScalar.next_power_of_two {ty : UScalarTy} (x : UScalar ty) : Result (UScalar ty) :=
  if h : x.val.nextPowerOfTwo < 2 ^ ty.numBits then ok (UScalar.ofNatCore _ h)
  else fail integerOverflow

/-- Model of `checked_next_power_of_two` for every unsigned width. -/
@[expose] def UScalar.checked_next_power_of_two {ty : UScalarTy} (x : UScalar ty) :
    Option (UScalar ty) :=
  if h : x.val.nextPowerOfTwo < 2 ^ ty.numBits then some (UScalar.ofNatCore _ h) else none

@[expose, rust_fun "core::num::{u8}::next_power_of_two"]
def core.num.U8.next_power_of_two (x : U8) : Result U8 := UScalar.next_power_of_two x

@[expose, rust_fun "core::num::{u8}::checked_next_power_of_two" (canFail := false)]
def core.num.U8.checked_next_power_of_two (x : U8) : Option U8 :=
  UScalar.checked_next_power_of_two x

@[expose, rust_fun "core::num::{u16}::next_power_of_two"]
def core.num.U16.next_power_of_two (x : U16) : Result U16 := UScalar.next_power_of_two x

@[expose, rust_fun "core::num::{u16}::checked_next_power_of_two" (canFail := false)]
def core.num.U16.checked_next_power_of_two (x : U16) : Option U16 :=
  UScalar.checked_next_power_of_two x

@[expose, rust_fun "core::num::{u32}::next_power_of_two"]
def core.num.U32.next_power_of_two (x : U32) : Result U32 := UScalar.next_power_of_two x

@[expose, rust_fun "core::num::{u32}::checked_next_power_of_two" (canFail := false)]
def core.num.U32.checked_next_power_of_two (x : U32) : Option U32 :=
  UScalar.checked_next_power_of_two x

@[expose, rust_fun "core::num::{u64}::next_power_of_two"]
def core.num.U64.next_power_of_two (x : U64) : Result U64 := UScalar.next_power_of_two x

@[expose, rust_fun "core::num::{u64}::checked_next_power_of_two" (canFail := false)]
def core.num.U64.checked_next_power_of_two (x : U64) : Option U64 :=
  UScalar.checked_next_power_of_two x

@[expose, rust_fun "core::num::{u128}::next_power_of_two"]
def core.num.U128.next_power_of_two (x : U128) : Result U128 := UScalar.next_power_of_two x

@[expose, rust_fun "core::num::{u128}::checked_next_power_of_two" (canFail := false)]
def core.num.U128.checked_next_power_of_two (x : U128) : Option U128 :=
  UScalar.checked_next_power_of_two x

@[expose, rust_fun "core::num::{usize}::next_power_of_two"]
def core.num.Usize.next_power_of_two (x : Usize) : Result Usize := UScalar.next_power_of_two x

@[expose, rust_fun "core::num::{usize}::checked_next_power_of_two" (canFail := false)]
def core.num.Usize.checked_next_power_of_two (x : Usize) : Option Usize :=
  UScalar.checked_next_power_of_two x

theorem UScalar.next_power_of_two.spec {ty : UScalarTy} (x : UScalar ty)
    (h : x.val ≤ 2 ^ (ty.numBits - 1)) :
    UScalar.next_power_of_two x ⦃ z => z.val = x.val.nextPowerOfTwo ⦄ := by
  have hle := Nat.nextPowerOfTwo_le_pow h
  have hn := ty.numBits_nonzero
  have : 2 ^ (ty.numBits - 1) < 2 ^ ty.numBits := Nat.pow_lt_pow_right (by decide) (by agrind)
  unfold UScalar.next_power_of_two
  have hlt := Nat.lt_of_le_of_lt hle this
  simp only [hlt, ↓reduceDIte, WP.spec_ok, UScalar.ofNatCore_val_eq]

theorem UScalar.checked_next_power_of_two_val {ty : UScalarTy} (x : UScalar ty) :
    match UScalar.checked_next_power_of_two x with
    | some z => z.val = x.val.nextPowerOfTwo
    | none => UScalar.max ty < x.val.nextPowerOfTwo := by
  unfold UScalar.checked_next_power_of_two
  by_cases h : x.val.nextPowerOfTwo < 2 ^ ty.numBits
  · simp only [h, ↓reduceDIte, UScalar.ofNatCore_val_eq]
  · simp only [h, ↓reduceDIte, UScalar.max]
    have := Nat.two_pow_pos ty.numBits
    agrind

uscalar
/-- `core::num::{u8,...,usize}::next_power_of_two`: the least power of two `≥ x`, when it fits. -/
@[step]
theorem core.num.«%S».next_power_of_two.spec (x : «%S») (h : x.val ≤ 2 ^ (%BitWidth - 1)) :
    core.num.«%S».next_power_of_two x ⦃ z => z.val = x.val.nextPowerOfTwo ⦄ :=
  UScalar.next_power_of_two.spec x h

uscalar
/-- `core::num::{u8,...,usize}::checked_next_power_of_two`: the least power of two `≥ x`, or
    `none` when it doesn't fit. -/
@[step_pure core.num.«%S».checked_next_power_of_two x]
theorem core.num.«%S».checked_next_power_of_two.spec (x : «%S») :
    match core.num.«%S».checked_next_power_of_two x with
    | some z => z.val = x.val.nextPowerOfTwo
    | none => «%S».max < x.val.nextPowerOfTwo := by
  have := UScalar.checked_next_power_of_two_val x
  simp only [core.num.«%S».checked_next_power_of_two]
  split
  · simp_all
  · simp_all [«%S».max, UScalar.max, «%S».numBits]

end Aeneas.Std

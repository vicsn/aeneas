/- Model of `core::mem::size_of` -/
module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Notations
public import Aeneas.Std.Scalar.Elab
public import Aeneas.Tactic.Step.Init
public meta import Aeneas.Extract.Extract
public section

namespace Aeneas.Std

open Result ScalarElab

/-!
# `core::mem::size_of`

`core::mem::size_of::<T>()` (<https://doc.rust-lang.org/std/mem/fn.size_of.html>) depends on the
type `T` alone. Aeneas passes `T` explicitly, and the model reads the size from an instance of
`core.mem.SizeOf T`, which Lean finds for a concrete type. A function that calls `size_of` on a
type parameter does not elaborate: its size is not known.
-/

/-- The size in bytes of a type, as `core::mem::size_of` returns it. -/
class core.mem.SizeOf (T : Type u) where
  size : Usize

/-- The size in bytes of `usize` and `isize`. -/
@[expose]
def core.mem.pointerSize : Usize :=
  ⟨BitVec.ofNat _ (System.Platform.numBits / 8)⟩

theorem core.mem.pointerSize_val : core.mem.pointerSize.val = System.Platform.numBits / 8 := by
  simp only [core.mem.pointerSize, UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

uscalar_no_usize @[expose, reducible, instance]
def core.mem.SizeOf'S : core.mem.SizeOf «%S» := ⟨(%Size)#usize⟩

iscalar_no_isize @[expose, reducible, instance]
def core.mem.SizeOf'S : core.mem.SizeOf «%S» := ⟨(%Size)#usize⟩

@[expose, reducible, instance]
def core.mem.SizeOfUsize : core.mem.SizeOf Usize := ⟨core.mem.pointerSize⟩

@[expose, reducible, instance]
def core.mem.SizeOfIsize : core.mem.SizeOf Isize := ⟨core.mem.pointerSize⟩

@[expose, reducible, instance]
def core.mem.SizeOfBool : core.mem.SizeOf Bool := ⟨1#usize⟩

@[expose, reducible, instance]
def core.mem.SizeOfUnit : core.mem.SizeOf Unit := ⟨0#usize⟩

/-- Model of `core::mem::size_of`: the size of `T`, from its `core.mem.SizeOf` instance. -/
@[expose, rust_fun "core::mem::size_of"]
def core.mem.size_of (T : Type u) [inst : core.mem.SizeOf T] : Result Usize :=
  ok inst.size

uscalar_no_usize @[simp, step_simps]
theorem core.mem.size_of_'S : core.mem.size_of «%S» = ok (%Size)#usize := rfl

iscalar_no_isize @[simp, step_simps]
theorem core.mem.size_of_'S : core.mem.size_of «%S» = ok (%Size)#usize := rfl

@[simp, step_simps]
theorem core.mem.size_of_Usize : core.mem.size_of Usize = ok core.mem.pointerSize := rfl

@[simp, step_simps]
theorem core.mem.size_of_Isize : core.mem.size_of Isize = ok core.mem.pointerSize := rfl

@[simp, step_simps]
theorem core.mem.size_of_Bool : core.mem.size_of Bool = ok 1#usize := rfl

@[simp, step_simps]
theorem core.mem.size_of_Unit : core.mem.size_of Unit = ok 0#usize := rfl

end Aeneas.Std

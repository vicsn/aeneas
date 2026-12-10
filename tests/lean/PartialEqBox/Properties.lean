module
public import Aeneas
public import PartialEqBox.PartialEqBox
public section

open Aeneas Aeneas.Std Result

namespace partial_eq_box

/-! Proofs for `PartialEq::ne` on `bool` and `PartialEq` on `Box`. -/

theorem bool_ne_spec (a b : Bool) : bool_ne a b ⦃ r => r ↔ a ≠ b ⦄ := by
  unfold bool_ne
  simp

/-- `<bool as PartialEq>::ne` through the instance. -/
theorem bool_ne_generic_spec (a b : Bool) : bool_ne_generic a b ⦃ r => r ↔ a ≠ b ⦄ := by
  unfold bool_ne_generic ne_generic
  simp
  step*

theorem box_eq_spec (a b : Std.U32) : box_eq a b ⦃ r => r ↔ a = b ⦄ := by
  unfold box_eq
  simp [lift]

theorem box_ne_spec (a b : Std.U32) : box_ne a b ⦃ r => r ↔ a ≠ b ⦄ := by
  unfold box_ne
  simp

end partial_eq_box

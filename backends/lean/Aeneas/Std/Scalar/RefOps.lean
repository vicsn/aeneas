module
public import Aeneas.Std.Scalar.Ops
public import Aeneas.Std.Scalar.Bitwise
public import Aeneas.Std.Scalar.Elab
public section

namespace Aeneas.Std

open Result Error Arith ScalarElab WP

/-! # Operators with operands taken by reference

The standard library implements the arithmetic and bitwise operators on references to integers
(`x op &y`, `&x op y`, `&x op &y`) and the compound assignments with a reference
(`x op= &y`, for instance `BitXorAssign<&u8> for u8`,
<https://doc.rust-lang.org/std/ops/trait.BitXorAssign.html#impl-BitXorAssign%3C%26u8%3E-for-u8>)
by dereferencing the operands and applying the operator on values (`forward_ref_binop` and
`forward_ref_op_assign` in `core::internal_macros`). The shared borrows are erased: every form
is modelled by the definition below which applies the operator on values. Like the operators on
values, they fail on overflow and on division by zero (`ExtractBuiltin.ml` maps the Rust
implementations to these definitions; `&x + y` on the unsigned integers keeps its model
`Shared'S.Insts.CoreOpsArithAdd'S'S.add`). -/

scalar @[expose] def «%S».add_ref (x y : «%S») : Result «%S» := x + y
scalar @[expose] def «%S».sub_ref (x y : «%S») : Result «%S» := x - y
scalar @[expose] def «%S».mul_ref (x y : «%S») : Result «%S» := x * y
scalar @[expose] def «%S».div_ref (x y : «%S») : Result «%S» := x / y
scalar @[expose] def «%S».rem_ref (x y : «%S») : Result «%S» := x % y
scalar @[expose] def «%S».bitand_ref (x y : «%S») : Result «%S» := ok (x &&& y)
scalar @[expose] def «%S».bitor_ref (x y : «%S») : Result «%S» := ok (x ||| y)
scalar @[expose] def «%S».bitxor_ref (x y : «%S») : Result «%S» := ok (x ^^^ y)

/-! ## Specifications: those of the operators on values -/

uscalar @[step] theorem «%S».add_ref.spec {x y : «%S»} (hmax : x.val + y.val ≤ «%S».max) :
    «%S».add_ref x y ⦃ z => z.val = x.val + y.val ⦄ :=
  «%S».add_spec hmax

iscalar @[step] theorem «%S».add_ref.spec {x y : «%S»}
    (hmin : «%S».min ≤ x.val + y.val) (hmax : x.val + y.val ≤ «%S».max) :
    «%S».add_ref x y ⦃ z => z.val = x.val + y.val ⦄ :=
  «%S».add_spec hmin hmax

uscalar @[step] theorem «%S».sub_ref.spec {x y : «%S»} (h : y.val ≤ x.val) :
    «%S».sub_ref x y ⦃ z => z.val = x.val - y.val ⦄ :=
  spec_mono («%S».sub_spec h) (fun _ h => h.1)

iscalar @[step] theorem «%S».sub_ref.spec {x y : «%S»}
    (hmin : «%S».min ≤ x.val - y.val) (hmax : x.val - y.val ≤ «%S».max) :
    «%S».sub_ref x y ⦃ z => z.val = x.val - y.val ⦄ :=
  «%S».sub_spec hmin hmax

uscalar @[step] theorem «%S».mul_ref.spec {x y : «%S»} (hmax : x.val * y.val ≤ «%S».max) :
    «%S».mul_ref x y ⦃ z => z.val = x.val * y.val ⦄ :=
  «%S».mul_spec hmax

iscalar @[step] theorem «%S».mul_ref.spec {x y : «%S»}
    (hmin : «%S».min ≤ x.val * y.val) (hmax : x.val * y.val ≤ «%S».max) :
    «%S».mul_ref x y ⦃ z => z.val = x.val * y.val ⦄ :=
  «%S».mul_spec hmin hmax

uscalar @[step] theorem «%S».div_ref.spec {x y : «%S»} (hnz : y.val ≠ 0) :
    «%S».div_ref x y ⦃ z => z.val = x.val / y.val ⦄ :=
  «%S».div_spec x hnz

iscalar @[step] theorem «%S».div_ref.spec {x y : «%S»} (hnz : y.val ≠ 0)
    (hNoOverflow : ¬ (x.val = «%S».min ∧ y.val = -1)) :
    «%S».div_ref x y ⦃ z => z.val = Int.tdiv x.val y.val ⦄ :=
  «%S».div_spec hnz hNoOverflow

uscalar @[step] theorem «%S».rem_ref.spec {x y : «%S»} (hnz : y.val ≠ 0) :
    «%S».rem_ref x y ⦃ z => z.val = x.val % y.val ⦄ :=
  «%S».rem_spec x hnz

iscalar @[step] theorem «%S».rem_ref.spec {x y : «%S»} (hnz : y.val ≠ 0) :
    «%S».rem_ref x y ⦃ z => z.val = Int.tmod x.val y.val ⦄ :=
  «%S».rem_spec x hnz

scalar @[step] theorem «%S».bitand_ref.spec (x y : «%S») :
    «%S».bitand_ref x y ⦃ z => z = x &&& y ⦄ := by
  simp [«%S».bitand_ref, spec_ok]

scalar @[step] theorem «%S».bitor_ref.spec (x y : «%S») :
    «%S».bitor_ref x y ⦃ z => z = x ||| y ⦄ := by
  simp [«%S».bitor_ref, spec_ok]

scalar @[step] theorem «%S».bitxor_ref.spec (x y : «%S») :
    «%S».bitxor_ref x y ⦃ z => z = x ^^^ y ⦄ := by
  simp [«%S».bitxor_ref, spec_ok]

end Aeneas.Std

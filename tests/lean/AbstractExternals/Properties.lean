import AbstractExternals.Funs

/-! Properties of the definitions which use abstract externals.

The theorems quantify over every implementation `ext : Externals H` of the
external functions, rather than relying on axioms. They only assume what they
need about `ext`. -/

open Aeneas Std RustM

namespace abstract_externals

/-- If `hash` and `mix` never fail, `combine` computes their composition. -/
theorem combine_spec {H : Type} (ext : Externals H) (h : U32 → U32) (m : U32 → U32 → U32)
    (hh : ∀ x, ext.hash x = ok (h x)) (hm : ∀ x y, ext.mix x y = ok (m x y))
    (x y : U32) :
    combine ext x y = ok (m (h x) (h y)) := by
  simp [combine, hh, hm]

/-- A failure of `hash` propagates to `combine`: the model doesn't assume that
the externals never panic. -/
theorem combine_hash_fail {H : Type} (ext : Externals H) (e : Error) (x y : U32)
    (hh : ext.hash x = fail e) :
    combine ext x y = fail e := by
  simp [combine, hh]

/-- If `hash` never fails and `mix` is commutative, `combine` is commutative. -/
theorem combine_comm {H : Type} (ext : Externals H) (h : U32 → U32)
    (hh : ∀ x, ext.hash x = ok (h x)) (hcomm : ∀ x y, ext.mix x y = ext.mix y x)
    (x y : U32) :
    combine ext x y = combine ext y x := by
  simp only [combine, hh, bind_ok]
  exact hcomm _ _

/-- `combine_twice` composes `combine` with itself. -/
theorem combine_twice_spec {H : Type} (ext : Externals H) (h : U32 → U32) (m : U32 → U32 → U32)
    (hh : ∀ x, ext.hash x = ok (h x)) (hm : ∀ x y, ext.mix x y = ok (m x y))
    (x y : U32) :
    combine_twice ext x y =
      ok (m (h (m (h x) (h y))) (h (m (h x) (h y)))) := by
  simp [combine_twice, combine_spec ext h m hh hm]

/-- `iterate` applies `hash` `n` times. -/
theorem iterate_spec {H : Type} (ext : Externals H) (h : U32 → U32)
    (hh : ∀ x, ext.hash x = ok (h x)) (n x : U32) :
    iterate ext n x ⦃ r => r = h^[n.val] x ⦄ := by
  unfold iterate
  if hn : n = 0#u32 then
    simp_all
  else
    simp only [hn, ite_false]
    step as ⟨ i, hi ⟩
    simp only [hh, bind_ok]
    step with iterate_spec ext h hh i (h x) as ⟨ r, hr ⟩
    have : n.val = i.val + 1 := by scalar_tac
    simp [hr, this, Function.iterate_succ]
termination_by n.val
decreasing_by scalar_tac

/-- A definition which mentions the abstract type but uses no external only takes the type. -/
theorem finish_passed_spec {H : Type} (ext : Externals H) (h : H) :
    finish_passed ext h = ext.finish h := by
  simp [finish_passed, pass_through]

/-- A concrete implementation of the externals, with `U32` for the abstract type. -/
def xorExternals : Externals U32 where
  hash := fun x => ok x
  mix := fun x y => ok (x ^^^ y)
  absorb := fun s x => ok (s ^^^ x)
  digest_0 := fun _ => ok 4#u32
  digest_1 := fun _ => ok 2#u32
  write_all := fun _ s _ => ok s
  Counter_bump := fun c => ok c.count
  new_hasher := ok 0#u32
  update := fun s x => ok (s ^^^ x)
  finish := fun s => ok s

/-- The instantiations of a generic external are independent fields. -/
theorem digest_both_spec {H : Type} (ext : Externals H) (d0 d1 : U32)
    (h0 : ∀ a, ext.digest_0 a = ok d0) (h1 : ∀ b, ext.digest_1 b = ok d1)
    (a : Array U8 4#usize) (b : Array U32 2#usize) :
    digest_both ext a b = ok (core.num.U32.wrapping_add d0 d1) := by
  simp [digest_both, h0, h1]

example : combine xorExternals 1#u32 2#u32 = ok 3#u32 := by
  rw [combine_spec xorExternals id (fun x y => x ^^^ y) (fun _ => rfl) (fun _ _ => rfl)]
  rfl

end abstract_externals

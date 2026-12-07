import AbstractExternals.Funs

/-! Properties of the definitions which use abstract externals.

The theorems quantify over every implementation `ext : Externals` of the
external functions, rather than relying on axioms. They only assume what they
need about `ext`. -/

open Aeneas Std Result

namespace abstract_externals

/-- If `hash` and `mix` never fail, `combine` computes their composition. -/
theorem combine_spec (ext : Externals) (h : U32 → U32) (m : U32 → U32 → U32)
    (hh : ∀ x, ext.hash x = ok (h x)) (hm : ∀ x y, ext.mix x y = ok (m x y))
    (x y : U32) :
    combine ext x y = ok (m (h x) (h y)) := by
  simp [combine, hh, hm]

/-- A failure of `hash` propagates to `combine`: the model doesn't assume that
the externals never panic. -/
theorem combine_hash_fail (ext : Externals) (e : Error) (x y : U32)
    (hh : ext.hash x = fail e) :
    combine ext x y = fail e := by
  simp [combine, hh]

/-- If `hash` never fails and `mix` is commutative, `combine` is commutative. -/
theorem combine_comm (ext : Externals) (h : U32 → U32)
    (hh : ∀ x, ext.hash x = ok (h x)) (hcomm : ∀ x y, ext.mix x y = ext.mix y x)
    (x y : U32) :
    combine ext x y = combine ext y x := by
  simp only [combine, hh, bind_ok]
  exact hcomm _ _

/-- `combine_twice` composes `combine` with itself. -/
theorem combine_twice_spec (ext : Externals) (h : U32 → U32) (m : U32 → U32 → U32)
    (hh : ∀ x, ext.hash x = ok (h x)) (hm : ∀ x y, ext.mix x y = ok (m x y))
    (x y : U32) :
    combine_twice ext x y =
      ok (m (h (m (h x) (h y))) (h (m (h x) (h y)))) := by
  simp [combine_twice, combine_spec ext h m hh hm]

/-- `iterate` applies `hash` `n` times. -/
theorem iterate_spec (ext : Externals) (h : U32 → U32)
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

/-- A concrete implementation of the externals. -/
def xorExternals : Externals where
  hash := fun x => ok x
  mix := fun x y => ok (x ^^^ y)
  absorb := fun s x => ok (s ^^^ x)

example : combine xorExternals 1#u32 2#u32 = ok 3#u32 := by
  rw [combine_spec xorExternals id (fun x y => x ^^^ y) (fun _ => rfl) (fun _ _ => rfl)]
  rfl

end abstract_externals

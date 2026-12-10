module
public import Aeneas.Std.Primitives
public import Aeneas.Std.WP
public import Aeneas.Tactic.Step.Init
public meta import Aeneas.Extract.Extract
public section

namespace Aeneas.Std

open Result

@[rust_trait "core::default::Default"]
structure core.default.Default (Self : Type u) where
  default : Result Self

@[expose, rust_fun "core::default::{core::default::Default<bool>}::default"]
def core.default.DefaultBool.default : Result Bool := .ok false

/-- Model of `mem::take` (<https://doc.rust-lang.org/std/mem/fn.take.html>): returns the value of
    `dest` and replaces it with `T::default()`. -/
@[expose, rust_fun "core::mem::take"]
def core.mem.take {T : Type _} (defaultInst : core.default.Default T) (dest : T) :
    Result (T × T) := do
  let d ← defaultInst.default
  ok (dest, d)

/-- Step spec for `mem::take`: `post` is the postcondition of `T::default()`, which `step` can
    infer with `+inferPost`. -/
@[step]
theorem core.mem.take.spec {T : Type _} (defaultInst : core.default.Default T) (dest : T)
    {post : T → Prop} (hd : defaultInst.default ⦃ post ⦄) :
    core.mem.take defaultInst dest ⦃ old new => old = dest ∧ post new ⦄ := by
  unfold core.mem.take
  apply WP.spec_bind hd
  intro d hd'
  simp [hd']

end Aeneas.Std

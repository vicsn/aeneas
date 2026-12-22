module
public import Aeneas.Std.Core.Core
public import Aeneas.Std.Core.Ops
public import Aeneas.Std.Core.Result
public import Aeneas.Std.String
public section

namespace Aeneas.Std

open Result

/-- Returns the contained `some` value. The message is ignored: on `none`, this
    fails with `Error.panic`, which is the same behavior as `unwrap`. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::expect"]
def core.option.Option.expect {T : Type _} (x : Option T) (_msg: Str) : Result T :=
  Result.ofOption x Error.panic

attribute [agrind =] Option.isSome_none Option.isSome_some

theorem core.option.Option.expect.spec {T : Type _} (x : Option T) (msg: Str) (h : x.isSome) :
  expect x msg ⦃ v => x = some v ⦄ := by
  simp only [expect, Result.ofOption]; grind

@[expose, rust_fun "core::option::{core::option::Option<@T>}::ok_or"]
def core.option.Option.ok_or {T E : Type _} (x : Option T) (e : E) :
  Result (core.result.Result T E) :=
  match x with
  | some value => ok (.Ok value)
  | none => ok (.Err e)

@[simp]
theorem core.option.Option.ok_or_some {T E : Type _} (value : T) (error : E) :
  core.option.Option.ok_or (some value) error = ok (.Ok value) := rfl

@[simp]
theorem core.option.Option.ok_or_none {T E : Type _} (error : E) :
  core.option.Option.ok_or (none : Option T) error = ok (.Err error) := rfl

/-- Pure model of `Option::map`: leaves `none` untouched and maps the payload
    of `some` through `fnOnce`. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::map"]
def core.option.Option.map
  {T U F : Type _} (fnOnce : core.ops.function.FnOnce F T U)
  (x : Option T) (f : F) :
  Result (Option U) :=
  match x with
  | some value => do
      let mapped ← fnOnce.call_once f value
      ok (some mapped)
  | none => ok none

@[simp]
theorem core.option.Option.map_some
  {T U F : Type _} (fnOnce : core.ops.function.FnOnce F T U) (value : T) (f : F) :
  core.option.Option.map fnOnce (some value) f = (do
    let mapped ← fnOnce.call_once f value
    ok (some mapped)) := rfl

@[simp]
theorem core.option.Option.map_none
  {T U F : Type _} (fnOnce : core.ops.function.FnOnce F T U) (f : F) :
  core.option.Option.map fnOnce (none : Option T) f = ok (none : Option U) := rfl

/-- Step spec for `Option::map`: `post` is the postcondition of the closure, which
    `step` can infer with `+inferPost`. -/
@[step]
theorem core.option.Option.map.spec {T U F : Type _}
  (fnOnce : core.ops.function.FnOnce F T U) (x : Option T) (f : F) {post : T → U → Prop}
  (hf : ∀ value, x = some value → fnOnce.call_once f value ⦃ post value ⦄) :
  core.option.Option.map fnOnce x f ⦃ y =>
    match x with
    | none => y = none
    | some value => ∃ mapped, y = some mapped ∧ post value mapped ⦄ := by
  cases x with
  | none => simp [core.option.Option.map]
  | some value =>
    simp only [core.option.Option.map]
    apply WP.spec_bind (hf value rfl)
    intro mapped h
    simp [h]

/-- Pure model of `Option::is_some_and`: `false` on `none`, and the result of
    `fnOnce` on the payload of `some`. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::is_some_and"]
def core.option.Option.is_some_and
  {T F : Type _} (fnOnce : core.ops.function.FnOnce F T Bool)
  (x : Option T) (f : F) :
  Result Bool :=
  match x with
  | none => ok false
  | some value => fnOnce.call_once f value

@[simp]
theorem core.option.Option.is_some_and_some
  {T F : Type _} (fnOnce : core.ops.function.FnOnce F T Bool) (value : T) (f : F) :
  core.option.Option.is_some_and fnOnce (some value) f = fnOnce.call_once f value := rfl

@[simp]
theorem core.option.Option.is_some_and_none
  {T F : Type _} (fnOnce : core.ops.function.FnOnce F T Bool) (f : F) :
  core.option.Option.is_some_and fnOnce (none : Option T) f = ok false := rfl

/-- Step spec for `Option::is_some_and`: `post` is the postcondition of the closure,
    which `step` can infer with `+inferPost`. -/
@[step]
theorem core.option.Option.is_some_and.spec {T F : Type _}
  (fnOnce : core.ops.function.FnOnce F T Bool) (x : Option T) (f : F)
  {post : T → Bool → Prop}
  (hf : ∀ value, x = some value → fnOnce.call_once f value ⦃ post value ⦄) :
  core.option.Option.is_some_and fnOnce x f ⦃ b =>
    match x with
    | none => b = false
    | some value => post value b ⦄ := by
  cases x with
  | none => simp [core.option.Option.is_some_and]
  | some value =>
    simp only [core.option.Option.is_some_and]
    exact hf value rfl

/-- Pure model of `bool::then`: `none` on `false`, and on `true` the result of
    `fnOnce` wrapped in `some`. -/
@[expose, rust_fun "core::bool::{bool}::then"]
def core.bool.Bool.then
  {T F : Type _} (fnOnce : core.ops.function.FnOnce F Unit T)
  (b : Bool) (f : F) :
  Result (Option T) :=
  if b then do
    let value ← fnOnce.call_once f ()
    ok (some value)
  else ok none

@[simp]
theorem core.bool.Bool.then_true
  {T F : Type _} (fnOnce : core.ops.function.FnOnce F Unit T) (f : F) :
  core.bool.Bool.then fnOnce true f = (do
    let value ← fnOnce.call_once f ()
    ok (some value)) := rfl

@[simp]
theorem core.bool.Bool.then_false
  {T F : Type _} (fnOnce : core.ops.function.FnOnce F Unit T) (f : F) :
  core.bool.Bool.then fnOnce false f = ok (none : Option T) := rfl

/-- Step spec for `bool::then`: `post` is the postcondition of the closure, which
    `step` can infer with `+inferPost`. -/
@[step]
theorem core.bool.Bool.then.spec {T F : Type _}
  (fnOnce : core.ops.function.FnOnce F Unit T) (b : Bool) (f : F) {post : T → Prop}
  (hf : b = true → fnOnce.call_once f () ⦃ post ⦄) :
  core.bool.Bool.then fnOnce b f ⦃ y =>
    if b then ∃ value, y = some value ∧ post value else y = none ⦄ := by
  cases b with
  | false => simp [core.bool.Bool.then]
  | true =>
    simp only [core.bool.Bool.then]
    apply WP.spec_bind (hf rfl)
    intro value h
    simp [h]

/-- Model of `Option::map_or` (<https://doc.rust-lang.org/std/option/enum.Option.html#method.map_or>):
    `default` on `none`, and the result of `fnOnce` on the payload of `some`. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::map_or"]
def core.option.Option.map_or
  {T U F : Type _} (fnOnce : core.ops.function.FnOnce F T U)
  (x : Option T) (default : U) (f : F) : Result U :=
  match x with
  | some value => fnOnce.call_once f value
  | none => ok default

@[simp]
theorem core.option.Option.map_or_some
  {T U F : Type _} (fnOnce : core.ops.function.FnOnce F T U) (value : T) (default : U) (f : F) :
  core.option.Option.map_or fnOnce (some value) default f = fnOnce.call_once f value := rfl

@[simp]
theorem core.option.Option.map_or_none
  {T U F : Type _} (fnOnce : core.ops.function.FnOnce F T U) (default : U) (f : F) :
  core.option.Option.map_or fnOnce (none : Option T) default f = ok default := rfl

/-- Step spec for `Option::map_or`: `post` is the postcondition of the closure, which `step` can
    infer with `+inferPost`. -/
@[step]
theorem core.option.Option.map_or.spec {T U F : Type _}
  (fnOnce : core.ops.function.FnOnce F T U) (x : Option T) (default : U) (f : F)
  {post : T → U → Prop}
  (hf : ∀ value, x = some value → fnOnce.call_once f value ⦃ post value ⦄) :
  core.option.Option.map_or fnOnce x default f ⦃ y =>
    match x with
    | none => y = default
    | some value => post value y ⦄ := by
  cases x with
  | none => simp [core.option.Option.map_or]
  | some value =>
    simp only [core.option.Option.map_or]
    exact hf value rfl

/-- Model of `Try::branch` for `Option<T>`, which the `?` operator calls
    (<https://doc.rust-lang.org/std/ops/trait.Try.html#tymethod.branch>): `Some v` continues with
    `v`, and `None` breaks with the residual `None`. -/
@[expose, rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} (x : Option T) :
    Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  match x with
  | some v => .ok (.Continue v)
  | none => .ok (.Break none)

@[simp]
theorem core.option.Option.Insts.CoreOpsTry_traitTry.branch_some {T : Type _} (v : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some v) = .ok (.Continue v) := rfl

@[simp]
theorem core.option.Option.Insts.CoreOpsTry_traitTry.branch_none {T : Type _} :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T) = .ok (.Break none) :=
  rfl

@[step]
theorem core.option.Option.Insts.CoreOpsTry_traitTry.branch.spec {T : Type _} (x : Option T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch x
    ⦃ cf => match x with
      | some v => cf = .Continue v
      | none => cf = .Break none ⦄ := by
  cases x <;> simp [WP.spec_ok]

/-- Model of `FromResidual::from_residual` for `Option<T>` and the residual `Option<!>`, which the
    `?` operator calls on a `None`
    (<https://doc.rust-lang.org/std/ops/trait.FromResidual.html#tymethod.from_residual>): the result
    is `None`. -/
@[expose, rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type _)
    (_residual : Option Never) : Result (Option T) :=
  .ok none

@[simp]
theorem core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual_eq
    (T : Type _) (residual : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T residual =
      .ok none := rfl

@[step]
theorem core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual.spec
    (T : Type _) (residual : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T residual
    ⦃ r => r = none ⦄ := by
  simp [WP.spec_ok]

/-- `?` on an `Option`: `branch` then, on `Break`, `from_residual`. -/
example : (do
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option Nat)
    match cf with
    | .Continue (v : Nat) => .ok (some (v + 1))
    | .Break r =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual Nat r :
    Result (Option Nat)) =
    .ok none := by simp

example : (do
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch (some 1)
    match cf with
    | .Continue (v : Nat) => .ok (some (v + 1))
    | .Break r =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual Nat r :
    Result (Option Nat)) =
    .ok (some 2) := by simp

/-- Model of `Option::unwrap_unchecked` (`core/src/option.rs`): the value of `Some`. On `None` it
is undefined behavior, so the model fails. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::unwrap_unchecked"]
def core.option.Option.unwrap_unchecked {T : Type _} : Option T → Result T
  | some x => ok x
  | none => fail .panic

/-- Model of `Option::ok_or_else` (`core/src/option.rs`): `Ok` of the value of `Some`; on `None`,
`Err` of what `err` returns. `err` is not called on `Some`. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::ok_or_else"]
def core.option.Option.ok_or_else {T E F : Type _} (inst : core.ops.function.FnOnce F Unit E)
    (o : Option T) (err : F) : Result (core.result.Result T E) :=
  match o with
  | some x => ok (.Ok x)
  | none => do
    let e ← inst.call_once err ()
    ok (.Err e)

/-- Model of `impl<T> Default for Option<T>` (`core/src/option.rs`): `None`. -/
@[expose, rust_fun "core::option::{core::default::Default<core::option::Option<@T>>}::default"]
def core.option.Option.default (T : Type _) : Result (Option T) := ok none

/-- `Option::as_ref` (<https://doc.rust-lang.org/std/option/enum.Option.html#method.as_ref>): a
shared borrow of the value is the value. -/
@[expose, simp, rust_fun "core::option::{core::option::Option<@T>}::as_ref"]
def core.option.Option.as_ref {T : Type _} (self : Option T) : Result (Option T) := .ok self

/-- `Option::replace` (<https://doc.rust-lang.org/std/option/enum.Option.html#method.replace>):
returns the old value, and the new value of `*self`. -/
@[expose, simp, rust_fun "core::option::{core::option::Option<@T>}::replace"]
def core.option.Option.replace {T : Type _} (self : Option T) (x : T) :
    Result (Option T × Option T) := .ok (self, some x)

/-- `Option::unwrap_or_default`
(<https://doc.rust-lang.org/std/option/enum.Option.html#method.unwrap_or_default>). -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_default"]
def core.option.Option.unwrap_or_default {T : Type _} (defaultInst : core.default.Default T) :
    Option T → Result T
  | some x => .ok x
  | none => defaultInst.default

/-- `core::option::unwrap_failed`: the panic of `Option::unwrap`. -/
@[expose, simp, rust_fun "core::option::unwrap_failed"]
def core.option.unwrap_failed : Result Never := .fail .panic

/-- Pure model of `Option::filter`: `none` on `none`, and on `some v` returns `some v` if `p v`
    holds and `none` otherwise. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::filter"]
def core.option.Option.filter
  {T P : Type _} (fnOnce : core.ops.function.FnOnce P T Bool)
  (x : Option T) (p : P) :
  Result (Option T) :=
  match x with
  | none => ok none
  | some value => do
      if ← fnOnce.call_once p value then ok (some value) else ok none

@[simp]
theorem core.option.Option.filter_none
  {T P : Type _} (fnOnce : core.ops.function.FnOnce P T Bool) (p : P) :
  core.option.Option.filter fnOnce (none : Option T) p = ok none := rfl

@[simp]
theorem core.option.Option.filter_some
  {T P : Type _} (fnOnce : core.ops.function.FnOnce P T Bool) (value : T) (p : P) :
  core.option.Option.filter fnOnce (some value) p = (do
    if ← fnOnce.call_once p value then ok (some value) else ok none) := rfl

/-- Pure model of `Option::<&T>::copied`: identity on `Option T`. -/
@[expose, rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied
  {T : Type _} (_copyInst : core.marker.Copy T) (x : Option T) :
  Result (Option T) :=
  ok x

@[simp]
theorem core.option.OptionShared0T.copied_eq
  {T : Type _} (copyInst : core.marker.Copy T) (x : Option T) :
  core.option.OptionShared0T.copied copyInst x = ok x := rfl

@[step]
theorem core.option.OptionShared0T.copied.spec
  {T : Type _} (copyInst : core.marker.Copy T) (x : Option T) :
  core.option.OptionShared0T.copied copyInst x ⦃ y => y = x ⦄ := by
  simp [WP.spec_ok]

/-- Pure model of `<Option<T> as PartialEq>::eq`: delegates to `T::eq` when both are `some`. -/
@[expose, rust_fun "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq
  {T : Type _} (partialEqInst : core.cmp.PartialEq T T)
  (a b : Option T) : Result Bool :=
  match a, b with
  | none, none => ok true
  | some x, some y => partialEqInst.eq x y
  | _, _ => ok false

@[simp]
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_none_none
  {T : Type _} (partialEqInst : core.cmp.PartialEq T T) :
  core.option.Option.Insts.CoreCmpPartialEqOption.eq partialEqInst (none : Option T) none = ok true := rfl

@[simp]
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_none_some
  {T : Type _} (partialEqInst : core.cmp.PartialEq T T) (y : T) :
  core.option.Option.Insts.CoreCmpPartialEqOption.eq partialEqInst none (some y) = ok false := rfl

@[simp]
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_none
  {T : Type _} (partialEqInst : core.cmp.PartialEq T T) (x : T) :
  core.option.Option.Insts.CoreCmpPartialEqOption.eq partialEqInst (some x) none = ok false := rfl

@[simp]
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_some
  {T : Type _} (partialEqInst : core.cmp.PartialEq T T) (x y : T) :
  core.option.Option.Insts.CoreCmpPartialEqOption.eq partialEqInst (some x) (some y) = partialEqInst.eq x y := rfl

end Aeneas.Std

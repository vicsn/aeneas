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

/-- Model of `Option::as_ref` (<https://doc.rust-lang.org/std/option/enum.Option.html#method.as_ref>).
    A shared borrow `&T` is `T` in the extracted code, so `Option<&T>` is `Option T`, and the
    model is the identity. It is pure and in `step_simps`, so `step` goes through it without a
    spec theorem. -/
@[expose, simp, step_simps, rust_fun "core::option::{core::option::Option<@T>}::as_ref" -canFail -lift]
def core.option.Option.as_ref {T : Type _} (x : Option T) : Option T := x

/-- Model of `Option::as_mut` (<https://doc.rust-lang.org/std/option/enum.Option.html#method.as_mut>).
    It returns the option and the backward function, which gives the updated option from the
    final value of the returned option: the new payload if `x` is `some`, and `none` if `x` is `none`.
    If the caller replaced the returned option by `none`, `x` does not change.
    Like `as_ref`, it is pure and in `step_simps`. -/
@[expose, simp, step_simps, rust_fun "core::option::{core::option::Option<@T>}::as_mut" -canFail -lift]
def core.option.Option.as_mut {T : Type _} (x : Option T) :
  Option T × (Option T → Option T) :=
  (x, fun o => match x, o with
    | some _, some v => some v
    | _, _ => x)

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

/-- Model of `Option::as_deref_mut` (<https://doc.rust-lang.org/std/option/enum.Option.html#method.as_deref_mut>).
    It is the translation of the Rust source, `match self.as_mut() { Some(t) => Some(t.deref_mut()), None => None }`:
    on `some t`, it calls `deref_mut` on `t`, and the backward function gives back to `deref_mut` the
    final value of the target, or the unchanged target if the caller replaced the option by `none`. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::as_deref_mut"]
def core.option.Option.as_deref_mut {T Target : Type _}
  (derefMutInst : core.ops.deref.DerefMut T Target) (x : Option T) :
  Result (Option Target × (Option Target → Option T)) :=
  match x with
  | some t => do
    let (target, back) ← derefMutInst.deref_mut t
    ok (some target, fun o => match o with
      | some v => some (back v)
      | none => some (back target))
  | none => ok (none, fun _ => none)

@[simp, step_simps]
theorem core.option.Option.as_deref_mut_some {T Target : Type _}
  (derefMutInst : core.ops.deref.DerefMut T Target) (t : T) :
  core.option.Option.as_deref_mut derefMutInst (some t) =
    Std.bind (derefMutInst.deref_mut t) (fun (target, back) =>
      ok (some target, fun o => match o with
        | some v => some (back v)
        | none => some (back target))) := rfl

@[simp, step_simps]
theorem core.option.Option.as_deref_mut_none {T Target : Type _}
  (derefMutInst : core.ops.deref.DerefMut T Target) :
  core.option.Option.as_deref_mut derefMutInst (none : Option T) =
    ok (none, fun _ => none) := rfl

/-- Step spec for `Option::as_deref_mut`: `post` is the postcondition of `deref_mut`, which `step`
    can infer with `+inferPost`. -/
@[step]
theorem core.option.Option.as_deref_mut.spec {T Target : Type _}
  (derefMutInst : core.ops.deref.DerefMut T Target) (x : Option T)
  {post : T → Target × (Target → T) → Prop}
  (hf : ∀ t, x = some t → derefMutInst.deref_mut t ⦃ post t ⦄) :
  core.option.Option.as_deref_mut derefMutInst x ⦃ y back =>
    match x with
    | none => y = none ∧ ∀ o, back o = none
    | some t => ∃ target back', post t (target, back') ∧ y = some target ∧
      back none = some (back' target) ∧ ∀ v, back (some v) = some (back' v) ⦄ := by
  cases x with
  | none => simp [core.option.Option.as_deref_mut]
  | some t =>
    simp only [core.option.Option.as_deref_mut]
    apply WP.spec_bind (hf t rfl)
    rintro ⟨target, back'⟩ h
    simp
    exact ⟨back', h, rfl, fun _ => rfl⟩

/-- Model of `Option::get_or_insert_with` (<https://doc.rust-lang.org/std/option/enum.Option.html#method.get_or_insert_with>).
    On `none`, it calls `f` and inserts its result. It returns the payload, and the backward function,
    which gives the updated option from the final value of the payload. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::get_or_insert_with"]
def core.option.Option.get_or_insert_with {T F : Type _}
  (fnOnceInst : core.ops.function.FnOnce F Unit T) (x : Option T) (f : F) :
  Result (T × (T → Option T)) :=
  match x with
  | some v => ok (v, fun v' => some v')
  | none => do
    let v ← fnOnceInst.call_once f ()
    ok (v, fun v' => some v')

@[simp, step_simps]
theorem core.option.Option.get_or_insert_with_some {T F : Type _}
  (fnOnceInst : core.ops.function.FnOnce F Unit T) (v : T) (f : F) :
  core.option.Option.get_or_insert_with fnOnceInst (some v) f = ok (v, fun v' => some v') := rfl

@[simp, step_simps]
theorem core.option.Option.get_or_insert_with_none {T F : Type _}
  (fnOnceInst : core.ops.function.FnOnce F Unit T) (f : F) :
  core.option.Option.get_or_insert_with fnOnceInst none f =
    Std.bind (fnOnceInst.call_once f ()) (fun v => ok (v, fun v' => some v')) := rfl

/-- Step spec for `Option::get_or_insert_with`: `post` is the postcondition of the closure, which
    `step` can infer with `+inferPost`. -/
@[step]
theorem core.option.Option.get_or_insert_with.spec {T F : Type _}
  (fnOnceInst : core.ops.function.FnOnce F Unit T) (x : Option T) (f : F) {post : T → Prop}
  (hf : x = none → fnOnceInst.call_once f () ⦃ post ⦄) :
  core.option.Option.get_or_insert_with fnOnceInst x f ⦃ v back =>
    (match x with
     | some a => v = a
     | none => post v) ∧
    ∀ w, back w = some w ⦄ := by
  cases x with
  | some a => simp [core.option.Option.get_or_insert_with]
  | none =>
    simp only [core.option.Option.get_or_insert_with]
    apply WP.spec_bind (hf rfl)
    intro v h
    simp [h]

/-- Model of `Option::unwrap_or_default` (<https://doc.rust-lang.org/std/option/enum.Option.html#method.unwrap_or_default>):
    the payload of `some`, and `T::default()` on `none`. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_default"]
def core.option.Option.unwrap_or_default {T : Type _}
  (defaultInst : core.default.Default T) (x : Option T) : Result T :=
  match x with
  | some v => ok v
  | none => defaultInst.default

@[simp, step_simps]
theorem core.option.Option.unwrap_or_default_some {T : Type _}
  (defaultInst : core.default.Default T) (v : T) :
  core.option.Option.unwrap_or_default defaultInst (some v) = ok v := rfl

@[simp, step_simps]
theorem core.option.Option.unwrap_or_default_none {T : Type _}
  (defaultInst : core.default.Default T) :
  core.option.Option.unwrap_or_default defaultInst none = defaultInst.default := rfl

/-- Step spec for `Option::unwrap_or_default`: `post` is the postcondition of `T::default()`. -/
@[step]
theorem core.option.Option.unwrap_or_default.spec {T : Type _}
  (defaultInst : core.default.Default T) (x : Option T) {post : T → Prop}
  (hd : x = none → defaultInst.default ⦃ post ⦄) :
  core.option.Option.unwrap_or_default defaultInst x ⦃ v =>
    match x with
    | some a => v = a
    | none => post v ⦄ := by
  cases x with
  | some a => simp [core.option.Option.unwrap_or_default]
  | none => exact hd rfl

/-- Model of `Option::copied` (<https://doc.rust-lang.org/std/option/enum.Option.html#method.copied>).
    A shared borrow `&T` is `T` in the extracted code, so `Option<&T>` is `Option T`, and the
    model is the identity: `copied` copies the payload without calling `clone`. Like `as_ref`, it
    is pure and in `step_simps`. -/
@[expose, simp, step_simps, rust_fun "core::option::{core::option::Option<&'0 @T>}::copied" -canFail -lift]
def core.option.OptionShared0T.copied {T : Type _} (_copyInst : core.marker.Copy T) (x : Option T) :
  Option T := x

/-- Model of `Option::filter` (<https://doc.rust-lang.org/std/option/enum.Option.html#method.filter>):
    `some v` if the predicate holds on `v`, and `none` otherwise. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::filter"]
def core.option.Option.filter {T P : Type _}
  (fnOnceInst : core.ops.function.FnOnce P T Bool) (x : Option T) (predicate : P) :
  Result (Option T) :=
  match x with
  | some v => do
    let b ← fnOnceInst.call_once predicate v
    if b then ok (some v) else ok none
  | none => ok none

@[simp, step_simps]
theorem core.option.Option.filter_some {T P : Type _}
  (fnOnceInst : core.ops.function.FnOnce P T Bool) (v : T) (predicate : P) :
  core.option.Option.filter fnOnceInst (some v) predicate =
    Std.bind (fnOnceInst.call_once predicate v) (fun b => if b then ok (some v) else ok none) :=
  rfl

@[simp, step_simps]
theorem core.option.Option.filter_none {T P : Type _}
  (fnOnceInst : core.ops.function.FnOnce P T Bool) (predicate : P) :
  core.option.Option.filter fnOnceInst none predicate = ok none := rfl

/-- Step spec for `Option::filter`: `post` is the postcondition of the predicate, which `step` can
    infer with `+inferPost`. -/
@[step]
theorem core.option.Option.filter.spec {T P : Type _}
  (fnOnceInst : core.ops.function.FnOnce P T Bool) (x : Option T) (predicate : P)
  {post : T → Bool → Prop}
  (hf : ∀ v, x = some v → fnOnceInst.call_once predicate v ⦃ post v ⦄) :
  core.option.Option.filter fnOnceInst x predicate ⦃ y =>
    match x with
    | none => y = none
    | some v => ∃ b, post v b ∧ y = if b then some v else none ⦄ := by
  cases x with
  | none => simp [core.option.Option.filter]
  | some v =>
    simp only [core.option.Option.filter]
    apply WP.spec_bind (hf v rfl)
    intro b h
    cases b <;> simp [h]

/-- Model of `Option::and_then` (<https://doc.rust-lang.org/std/option/enum.Option.html#method.and_then>):
    the result of `f` on the payload of `some`, and `none` on `none`. -/
@[expose, rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then {T U F : Type _}
  (fnOnceInst : core.ops.function.FnOnce F T (Option U)) (x : Option T) (f : F) :
  Result (Option U) :=
  match x with
  | some v => fnOnceInst.call_once f v
  | none => ok none

@[simp, step_simps]
theorem core.option.Option.and_then_some {T U F : Type _}
  (fnOnceInst : core.ops.function.FnOnce F T (Option U)) (v : T) (f : F) :
  core.option.Option.and_then fnOnceInst (some v) f = fnOnceInst.call_once f v := rfl

@[simp, step_simps]
theorem core.option.Option.and_then_none {T U F : Type _}
  (fnOnceInst : core.ops.function.FnOnce F T (Option U)) (f : F) :
  core.option.Option.and_then fnOnceInst none f = ok none := rfl

/-- Step spec for `Option::and_then`: `post` is the postcondition of the closure, which `step` can
    infer with `+inferPost`. -/
@[step]
theorem core.option.Option.and_then.spec {T U F : Type _}
  (fnOnceInst : core.ops.function.FnOnce F T (Option U)) (x : Option T) (f : F)
  {post : T → Option U → Prop}
  (hf : ∀ v, x = some v → fnOnceInst.call_once f v ⦃ post v ⦄) :
  core.option.Option.and_then fnOnceInst x f ⦃ y =>
    match x with
    | none => y = none
    | some v => post v y ⦄ := by
  cases x with
  | none => simp [core.option.Option.and_then]
  | some v => exact hf v rfl

/-- Model of `Clone` for `Option<T>` (<https://doc.rust-lang.org/std/option/enum.Option.html#impl-Clone-for-Option%3CT%3E>):
    clones the payload. -/
@[expose, rust_fun "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone"]
def core.option.Option.Insts.CoreCloneClone.clone {T : Type _}
  (cloneInst : core.clone.Clone T) (x : Option T) : Result (Option T) :=
  match x with
  | some v => do
    let v' ← cloneInst.clone v
    ok (some v')
  | none => ok none

@[simp, step_simps]
theorem core.option.Option.Insts.CoreCloneClone.clone_some {T : Type _}
  (cloneInst : core.clone.Clone T) (v : T) :
  core.option.Option.Insts.CoreCloneClone.clone cloneInst (some v) =
    Std.bind (cloneInst.clone v) (fun v' => ok (some v')) := rfl

@[simp, step_simps]
theorem core.option.Option.Insts.CoreCloneClone.clone_none {T : Type _}
  (cloneInst : core.clone.Clone T) :
  core.option.Option.Insts.CoreCloneClone.clone cloneInst none = ok none := rfl

/-- Model of `Clone::clone_from` for `Option<T>`: `clone_from` on the payloads if both are `some`, and
    `clone` of the source otherwise. -/
@[expose, rust_fun "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone_from"]
def core.option.Option.Insts.CoreCloneClone.clone_from {T : Type _}
  (cloneInst : core.clone.Clone T) (self source : Option T) : Result (Option T) :=
  match self, source with
  | some dst, some src => do
    let dst' ← cloneInst.clone_from dst src
    ok (some dst')
  | _, _ => core.option.Option.Insts.CoreCloneClone.clone cloneInst source

@[simp, step_simps]
theorem core.option.Option.Insts.CoreCloneClone.clone_from_some_some {T : Type _}
  (cloneInst : core.clone.Clone T) (dst src : T) :
  core.option.Option.Insts.CoreCloneClone.clone_from cloneInst (some dst) (some src) =
    Std.bind (cloneInst.clone_from dst src) (fun dst' => ok (some dst')) := rfl

@[simp, step_simps]
theorem core.option.Option.Insts.CoreCloneClone.clone_from_none {T : Type _}
  (cloneInst : core.clone.Clone T) (source : Option T) :
  core.option.Option.Insts.CoreCloneClone.clone_from cloneInst none source =
    core.option.Option.Insts.CoreCloneClone.clone cloneInst source := by
  cases source <;> rfl

@[simp, step_simps]
theorem core.option.Option.Insts.CoreCloneClone.clone_from_some_none {T : Type _}
  (cloneInst : core.clone.Clone T) (dst : T) :
  core.option.Option.Insts.CoreCloneClone.clone_from cloneInst (some dst) none = ok none := rfl

@[expose, reducible, rust_trait_impl "core::clone::Clone<core::option::Option<@T>>"]
def core.option.Option.Insts.CoreCloneClone {T : Type _} (cloneInst : core.clone.Clone T) :
  core.clone.Clone (Option T) := {
  clone := core.option.Option.Insts.CoreCloneClone.clone cloneInst
  clone_from := core.option.Option.Insts.CoreCloneClone.clone_from cloneInst
}

/-- Step spec for `Clone` for `Option<T>`: `post` is the postcondition of the `clone` of `T`. -/
@[step]
theorem core.option.Option.Insts.CoreCloneClone.clone.spec {T : Type _}
  (cloneInst : core.clone.Clone T) (x : Option T) {post : T → T → Prop}
  (hc : ∀ v, x = some v → cloneInst.clone v ⦃ post v ⦄) :
  core.option.Option.Insts.CoreCloneClone.clone cloneInst x ⦃ y =>
    match x with
    | none => y = none
    | some v => ∃ v', y = some v' ∧ post v v' ⦄ := by
  cases x with
  | none => simp [core.option.Option.Insts.CoreCloneClone.clone]
  | some v =>
    simp only [core.option.Option.Insts.CoreCloneClone.clone]
    apply WP.spec_bind (hc v rfl)
    intro v' h
    simp [h]

/-- Model of `PartialEq::eq` for `Option<T>` (<https://doc.rust-lang.org/std/option/enum.Option.html#impl-PartialEq-for-Option%3CT%3E>):
    `eq` on the payloads if both are `some`, `true` if both are `none`, and `false` otherwise. -/
@[expose, rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _}
  (partialEqInst : core.cmp.PartialEq T T) (x y : Option T) : Result Bool :=
  match x, y with
  | some l, some r => partialEqInst.eq l r
  | none, none => ok true
  | _, _ => ok false

@[simp, step_simps]
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_some {T : Type _}
  (partialEqInst : core.cmp.PartialEq T T) (l r : T) :
  core.option.Option.Insts.CoreCmpPartialEqOption.eq partialEqInst (some l) (some r) =
    partialEqInst.eq l r := rfl

@[simp, step_simps]
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_none_none {T : Type _}
  (partialEqInst : core.cmp.PartialEq T T) :
  core.option.Option.Insts.CoreCmpPartialEqOption.eq partialEqInst none none = ok true := rfl

@[simp, step_simps]
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_none {T : Type _}
  (partialEqInst : core.cmp.PartialEq T T) (l : T) :
  core.option.Option.Insts.CoreCmpPartialEqOption.eq partialEqInst (some l) none = ok false := rfl

@[simp, step_simps]
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_none_some {T : Type _}
  (partialEqInst : core.cmp.PartialEq T T) (r : T) :
  core.option.Option.Insts.CoreCmpPartialEqOption.eq partialEqInst none (some r) = ok false := rfl

@[expose, reducible, rust_trait_impl
  "core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>"]
def core.option.Option.Insts.CoreCmpPartialEqOption {T : Type _}
  (partialEqInst : core.cmp.PartialEq T T) : core.cmp.PartialEq (Option T) (Option T) := {
  eq := core.option.Option.Insts.CoreCmpPartialEqOption.eq partialEqInst
}

/-- Step spec for `PartialEq::eq` for `Option<T>`: if `eq` on `T` is equality, so is `eq` on `Option<T>`. -/
@[step]
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq.spec {T : Type _}
  (partialEqInst : core.cmp.PartialEq T T) (x y : Option T)
  (hEq : ∀ l r, x = some l → y = some r → partialEqInst.eq l r ⦃ b => b ↔ l = r ⦄) :
  core.option.Option.Insts.CoreCmpPartialEqOption.eq partialEqInst x y ⦃ b => b ↔ x = y ⦄ := by
  cases x <;> cases y <;> simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq]

/-- Step spec for `PartialEq::ne` for `Option<T>`, the default method: if `eq` on `T` is equality,
    `ne` on `Option<T>` is inequality. -/
@[step]
theorem core.option.Option.Insts.CoreCmpPartialEqOption.ne.spec {T : Type _}
  (partialEqInst : core.cmp.PartialEq T T) (x y : Option T)
  (hEq : ∀ l r, x = some l → y = some r → partialEqInst.eq l r ⦃ b => b ↔ l = r ⦄) :
  core.cmp.PartialEq.ne.trait_default
    (core.option.Option.Insts.CoreCmpPartialEqOption partialEqInst) x y ⦃ b => b ↔ x ≠ y ⦄ :=
  core.cmp.PartialEq.ne.trait_default.spec _ x y
    (core.option.Option.Insts.CoreCmpPartialEqOption.eq.spec partialEqInst x y hEq)

end Aeneas.Std

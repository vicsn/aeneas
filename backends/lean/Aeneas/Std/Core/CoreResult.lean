module
public import Aeneas.Std.Core.Ops
public import Aeneas.Std.Core.Result
public meta import Aeneas.Tactic.Step.Init

public section

namespace Aeneas.Std

open RustM

/-- Pure model of `Result::map_err`: leaves `Ok` untouched and maps the payload
    of `Err` through `fnOnce`. -/
@[expose, rust_fun "core::result::{core::result::Result<@T, @E>}::map_err"]
def core.result.Result.map_err
  {T E F O : Type _} (fnOnce : core.ops.function.FnOnce O E F)
  (x : core.result.Result T E) (f : O) :
  Std.RustM (core.result.Result T F) :=
  match x with
  | .Ok value => ok (.Ok value)
  | .Err error => do
      let mapped ← fnOnce.call_once f error
      ok (.Err mapped)

@[simp]
theorem core.result.Result.map_err_ok
  {T E F O : Type _} (fnOnce : core.ops.function.FnOnce O E F) (value : T) (f : O) :
  core.result.Result.map_err fnOnce (.Ok value) f =
    ok (core.result.Result.Ok value : core.result.Result T F) := rfl

@[simp]
theorem core.result.Result.map_err_err
  {T E F O : Type _} (fnOnce : core.ops.function.FnOnce O E F) (error : E) (f : O) :
  core.result.Result.map_err fnOnce
      (core.result.Result.Err error : core.result.Result T E) f = (do
    let mapped ← fnOnce.call_once f error
    ok (core.result.Result.Err mapped : core.result.Result T F)) := rfl

/-- Pure model of `Result::unwrap_or`: the payload of `Ok`, or `default` on
    `Err`. -/
@[expose, step_pure_def, rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap_or" -canFail]
def core.result.Result.unwrap_or {T E : Type _} (x : core.result.Result T E) (default : T) : T :=
  match x with
  | .Ok value => value
  | .Err _ => default

@[simp]
theorem core.result.Result.unwrap_or_ok {T E : Type _} (value default : T) :
  core.result.Result.unwrap_or (.Ok value : core.result.Result T E) default = value := rfl

@[simp]
theorem core.result.Result.unwrap_or_err {T E : Type _} (error : E) (default : T) :
  core.result.Result.unwrap_or (.Err error : core.result.Result T E) default = default := rfl

/-- Model of `RustM::ok` (<https://doc.rust-lang.org/std/result/enum.Result.html#method.ok>):
    `Some` of the value of `Ok`, and `None` on `Err`. -/
@[expose, rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T E : Type _} (x : core.result.Result T E) : Std.RustM (Option T) :=
  match x with
  | .Ok value => .ok (some value)
  | .Err _ => .ok none

@[simp]
theorem core.result.Result.ok_Ok {T E : Type _} (value : T) :
    core.result.Result.ok (.Ok value : core.result.Result T E) = .ok (some value) := rfl

@[simp]
theorem core.result.Result.ok_Err {T E : Type _} (error : E) :
    core.result.Result.ok (.Err error : core.result.Result T E) = .ok none := rfl

@[step]
theorem core.result.Result.ok.spec {T E : Type _} (x : core.result.Result T E) :
    core.result.Result.ok x ⦃ o => match x with
      | .Ok value => o = some value
      | .Err _ => o = none ⦄ := by
  cases x <;> simp [WP.spec_ok]

/-- Pure model of `Result::is_ok_and`: `false` on `Err`, and the result of `f` on `Ok`. -/
@[expose, rust_fun "core::result::{core::result::Result<@T, @E>}::is_ok_and"]
def core.result.Result.is_ok_and
  {T E F : Type _} (fnOnce : core.ops.function.FnOnce F T Bool)
  (x : core.result.Result T E) (f : F) :
  Std.RustM Bool :=
  match x with
  | .Err _ => .ok false
  | .Ok value => fnOnce.call_once f value

@[simp]
theorem core.result.Result.is_ok_and_ok
  {T E F : Type _} (fnOnce : core.ops.function.FnOnce F T Bool) (value : T) (f : F) :
  core.result.Result.is_ok_and fnOnce (.Ok value : core.result.Result T E) f =
    fnOnce.call_once f value := rfl

@[simp]
theorem core.result.Result.is_ok_and_err
  {T E F : Type _} (fnOnce : core.ops.function.FnOnce F T Bool) (error : E) (f : F) :
  core.result.Result.is_ok_and fnOnce (.Err error : core.result.Result T E) f =
    .ok false := rfl

end Aeneas.Std

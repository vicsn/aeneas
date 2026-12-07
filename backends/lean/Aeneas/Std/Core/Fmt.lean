module
public import Aeneas.Std.Core.Core
public import Aeneas.Std.Core.Result
public import Aeneas.Std.Array.Array
public import Aeneas.Std.StringDef
public section

namespace Aeneas.Std

@[reducible, expose, rust_type "core::fmt::Error"]
def core.fmt.Error := Unit

/- TODO: -/
@[rust_type "core::fmt::Formatter"]
noncomputable opaque core.fmt.Formatter : Type

@[rust_trait "core::fmt::Debug"]
structure core.fmt.Debug (T : Type u) where
  fmt : T → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

-- TODO: move?
@[expose, rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap"]
def core.result.Result.unwrap {T E : Type _}
  (_ : core.fmt.Debug E) (e : core.result.Result T E) : Std.Result T :=
  match e with
  | .Ok x => .ok x
  | .Err _ => .fail .panic

@[step]
theorem core.result.Result.unwrap.step_spec
    {T E : Type _} (inst : core.fmt.Debug E)
    (r : core.result.Result T E)
    (h : ∃ v, r = core.result.Result.Ok v) :
    core.result.Result.unwrap inst r
    ⦃ (result : T) => r = core.result.Result.Ok result ⦄ := by
  match r, h with
  | .Ok v, ⟨_, rfl⟩ =>
    simp [core.result.Result.unwrap, WP.spec_ok]

-- TODO: add pattern once we support partial monomorphization
def core.result.Result.unwrap.mut {T E : Type _}
  (_ : core.fmt.Debug E) (e : core.result.Result T E) : Std.Result (T × (T → core.result.Result T E)) :=
  match e with
  | .Ok x => .ok (x, fun x => .Ok x)
  | .Err _ => .fail .panic


-- TODO: this is a simplistic model
@[expose, rust_type "core::fmt::Arguments"]
def core.fmt.Arguments : Type := Unit

@[expose, rust_type "core::fmt::rt::Argument"]
def core.fmt.rt.Argument : Type := Unit

@[expose, rust_fun "core::fmt::{core::fmt::Arguments<'a>}::from_str"]
def core.fmt.Arguments.from_str : Str → Result core.fmt.Arguments := fun _ => Result.ok ()

@[expose, rust_fun "core::fmt::{core::fmt::Arguments<'a>}::new"]
def core.fmt.Arguments.new {N : Std.Usize} {M : Std.Usize}
  (_ : Std.Array Std.U8 N) (_ : Std.Array core.fmt.rt.Argument M) : Result core.fmt.Arguments :=
  -- TODO
  Result.ok ()

@[expose, rust_fun "core::fmt::rt::{core::fmt::rt::Argument<'0>}::new_debug"]
def core.fmt.rt.Argument.new_debug
  {T : Type _} (_DebugInst : core.fmt.Debug T) (_ : T) : Result core.fmt.rt.Argument :=
  -- TODO
  Result.ok ()

@[rust_trait "core::fmt::Display"]
structure core.fmt.Display (Self : Type _) where
  fmt : Self → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

@[rust_trait "core::fmt::LowerHex"]
structure core.fmt.LowerHex (Self : Type _) where
  fmt : Self → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

@[expose, rust_fun "core::fmt::rt::{core::fmt::rt::Argument<'0>}::new_lower_hex"]
def core.fmt.rt.Argument.new_lower_hex
  {T : Type _} (_LowerHexInst : core.fmt.LowerHex T) (_ : T) :
  Result core.fmt.rt.Argument :=
  -- TODO
  .ok ()

@[expose, rust_fun "core::fmt::{core::fmt::Formatter<'a>}::write_str"]
def core.fmt.Formatter.write_str (fmt : core.fmt.Formatter) (_ : Str) :
  Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  -- TODO: this is a simplistic model
  .ok (.Ok (), fmt)

@[expose, rust_fun "core::fmt::{core::fmt::Formatter<'a>}::write_fmt"]
def core.fmt.Formatter.write_fmt
  (fmt : core.fmt.Formatter) (_ : core.fmt.Arguments) :
  Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  -- TODO: we should update something in the formatter, once we have a model for it
  .ok (.Ok (), fmt)

@[expose, rust_fun "core::fmt::{core::fmt::Debug<&'0 @T>}::fmt"]
def core.fmt.DebugShared.fmt {T : Type _} (DebugInst : core.fmt.Debug T) (x : T)
  (fmt : core.fmt.Formatter) :
  Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  DebugInst.fmt x fmt

@[expose, rust_fun "core::fmt::{core::fmt::Debug<bool>}::fmt"]
def core.fmt.DebugBool.fmt (_ : Bool) (fmt : core.fmt.Formatter) :
  Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  -- TODO: this is a simplistic model
  .ok (.Ok (), fmt)

@[expose, rust_fun "core::fmt::{core::fmt::Debug<()>}::fmt"]
def core.fmt.DebugUnit.fmt (_ : Unit) (fmt : core.fmt.Formatter) :
  Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  -- TODO: this is a simplistic model
  .ok (.Ok (), fmt)

@[expose, rust_fun "core::result::{core::result::Result<@T, @E>}::expect"]
def core.result.Result.expect {T : Type _} {E : Type _} (_DebugInst : core.fmt.Debug E)
  (r : core.result.Result T E) (_ : Str) : Std.Result T :=
  match r with
  | .Ok x => .ok x
  | .Err _ =>
    /- TODO: this is a simplistic model -/
    .fail .panic

/-! `derive(Debug)` helpers. `names` holds the type and field names, separated by spaces. -/

@[expose, rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_struct_field1_finish", simp]
def core.fmt.Formatter.debug_struct_field1_finish (fmt : core.fmt.Formatter) (_names : Str) :
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  -- TODO: more precise model that actually uses the `Debug` instance
  fun _ => .ok (.Ok (), fmt)

@[expose, rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_struct_field2_finish", simp]
def core.fmt.Formatter.debug_struct_field2_finish (fmt : core.fmt.Formatter) (_names : Str) :
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  -- TODO: more precise model that actually uses the `Debug` instance
  fun _ _ => .ok (.Ok (), fmt)

@[expose, rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_struct_field3_finish", simp]
def core.fmt.Formatter.debug_struct_field3_finish (fmt : core.fmt.Formatter) (_names : Str) :
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  -- TODO: more precise model that actually uses the `Debug` instance
  fun _ _ _ => .ok (.Ok (), fmt)

@[expose, rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_struct_field4_finish", simp]
def core.fmt.Formatter.debug_struct_field4_finish (fmt : core.fmt.Formatter) (_names : Str) :
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  -- TODO: more precise model that actually uses the `Debug` instance
  fun _ _ _ _ => .ok (.Ok (), fmt)

@[expose, rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_struct_field5_finish", simp]
def core.fmt.Formatter.debug_struct_field5_finish (fmt : core.fmt.Formatter) (_names : Str) :
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Dyn (fun dyn => core.fmt.Debug dyn) →
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  -- TODO: more precise model that actually uses the `Debug` instance
  fun _ _ _ _ _ => .ok (.Ok (), fmt)

@[expose, reducible, rust_trait_impl "core::fmt::Debug<&'0 @T>"]
def core.fmt.DebugShared {T : Type _} (DebugInst : core.fmt.Debug T) :
  core.fmt.Debug T := {
  fmt := core.fmt.DebugShared.fmt DebugInst
}

@[expose, reducible, rust_trait_impl "core::fmt::Debug<()>"]
def core.fmt.DebugUnit : core.fmt.Debug Unit := {
  fmt := core.fmt.DebugUnit.fmt
}

@[expose, reducible, rust_trait_impl "core::fmt::Debug<bool>"]
def core.fmt.DebugBool : core.fmt.Debug Bool := {
  fmt := core.fmt.DebugBool.fmt
}

@[expose, rust_fun "core::fmt::rt::{core::fmt::rt::Argument<'0>}::new_display"]
def core.fmt.rt.Argument.new_display
  {T : Type _} (_DisplayInst : core.fmt.Display T) :
  T → Result core.fmt.rt.Argument :=
  -- TODO: we should at least call the `fmt` method somewhere
  fun _ => Result.ok ()

/-- Model of `<&T as Display>::fmt` (<https://doc.rust-lang.org/std/fmt/trait.Display.html>): the
    standard library forwards to `<T as Display>::fmt`. -/
@[expose, rust_fun "core::fmt::{core::fmt::Display<&'0 @T>}::fmt"]
def core.fmt.DisplayShared.fmt {T : Type _} (DisplayInst : core.fmt.Display T) (x : T)
  (fmt : core.fmt.Formatter) :
  Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  DisplayInst.fmt x fmt

@[expose, reducible, rust_trait_impl "core::fmt::Display<&'0 @T>"]
def core.fmt.DisplayShared {T : Type _} (DisplayInst : core.fmt.Display T) :
  core.fmt.Display T := {
  fmt := core.fmt.DisplayShared.fmt DisplayInst
}

/-- Model of `<str as Display>::fmt`: the standard library pads the string (`Formatter::pad`),
    which the model of the formatter doesn't track, like `Formatter::write_str`. -/
@[expose, rust_fun "core::fmt::{core::fmt::Display<str>}::fmt"]
def core.fmt.DisplayStr.fmt (s : Str) (fmt : core.fmt.Formatter) :
  Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  core.fmt.Formatter.write_str fmt s

@[expose, reducible, rust_trait_impl "core::fmt::Display<str>"]
def core.fmt.DisplayStr : core.fmt.Display Str := {
  fmt := core.fmt.DisplayStr.fmt
}

@[step]
theorem core.fmt.DisplayShared.fmt.spec {T : Type _} (DisplayInst : core.fmt.Display T) (x : T)
    (fmt : core.fmt.Formatter) {P : _ → Prop} (h : DisplayInst.fmt x fmt ⦃ P ⦄) :
    core.fmt.DisplayShared.fmt DisplayInst x fmt ⦃ P ⦄ := h

@[step]
theorem core.fmt.DisplayStr.fmt.spec (s : Str) (fmt : core.fmt.Formatter) :
    core.fmt.DisplayStr.fmt s fmt ⦃ r => r = (.Ok (), fmt) ⦄ := by
  simp [core.fmt.DisplayStr.fmt, core.fmt.Formatter.write_str, WP.spec_ok]

end Aeneas.Std

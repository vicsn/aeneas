module
public import Aeneas.Std.Core.Ops
public meta import Aeneas.Extract.Extract
public section

/-! # `std::sync` -/

namespace Aeneas.Std

open Result

/-- Model of `std::sync::OnceLock<T>` (`std/src/sync/once_lock.rs`): a cell written at most once,
modeled by the value it holds, if any. Writing through a shared reference is not modeled: reading
an empty cell with `get_or_init` computes the value again. -/
@[expose, reducible, rust_type "std::sync::once_lock::OnceLock"]
def std.sync.once_lock.OnceLock (T : Type u) : Type u := Option T

/-- Model of `OnceLock::new`: an empty cell. -/
@[expose, rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::new"]
def std.sync.once_lock.OnceLock.new (T : Type _) : Result (std.sync.once_lock.OnceLock T) :=
  ok none

/-- Model of `impl<T> From<T> for OnceLock<T>`: a cell that holds the value. -/
@[expose, rust_fun "std::sync::once_lock::{core::convert::From<std::sync::once_lock::OnceLock<@T>, @T>}::from"]
def std.sync.once_lock.OnceLock.from {T : Type _} (x : T) :
    Result (std.sync.once_lock.OnceLock T) :=
  ok (some x)

/-- Model of `OnceLock::get_or_init`: the value the cell holds; if it holds none, what `f`
returns. `f` is not called on a cell that holds a value. -/
@[expose, rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::get_or_init"]
def std.sync.once_lock.OnceLock.get_or_init {T F : Type _}
    (inst : core.ops.function.FnOnce F Unit T) (cell : std.sync.once_lock.OnceLock T) (f : F) :
    Result T :=
  match cell with
  | some x => ok x
  | none => inst.call_once f ()

end Aeneas.Std

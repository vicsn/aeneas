module
public import Aeneas.Std.Primitives
public meta import Aeneas.Extract.Extract
public section

/-! # `alloc::sync` -/

namespace Aeneas.Std

open Result

/-- Model of `alloc::sync::Arc<T>` (`alloc/src/sync.rs`): a shared, immutable value, modeled by the
value. Sharing and the reference count are not modeled, so the model is sound only for code that
does not observe them (`strong_count`, `ptr_eq`, `get_mut`, interior mutability). -/
@[expose, reducible, rust_type "alloc::sync::Arc"]
def alloc.sync.Arc (T : Type u) : Type u := T

/-- Model of `Arc::new`: the value. -/
@[expose, rust_fun "alloc::sync::{alloc::sync::Arc<@T>}::new"]
def alloc.sync.Arc.new {T : Type _} (x : T) : Result (alloc.sync.Arc T) := ok x

/-- Model of `impl Deref for Arc<T>`: the value. -/
@[expose, rust_fun "alloc::sync::{core::ops::deref::Deref<alloc::sync::Arc<@T>, @T>}::deref"]
def alloc.sync.Arc.deref {T : Type _} (_A : Type _) (x : alloc.sync.Arc T) : Result T := ok x

end Aeneas.Std

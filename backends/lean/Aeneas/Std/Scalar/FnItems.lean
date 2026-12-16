module
public import Aeneas.Std.Core.Ops
public import Aeneas.Std.Scalar.CoreConvertNum
public meta import Aeneas.Extract.Extract
public section

/-! # Integer functions passed as closures

A function item that Rust passes where a closure is expected is called through its `FnOnce`
implementation, which calls the function.
-/

namespace Aeneas.Std

open Result

/-- Model of the `FnOnce` implementation of the function item `u64::from_be_bytes`
(`core/src/num/uint_macros.rs`): calls it. -/
@[expose, rust_fun "core::num::{u64}::{core::ops::function::FnOnce<@, ([u8; 8]), u64>}::call_once"]
def core.num.U64.from_be_bytes.call_once (_f : Array U8 8#usize → U64) (bytes : Array U8 8#usize) :
    Result U64 :=
  ok (core.num.U64.from_be_bytes bytes)

end Aeneas.Std

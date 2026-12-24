module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public import Aeneas.Std.WP
public section

namespace Aeneas.Std

open ScalarElab Result Error WP

/-!
# Integer logarithm of `usize`
-/

/-- `usize::ilog2` (<https://doc.rust-lang.org/std/primitive.usize.html#method.ilog2>): the base 2
logarithm of `x`, rounded down. It panics if `x` is zero. -/
@[expose, rust_fun "core::num::{usize}::ilog2"]
def core.num.Usize.ilog2 (x : Usize) : Result U32 :=
  if x.val = 0 then fail .panic else ok ⟨ Nat.log2 x.val ⟩

end Aeneas.Std

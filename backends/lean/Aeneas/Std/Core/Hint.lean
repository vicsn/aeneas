module
public import Aeneas.Std.Primitives
public meta import Aeneas.Extract.Extract
public section

/-! # `core::hint` -/

namespace Aeneas.Std

open Result

/-- Model of `core::hint::unreachable_unchecked` (`core/src/hint.rs`): reaching it is undefined
behavior, so the model fails, and a proof that the code returns shows that it is never reached. -/
@[expose, rust_fun "core::hint::unreachable_unchecked"]
def core.hint.unreachable_unchecked : Result Never := fail .panic

end Aeneas.Std

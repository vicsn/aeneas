module
public import Aeneas.Std.Core.Core
public import Aeneas.Std.Slice
public section

namespace Aeneas.Std

@[rust_trait "core::hash::Hasher"]
structure core.hash.Hasher (Self : Type _) where
  finish : Self → Result U64
  write : Self → Slice U8 → Result Self

@[rust_trait "core::hash::Hash"]
structure core.hash.Hash (Self : Type _) where
  hash : forall {H : Type}, core.hash.Hasher H → Self → H → Result H

/-- `core::hash::BuildHasher` (<https://doc.rust-lang.org/std/hash/trait.BuildHasher.html>). -/
@[rust_trait "core::hash::BuildHasher" (parentClauses := ["HasherInst"])]
structure core.hash.BuildHasher (Self : Type _) (Self_Hasher : Type _) where
  HasherInst : core.hash.Hasher Self_Hasher
  build_hasher : Self → Result Self_Hasher

end Aeneas.Std

module
public import Aeneas.Std.Alloc.Alloc
public import Aeneas.Std.Core.Borrow
public import Aeneas.Std.Core.Cmp
public import Aeneas.Std.Core.Hash
public meta import Aeneas.Extract.Extract
public section

/-! # `std::collections::HashMap`

A map is the list of its entries, whose keys are pairwise different. The hasher plays no role:
the documentation of `HashMap` leaves the behavior unspecified, though not undefined, when equal
keys have different hashes, so this model assumes that they do not (`k1 == k2` implies
`hash(k1) == hash(k2)`), and that `Borrow` preserves equality. Like the other collections of this
library, it assumes that an allocation succeeds. The iteration order is not modeled.
-/

namespace Aeneas.Std

open Result

/-- `std::collections::HashMap` (<https://doc.rust-lang.org/std/collections/struct.HashMap.html>). -/
@[rust_type "std::collections::hash::map::HashMap"]
structure std.collections.hash.map.HashMap (K V S A : Type) where
  entries : List (K × V)
  hasher : S

namespace std.collections.hash.map.HashMap

variable {K V S A Q : Type}

/-- The value of the first entry whose key equals `q`. -/
@[expose] def find (borrow : core.borrow.Borrow K Q) (eq : core.cmp.Eq Q) (q : Q) :
    List (K × V) → Result (Option V)
  | [] => ok none
  | (k, v) :: l => do
    let k' ← borrow.borrow k
    let b ← eq.partialEqInst.eq k' q
    if b then ok (some v) else find borrow eq q l

/-- Remove the first entry whose key equals `q`. -/
@[expose] def erase (borrow : core.borrow.Borrow K Q) (eq : core.cmp.Eq Q) (q : Q) :
    List (K × V) → Result (Option V × List (K × V))
  | [] => ok (none, [])
  | (k, v) :: l => do
    let k' ← borrow.borrow k
    let b ← eq.partialEqInst.eq k' q
    if b then ok (some v, l)
    else do
      let (o, l') ← erase borrow eq q l
      ok (o, (k, v) :: l')

/-- Replace the value of the first entry whose key equals `k`, or add an entry. -/
@[expose] def put (eq : core.cmp.Eq K) (k : K) (v : V) :
    List (K × V) → Result (Option V × List (K × V))
  | [] => ok (none, [(k, v)])
  | (k', v') :: l => do
    let b ← eq.partialEqInst.eq k' k
    if b then ok (some v', (k', v) :: l)
    else do
      let (o, l') ← put eq k v l
      ok (o, (k', v') :: l')

end std.collections.hash.map.HashMap

/-- `HashMap::with_hasher`: an empty map. -/
@[expose, rust_fun "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, alloc::alloc::Global>}::with_hasher"]
def std.collections.hash.map.HashMapKVSGlobal.with_hasher (K V : Type) {S : Type} (hasher : S) :
    Result (std.collections.hash.map.HashMap K V S alloc.alloc.Global) :=
  ok { entries := [], hasher }

/-- `HashMap::is_empty`. -/
@[expose, rust_fun "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::is_empty"]
def std.collections.hash.map.HashMap.is_empty {K V S A : Type}
    (self : std.collections.hash.map.HashMap K V S A) : Result Bool :=
  ok self.entries.isEmpty

/-- `HashMap::get`. -/
@[expose, rust_fun "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::get"]
def std.collections.hash.map.HashMap.get {K V S A Q H : Type} (_eqK : core.cmp.Eq K)
    (_hashK : core.hash.Hash K) (_buildHasher : core.hash.BuildHasher S H)
    (borrow : core.borrow.Borrow K Q) (_hashQ : core.hash.Hash Q) (eqQ : core.cmp.Eq Q)
    (self : std.collections.hash.map.HashMap K V S A) (q : Q) : Result (Option V) :=
  std.collections.hash.map.HashMap.find borrow eqQ q self.entries

/-- `HashMap::insert`: returns the old value of the key. -/
@[expose, rust_fun "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::insert"]
def std.collections.hash.map.HashMap.insert {K V S A H : Type} (eqK : core.cmp.Eq K)
    (_hashK : core.hash.Hash K) (_buildHasher : core.hash.BuildHasher S H)
    (self : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) :
    Result (Option V × std.collections.hash.map.HashMap K V S A) := do
  let (o, entries) ← std.collections.hash.map.HashMap.put eqK k v self.entries
  ok (o, { self with entries })

/-- `HashMap::remove`: returns the value of the key. -/
@[expose, rust_fun "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::remove"]
def std.collections.hash.map.HashMap.remove {K V S A Q H : Type} (_eqK : core.cmp.Eq K)
    (_hashK : core.hash.Hash K) (_buildHasher : core.hash.BuildHasher S H)
    (borrow : core.borrow.Borrow K Q) (_hashQ : core.hash.Hash Q) (eqQ : core.cmp.Eq Q)
    (self : std.collections.hash.map.HashMap K V S A) (q : Q) :
    Result (Option V × std.collections.hash.map.HashMap K V S A) := do
  let (o, entries) ← std.collections.hash.map.HashMap.erase borrow eqQ q self.entries
  ok (o, { self with entries })

end Aeneas.Std

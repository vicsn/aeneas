# abstract-externals

## Summary

`-abstract-externals PATTERN` (repeatable) turns the opaque functions which match the
pattern into the fields of a generated `Externals` structure instead of axioms. Every
definition which uses them, directly or transitively, takes the structure as its first
explicit parameter, so theorems quantify over every implementation of the externals.
Commits: the option (cherry-picked from the local branch `abstract-externals`,
b34e8f81 on upstream 0a8562fa), its test, generic externals and abstract types.

- A generic function gets one field per instantiation used by the extracted definitions
  (named after the function, suffixed with `_0`, `_1`... in the order of the generic
  arguments if there are several). If a call instantiates it at the type parameters,
  const generics or trait clauses of the caller (e.g. `Builder::<H>::build` in
  `fn root<H: Hasher>`), it instead gets a single field quantified over its generic
  parameters (`build : forall {H : Type} (HasherInst : Hasher H), ...`), which every call
  applies to its generic arguments (Lean backend only; not with an abstract type in its
  signature).
- Top-level functions, inherent methods, implementations of trait methods and default
  methods; no global initializer which uses an abstracted function. A trait implementation
  which uses the externals (through a method, or an abstracted method) takes the structure,
  `def Inst (ext : Externals) : Trait T`, and references to it pass `ext` (not with
  `-abstract-types`).
- `-abstract-types PATTERN` (repeatable, with `-abstract-externals`) turns opaque types
  without parameters into type parameters of `Externals`. Every definition which mentions
  them, uses the externals, or calls such a definition takes them as implicit type
  parameters, so the claims quantify over them. They must not appear in type
  declarations, traits, trait implementations, globals or other opaque functions.
- The other opaque types in the signatures stay axiomatized types (`axiom T : Type`): a
  claim whose statement mentions one depends on that axiom. Abstract them, or model them
  with `-external-names` (see `documentation/third-party-models.md`).

## Invariants

- Without `-abstract-externals`, the output is unchanged.
- The fields live in `RustM` and merge the backward functions with the forward function,
  as the axioms would: a proof can't assume that an external doesn't panic.
- Only meaningful for externals which are deterministic functions of their visible
  arguments: the pure model, and micro-passes such as the simplification of duplicate
  calls, already assume it.
- On an error, nothing is extracted.

## Tests

- `tests/src/abstract-externals.rs` (`tests/lean/AbstractExternals`): direct, transitive,
  loop, recursive and mutually recursive uses, a generic external at two instantiations,
  one with a trait clause, also called at the type parameter of a generic caller (a single
  quantified field), an inherent method, an abstract type used in a loop and by a
  definition which uses no external; `Claims.lean` checks claims over the
  structure with a copy of the claim checker of the Commonware verification (no axioms).

## History

- 2026-12-14: ported to the fork (no `InherentImplFun` in this Charon, other item
  metadata, `RustM`); generic externals; abstract types.
- 2026-12-15: generic externals called at the parameters of their callers; trait
  implementations and trait methods (test `abstract-externals-traits`).

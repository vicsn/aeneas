# abstract-externals

## Summary

`-abstract-externals PATTERN` (repeatable) turns the opaque functions which match the
pattern into the fields of a generated `Externals` structure instead of axioms. Every
definition which uses them, directly or transitively, takes the structure as its first
explicit parameter, so theorems quantify over every implementation of the externals.
Three commits: the option (cherry-picked from the local branch `abstract-externals`,
b34e8f81 on upstream 0a8562fa), its test, and generic externals.

- A generic function gets one field per instantiation used by the extracted definitions
  (named after the function, suffixed with `_0`, `_1`... in the order of the generic
  arguments if there are several). The generic arguments of every call must be closed.
- Top-level functions and inherent methods only (no trait methods), no global initializer
  which uses an abstracted function.
- The opaque types in the signatures stay axiomatized types (`axiom T : Type`): a claim
  whose statement mentions one depends on that axiom. Model such types with
  `-external-names` (see `documentation/third-party-models.md`).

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
  one with a trait clause, an inherent method; `Claims.lean` checks claims over the
  structure with a copy of the claim checker of the Commonware verification (no axioms).

## History

- 2026-12-14: ported to the fork (no `InherentImplFun` in this Charon, other item
  metadata, `RustM`); generic externals.

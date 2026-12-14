# public-api

## Summary

Fixes for extracting the public entrypoints of Commonware crates (branch
`commonware-public-api`), with the Charon of the vicsn branch `commonware-public-api`.

- Charon hides, under `--lift-associated-types` (implied by `--preset=aeneas`), the trait
  methods whose `impl Trait` return type is an associated type with generic parameters
  (e.g. `Strategy::spawn<F, T> -> impl Future`, or `fn f(&self) -> impl Iterator`, which
  captures the lifetime of `self`): lifting can't express such a type, so every function
  bounded by the trait failed. Charon reports an error where a body calls such a method.
- Charon puts the constant arrays behind references (e.g. `b"abc"`) in promoted globals,
  and Aeneas evaluates a global whose value is a constant array of literals: a function
  which returns `b"abc"` as `&'static [u8]` translates.
- Aeneas drops the equality constraints on associated types (e.g. `Self: Iterator<Item =
  &'a T>` of `Iterator::copied`) from the signatures of functions and of the methods of
  traits which have a model; see the commit for the cases it still rejects.
- `-abstract-externals` supports generic externals called at the parameters of their
  callers (see `abstract-externals.md`).
- With Charon's `--monomorphize-mut`, a generic function called with a closure which
  captures a variable by mutable borrow (e.g. `secret.expose(|s| transcript.commit(s))`) is
  copied for the closure, and the copy gives the state of the closure back. Not for a
  trait method of a generic `S: Trait` (e.g. `strategy.try_run_batches(..)`): Charon can't
  copy a method of an unknown implementation, so such calls are still rejected.
- The implementation of a trait method whose output in the trait is a type parameter
  instantiated with unit keeps its unit output, as the field of the trait does.

## Invariants

- A hidden method is never translated: a call to it is an error, not a silent omission.
- A dropped constraint only makes a signature more general: Lean rejects a body which
  relies on it. Constraints whose type contains a mutable borrow are still rejected.

## Tests

- Charon: `tests/ui/rpitit-generic-method.rs`, `tests/ui/rpitit-generic-method-called.rs`
  (known failure), `tests/ui/simple/promoted-byte-str.rs`,
  `tests/ui/monomorphize-mut-closure.rs`.
- Aeneas: `tests/src/trait-type-constraints.rs`, `tests/src/byte-str-literal.rs`,
  `tests/src/trait-method-sig-error.rs` (still rejected for an extracted trait),
  `tests/src/abstract-externals.rs`, `tests/src/monomorphize-mut-closure-capture.rs`,
  `tests/src/trait-impl-unit-output.rs`.

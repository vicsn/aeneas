# lean-external-names

## Summary

`lake exe extract_json MODULE OUTPUT [--prefix PREFIX]...` (`backends/lean/AeneasExtractJson.lean`)
writes the models registered with the `rust_*` attributes in the modules of a Lean library
as a list of external names, which Aeneas reads with `-external-names`. A project models
the items of third-party crates in its own library without rebuilding Aeneas; see
`documentation/third-party-models.md`.

## Invariants

- Only the entries of the modules whose names start with a prefix are written, from the
  entries the modules export (`getModuleEntries`): the models Aeneas ships are left out,
  as `-external-names` refuses a pattern mapped twice.
- The JSON entries mean what the `ExtractBuiltinLean.ml` entries mean for the same
  attributes (checked: `extract_json Aeneas` lists as many entries as that file).
- The executable does not change the library of Aeneas: no module of `Aeneas` imports it.

## Tests

- `tests/src/third-party-models` (a crate with a mock `bytes` dependency),
  `tests/lean/BytesModels.lean`, `tests/external-names/third-party-models.json`,
  `tests/lean/ThirdPartyModels`.

## Rebase notes

- The Lean library which the projects require (branch `commonware-lean-models-*`) needs
  the same `AeneasExtractJson.lean` and `lean_exe extract_json`.

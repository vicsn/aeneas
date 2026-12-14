# Models of third-party crates

Aeneas maps the items of the standard library to the models of its Lean library
(`backends/lean/Aeneas/Std`), which carry `rust_type`, `rust_fun`, `rust_const`,
`rust_trait` and `rust_trait_impl` attributes. A project can do the same for the
items of the crates it depends on (`bytes::Bytes`, `<&[u8] as bytes::Buf>::get_u8`,
...), in its own Lean library, without rebuilding Aeneas:

1. Write the models in a Lean library which requires the library of Aeneas, with the
   attributes, as in `backends/lean/Aeneas/Std`. The name patterns are the ones
   Aeneas prints in the `FunsExternal_Template.lean` and `TypesExternal_Template.lean`
   files it generates for the items it can't translate:
   ```lean
   namespace MyModels

   @[rust_type "bytes::Bytes"]
   abbrev Bytes : Type := Slice U8

   @[rust_fun "bytes::{bytes::Buf<&'0 [u8]>}::get_u8"]
   def SliceBuf.get_u8 (s : Slice U8) : RustM (U8 × Slice U8) := do
     let b ← Slice.index_usize s 0#usize
     ok (b, Slice.drop s 1#usize)
   ```
2. Write the list of external names of these models, from the root of the Lean project:
   ```
   lake build MyModels
   lake exe extract_json MyModels my-models.json
   ```
   `extract_json MODULE OUTPUT [--prefix PREFIX]...` imports `MODULE` and keeps the
   models of the modules whose names start with one of the prefixes (by default, the
   first component of `MODULE`), so the models of the library of Aeneas, which Aeneas
   already ships, are left out. The executable belongs to the library of Aeneas:
   `lake exe` finds it in the dependencies of the project.
3. Extract the crate with the list and an import of the models:
   ```
   aeneas -backend lean crate.llbc -external-names my-models.json -extra-includes=MyModels
   ```
   The calls to the modeled items then use the models instead of axioms. A pattern may
   be mapped only once: a model of an item which Aeneas already models is an error.

The file has the format of `-external-names` (see [emit-json.md](emit-json.md)), plus a
`lean_module` key per entry, which Aeneas ignores. Regenerate it whenever the models
change: the attributes are the source of truth.

The models are trusted: a proof about the extracted code holds of the crate only if each
model behaves like the item it models. Prefer models which may fail (`RustM`) where the
item may panic.

The test `tests/src/third-party-models` uses a mock `bytes` crate, modeled in
`tests/lean/BytesModels.lean` (`tests/external-names/third-party-models.json`).

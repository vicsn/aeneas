module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std RustM

/-! Models of the items of a third-party crate, written in the library of a project.

The test crate `tests/src/third-party-models` uses `bytes`, a mock of the crate of the same name.
Its items are mapped to the definitions below by `tests/external-names/third-party-models.json`,
which is generated from this module, so the attributes are the source of truth:
```
cd tests/lean
lake build BytesModels
lake exe extract_json BytesModels ../external-names/third-party-models.json
```
`extract_json` keeps the models of the modules whose names start with `BytesModels`: the
models of the library of Aeneas are left out, as Aeneas already ships them. -/

namespace BytesModels

/-- `bytes::Error`: `Wrapped` drops its trait object, which nothing reads. -/
@[rust_type "bytes::Error"]
inductive Error where
  | EndOfBuffer
  | Invalid (msg : Str)
  | Wrapped (msg : Str)

/-- `bytes::MAX_LEN`. -/
@[rust_const "bytes::MAX_LEN"]
def MAX_LEN : U16 := 1000#u16

/-- `bytes::Bytes` is modeled by its contents. -/
@[rust_type "bytes::Bytes"]
abbrev Bytes : Type := Slice U8

@[rust_fun "bytes::{bytes::Bytes}::is_empty"]
def Bytes.is_empty (b : Bytes) : RustM Bool := ok (Slice.len b = 0#usize)

/-- Panics if `b` is empty. -/
@[rust_fun "bytes::{bytes::Bytes}::first"]
def Bytes.first (b : Bytes) : RustM U8 := Slice.index_usize b 0#usize

/-- `Buf::remaining` for `&[u8]`. -/
@[rust_fun "bytes::{bytes::Buf<&'0 [u8]>}::remaining"]
def SliceBuf.remaining (s : Slice U8) : RustM Usize := ok (Slice.len s)

/-- `Buf::get_u8` for `&[u8]`: panics if `s` is empty. -/
@[rust_fun "bytes::{bytes::Buf<&'0 [u8]>}::get_u8"]
def SliceBuf.get_u8 (s : Slice U8) : RustM (U8 × Slice U8) := do
  let b ← Slice.index_usize s 0#usize
  ok (b, Slice.drop s 1#usize)

/-- `BufMut::put_u8` for `Vec<u8>`. -/
@[rust_fun "bytes::{bytes::BufMut<alloc::vec::Vec<u8>>}::put_u8"]
def VecBufMut.put_u8 (v : alloc.vec.Vec U8) (b : U8) : RustM (alloc.vec.Vec U8) :=
  alloc.vec.Vec.push v b

end BytesModels

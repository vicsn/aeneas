import ThirdPartyModels.Funs

/-! The definitions extracted from a crate which uses a third-party crate, whose items are mapped
to the models of `BytesModels`. -/

open Aeneas Aeneas.Std RustM

namespace third_party_models

/-- `first_or_zero` returns 0 on empty bytes. -/
theorem first_or_zero_empty (b : BytesModels.Bytes) (h : b.val = []) :
    first_or_zero b = ok 0#u8 := by
  have : Slice.len b = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, h]
  simp [first_or_zero, BytesModels.Bytes.is_empty, this]

/-- `read_len` doesn't read a length from fewer than two bytes. -/
theorem read_len_short (buf : Aeneas.Std.Slice U8) (h : buf.val.length < 2) :
    read_len buf = ok (none, buf) := by
  have : buf.len < 2#usize := by scalar_tac
  simp only [read_len, BytesModels.SliceBuf.remaining, bind_ok, this, ite_true]

end third_party_models

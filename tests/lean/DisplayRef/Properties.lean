module
public import Aeneas
public import DisplayRef.DisplayRef
public section

open Aeneas Aeneas.Std Result

/-! Proofs about the extracted `tests/src/display-ref.rs`, using the specification theorems of the
models of `Display` for `&T` and `str` through `step`. -/

namespace display_ref

theorem display_str_spec (s : Str) (f : core.fmt.Formatter) :
    display_str s f ⦃ r => r = (.Ok (), f) ⦄ := by
  unfold display_str
  step*

theorem display_ref_spec (e : Inner) (f : core.fmt.Formatter) :
    display_ref e f ⦃ r => r = (.Ok (), f) ⦄ := by
  simp only [display_ref, core.fmt.DisplayShared.fmt]
  unfold Inner.Insts.CoreFmtDisplay.fmt
  simp [core.fmt.Formatter.write_str, WP.spec_ok]

end display_ref

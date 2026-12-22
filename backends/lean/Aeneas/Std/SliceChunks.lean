/- Slices split into arrays: `as_chunks`, `as_chunks_mut` and `as_flattened` -/
module
public import Aeneas.Std.Slice
public import Aeneas.Std.Array.Array
public import Aeneas.Std.Array.ArraySlice
public section

@[expose] section

namespace Aeneas.Std

open Result Error WP

/-- The chunk `i` of `l`, for chunks of `N` elements. -/
def List.arrayChunk {T : Type _} (N : Usize) (l : List T) (i : Fin (l.length / N.val)) : Array T N :=
  .from ((l.drop (i.val * N.val)).take N.val) (by
    have h1 : (i.val + 1) * N.val ≤ l.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ i.isLt) (Nat.div_mul_le_self _ _)
    simp only [List.length_take, List.length_drop]
    rw [Nat.add_mul] at h1
    omega)

/-- The complete chunks of `N` elements of `l`, in order. -/
def List.arrayChunks {T : Type _} (N : Usize) (l : List T) : List (Array T N) :=
  List.ofFn (List.arrayChunk N l)

@[simp]
theorem List.arrayChunks_length {T : Type _} (N : Usize) (l : List T) :
    (List.arrayChunks N l).length = l.length / N.val := by
  simp [List.arrayChunks]

/-- The complete chunks of the slice and its other elements. `N = 0` does not compile. -/
@[rust_fun "core::slice::{[@T]}::as_chunks"]
def core.slice.Slice.as_chunks {T : Type _} (N : Usize) (s : Slice T) :
    Result (Slice (Array T N) × Slice T) :=
  if N.val = 0 then fail .panic
  else ok
    (.from (List.arrayChunks N s.val) (by
      rw [List.arrayChunks_length]
      exact Nat.le_trans (Nat.div_le_self _ _) s.property),
     s.drop ⟨ (s.length / N.val) * N.val ⟩)

/-- The elements of the arrays, in order. The length of a slice of arrays fits in `usize`, as
Rust allocates it, unless the elements have no size, in which case the function can panic. -/
@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened"]
def core.slice.SliceArray.as_flattened {T : Type _} {N : Usize} (s : Slice (Array T N)) :
    Result (Slice T) :=
  if h : (s.val.flatMap (·.val)).length ≤ Usize.max then ok (.from (s.val.flatMap (·.val)) h)
  else fail .panic

/-- The mutable version of `as_chunks`. The backward function puts the chunks and the other
elements, whose number the borrows can not change, back in one slice. -/
@[rust_fun "core::slice::{[@T]}::as_chunks_mut"]
def core.slice.Slice.as_chunks_mut {T : Type _} (N : Usize) (s : Slice T) :
    Result ((Slice (Array T N) × Slice T) × ((Slice (Array T N) × Slice T) → Slice T)) := do
  let r ← core.slice.Slice.as_chunks N s
  ok (r, fun (chunks, rest) =>
    if h : (chunks.val.flatMap (·.val) ++ rest.val).length ≤ Usize.max then
      .from (chunks.val.flatMap (·.val) ++ rest.val) h
    else s)

end Aeneas.Std

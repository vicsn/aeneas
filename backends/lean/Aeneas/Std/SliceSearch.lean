/- Binary search on slices -/
module
public import Aeneas.Std.Slice
public import Aeneas.Std.Core.Cmp
public import Aeneas.Std.Core.Result
public import Aeneas.Std.Core.Ops
meta import Aeneas.Std.Slice
meta import Aeneas.Std.Core.Ops
public section

namespace Aeneas.Std

open Result WP

/-! # `slice::binary_search_by` -/

/-- The loop of `slice::binary_search_by`: while `size > 1`, it compares the element at
    `mid = base + size / 2` and keeps `base` if it is greater, else moves `base` to `mid`.
    The number of iterations depends only on the length of the slice. -/
@[expose]
def core.slice.Slice.binary_search_by_loop {T F : Type _}
    (inst : core.ops.function.FnMut F T Ordering) (s : Slice T) (f : F) (base size : Nat) :
    Result (Nat × F) :=
  if 1 < size then
    let half := size / 2
    let mid := base + half
    if hmid : mid < s.length then do
      let (cmp, f) ← inst.call_mut f s.val[mid]
      let base := if cmp = .gt then base else mid
      core.slice.Slice.binary_search_by_loop inst s f base (size - half)
    else fail .panic
  else ok (base, f)
termination_by size
decreasing_by scalar_tac

/-- Model of `slice::binary_search_by`
    (<https://doc.rust-lang.org/std/primitive.slice.html#method.binary_search_by>).
    It calls the comparator on the same elements and in the same order as Rust. -/
@[expose, rust_fun "core::slice::{[@T]}::binary_search_by"]
def core.slice.Slice.binary_search_by {T F : Type _}
    (inst : core.ops.function.FnMut F T Ordering) (s : Slice T) (f : F) :
    Result (core.result.Result Usize Usize) := do
  if s.length = 0 then ok (.Err (Usize.ofNatCore 0 (by scalar_tac)))
  else
    let (base, f) ← core.slice.Slice.binary_search_by_loop inst s f 0 s.length
    if hb : base < s.length then do
      let (cmp, _) ← inst.call_mut f s.val[base]
      if cmp = .eq then ok (.Ok (Usize.ofNatCore base (by scalar_tac)))
      else if cmp = .lt then ok (.Err (Usize.ofNatCore (base + 1) (by scalar_tac)))
      else ok (.Err (Usize.ofNatCore base (by scalar_tac)))
    else fail .panic

/-- The loop of `binary_search_by`, for a comparator which returns `g x` and does not change
    its state: the elements before `base` are not `.gt`, the elements from `base + size` on
    are `.gt`, and so is not `s[base]` once `base` has moved. -/
theorem core.slice.Slice.binary_search_by_loop.spec {T F : Type _}
    (inst : core.ops.function.FnMut F T Ordering) (s : Slice T) (f : F) (g : T → Ordering)
    (hf : ∀ x ∈ s.val, inst.call_mut f x = ok (g x, f))
    (hmono : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
      (g s.val[i] = .gt → g s.val[j] = .gt) ∧ (g s.val[j] = .lt → g s.val[i] = .lt))
    (size base : Nat) (hsize : 1 ≤ size) (hbound : base + size ≤ s.length)
    (hbefore : ∀ k (hk : k < s.length), k < base → g s.val[k] ≠ .gt)
    (hafter : ∀ k (hk : k < s.length), base + size ≤ k → g s.val[k] = .gt)
    (hbase : ∀ (hb : base < s.length), 0 < base → g s.val[base] ≠ .gt) :
    core.slice.Slice.binary_search_by_loop inst s f base size ⦃ r =>
      r.2 = f ∧ ∃ (hr : r.1 < s.length),
        (∀ k (hk : k < s.length), k < r.1 → g s.val[k] ≠ .gt) ∧
        (∀ k (hk : k < s.length), r.1 < k → g s.val[k] = .gt) ∧
        (0 < r.1 → g s.val[r.1] ≠ .gt) ⦄ := by
  induction size using Nat.strong_induction_on generalizing base with
  | _ size ih =>
  rw [binary_search_by_loop]
  split
  · have hmid : base + size / 2 < s.length := by scalar_tac
    simp only [hmid, ↓reduceDIte, hf _ (List.getElem_mem hmid), bind_tc_ok]
    split
    · rename_i hgt
      apply ih (size - size / 2) (by scalar_tac) base (by scalar_tac) (by scalar_tac) hbefore _ hbase
      intro k hk hk'
      by_cases hkm : k = base + size / 2
      · subst hkm; exact hgt
      · exact (hmono _ k hmid hk (by scalar_tac)).1 hgt
    · rename_i hgt
      apply ih (size - size / 2) (by scalar_tac) (base + size / 2) (by scalar_tac) (by scalar_tac)
      · intro k hk hk' hk''
        exact hgt ((hmono k _ hk hmid hk').1 hk'')
      · intro k hk hk'
        exact hafter k hk (by scalar_tac)
      · intro _ _
        exact hgt
  · simp only [spec_ok]
    refine ⟨trivial, by scalar_tac, hbefore, fun k hk hk' => hafter k hk (by scalar_tac), hbase _⟩

/-- `core::slice::{[@T]}::binary_search_by`, for a comparator which returns `g x` and does not
    change its state, on a slice sorted for it (`.lt` elements, then `.eq` elements, then `.gt`
    elements): `Ok i` gives an `.eq` element, and `Err i` the index where all the elements
    before are `.lt` and all the elements from on are `.gt`. -/
@[step]
theorem core.slice.Slice.binary_search_by.spec {T F : Type _}
    (inst : core.ops.function.FnMut F T Ordering) (s : Slice T) (f : F) (g : T → Ordering)
    (hf : ∀ x ∈ s.val, inst.call_mut f x = ok (g x, f))
    (hmono : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
      (g s.val[i] = .gt → g s.val[j] = .gt) ∧ (g s.val[j] = .lt → g s.val[i] = .lt)) :
    core.slice.Slice.binary_search_by inst s f ⦃ r => match r with
      | .Ok i => ∃ (h : i.val < s.length), g s.val[i.val] = .eq
      | .Err i => i.val ≤ s.length ∧
        (∀ k (hk : k < s.length), k < i.val → g s.val[k] = .lt) ∧
        (∀ k (hk : k < s.length), i.val ≤ k → g s.val[k] = .gt) ⦄ := by
  unfold binary_search_by
  split
  · simp only [spec_ok]
    refine ⟨by scalar_tac, fun k hk _ => by scalar_tac, fun k hk _ => by scalar_tac⟩
  · apply spec_bind (binary_search_by_loop.spec inst s f g hf hmono s.length 0 (by scalar_tac)
      (by scalar_tac) (fun k _ hk => by scalar_tac) (fun k hk _ => by scalar_tac)
      (fun _ h => by scalar_tac))
    rintro ⟨base, f'⟩ ⟨rfl, hb, hbefore, hafter, hbase⟩
    simp only at hb hbefore hafter hbase
    simp only [hb, ↓reduceDIte, hf _ (List.getElem_mem hb), bind_tc_ok]
    split
    · simp only [spec_ok]
      exact ⟨hb, by assumption⟩
    · rename_i hne
      split
      · rename_i hlt
        simp only [spec_ok]
        refine ⟨by scalar_tac, fun k hk hk' => ?_, fun k hk hk' => hafter k hk (by scalar_tac)⟩
        by_cases hkb : k = base
        · subst hkb; exact hlt
        · exact (hmono k base hk hb (by scalar_tac)).2 hlt
      · rename_i hlt
        have hgt : g s.val[base] = .gt := by
          revert hne hlt; cases g s.val[base] <;> simp
        simp only [spec_ok]
        refine ⟨by scalar_tac, fun k hk hk' => ?_, fun k hk hk' => ?_⟩
        · have := hbase (by scalar_tac)
          contradiction
        · by_cases hkb : k = base
          · subst hkb; exact hgt
          · exact (hmono base k hb hk (by scalar_tac)).1 hgt

/-! # `slice::binary_search` -/

/-- The closure `|p| p.cmp(x)` of `slice::binary_search`: its state is `x`. -/
@[expose]
def core.slice.Slice.binary_search.closure {T : Type _} (inst : core.cmp.Ord T) :
    core.ops.function.FnMut T T Ordering := {
  FnOnceInst := { call_once := fun x p => inst.cmp p x }
  call_mut := fun x p => do
    let o ← inst.cmp p x
    ok (o, x)
}

/-- Model of `slice::binary_search`
    (<https://doc.rust-lang.org/std/primitive.slice.html#method.binary_search>): as in Rust,
    `binary_search_by` with the comparator `|p| p.cmp(x)`. -/
@[expose, rust_fun "core::slice::{[@T]}::binary_search"]
def core.slice.Slice.binary_search {T : Type _} (inst : core.cmp.Ord T) (s : Slice T) (x : T) :
    Result (core.result.Result Usize Usize) :=
  core.slice.Slice.binary_search_by (core.slice.Slice.binary_search.closure inst) s x

/-- `core::slice::{[@T]}::binary_search`, for an `Ord` instance whose `cmp` is a lawful
    comparison `cmp`, on a strictly sorted slice: `Ok i` iff `s[i] = x`, and `Err i` is the
    index where `x` can be inserted. -/
@[step]
theorem core.slice.Slice.binary_search.spec {T : Type _} (inst : core.cmp.Ord T)
    (cmp : T → T → Ordering) [_root_.Std.TransCmp cmp] [_root_.Std.LawfulEqCmp cmp]
    (hcmp : ∀ a b, inst.cmp a b = ok (cmp a b)) (s : Slice T) (x : T)
    (hsorted : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
      cmp s.val[i] s.val[j] = .lt) :
    core.slice.Slice.binary_search inst s x ⦃ r => match r with
      | .Ok i => ∃ (h : i.val < s.length), s.val[i.val] = x
      | .Err i => i.val ≤ s.length ∧ x ∉ s.val ∧
        (∀ k (hk : k < s.length), k < i.val → cmp s.val[k] x = .lt) ∧
        (∀ k (hk : k < s.length), i.val ≤ k → cmp s.val[k] x = .gt) ⦄ := by
  unfold binary_search
  apply WP.spec_mono (binary_search_by.spec _ s x (fun y => cmp y x)
    (by intro y _; simp [binary_search.closure, hcmp]) ?_)
  · rintro (i | i) h
    · obtain ⟨hi, h⟩ := h
      exact ⟨hi, _root_.Std.LawfulEqCmp.eq_of_compare h⟩
    · obtain ⟨hi, hlt, hgt⟩ := h
      refine ⟨hi, ?_, hlt, hgt⟩
      intro hmem
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hmem
      by_cases hki : k < i.val
      · have := hlt k hk hki
        simp [hkx, _root_.Std.ReflCmp.compare_self] at this
      · have := hgt k hk (by scalar_tac)
        simp [hkx, _root_.Std.ReflCmp.compare_self] at this
  · intro i j hi hj hij
    have hij' := hsorted i j hi hj hij
    constructor
    · intro h
      rw [_root_.Std.OrientedCmp.gt_iff_lt] at h ⊢
      exact _root_.Std.TransCmp.lt_trans h hij'
    · intro h
      exact _root_.Std.TransCmp.lt_trans hij' h

/-! # `slice::partition_point` -/

/-- The closure `|x| if pred(x) { Less } else { Greater }` of `slice::partition_point`: its
    state is `pred`. -/
@[expose]
def core.slice.Slice.partition_point.closure {T P : Type _}
    (inst : core.ops.function.FnMut P T Bool) : core.ops.function.FnMut P T Ordering := {
  FnOnceInst := { call_once := fun p x => do
    let b ← inst.FnOnceInst.call_once p x
    ok (if b then .lt else .gt) }
  call_mut := fun p x => do
    let (b, p) ← inst.call_mut p x
    ok (if b then .lt else .gt, p)
}

/-- Model of `slice::partition_point`
    (<https://doc.rust-lang.org/std/primitive.slice.html#method.partition_point>): as in Rust,
    `binary_search_by` with the comparator `|x| if pred(x) { Less } else { Greater }`, and the
    index of its result. -/
@[expose, rust_fun "core::slice::{[@T]}::partition_point"]
def core.slice.Slice.partition_point {T P : Type _} (inst : core.ops.function.FnMut P T Bool)
    (s : Slice T) (pred : P) : Result Usize := do
  let r ← core.slice.Slice.binary_search_by (core.slice.Slice.partition_point.closure inst) s pred
  match r with
  | .Ok i => ok i
  | .Err i => ok i

/-- The prefix of the elements which satisfy `p` has length `i` if the elements before `i`
    satisfy `p` and the others do not. -/
theorem List.length_takeWhile_eq_of_getElem {α : Type _} (p : α → Bool) (l : List α) (i : Nat)
    (hi : i ≤ l.length) (h1 : ∀ k (hk : k < l.length), k < i → p l[k] = true)
    (h2 : ∀ k (hk : k < l.length), i ≤ k → p l[k] = false) :
    (l.takeWhile p).length = i := by
  induction l generalizing i with
  | nil => simp_all
  | cons a l ih =>
    rcases i with _ | i
    · have := h2 0 (by simp) (le_refl _)
      simp_all
    · have ha := h1 0 (by simp) (by scalar_tac)
      simp only [List.getElem_cons_zero] at ha
      simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons]
      have h1' : ∀ k (hk : k < l.length), k < i → p l[k] = true := fun k hk hk' =>
        h1 (k + 1) (by simp; scalar_tac) (by scalar_tac)
      have h2' : ∀ k (hk : k < l.length), i ≤ k → p l[k] = false := fun k hk hk' =>
        h2 (k + 1) (by simp; scalar_tac) (by scalar_tac)
      rw [ih i (by simp at hi; scalar_tac) h1' h2']

/-- `core::slice::{[@T]}::partition_point`, for a predicate which returns `p x` and does not
    change its state, on a slice partitioned by `p` (the elements which satisfy `p` come first):
    the length of the longest prefix of the slice which satisfies `p`. -/
@[step]
theorem core.slice.Slice.partition_point.spec {T P : Type _}
    (inst : core.ops.function.FnMut P T Bool) (s : Slice T) (pred : P) (p : T → Bool)
    (hf : ∀ x ∈ s.val, inst.call_mut pred x = ok (p x, pred))
    (hpart : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
      p s.val[j] = true → p s.val[i] = true) :
    core.slice.Slice.partition_point inst s pred ⦃ r =>
      r.val = (s.val.takeWhile p).length ∧ r.val ≤ s.length ⦄ := by
  unfold partition_point
  apply spec_bind (binary_search_by.spec _ s pred (fun x => if p x then .lt else .gt)
    (by intro x hx; simp [partition_point.closure, hf x hx]) ?_)
  · rintro (i | i) h
    · obtain ⟨_, h⟩ := h
      split at h <;> simp at h
    · obtain ⟨hi, hlt, hgt⟩ := h
      simp only [spec_ok]
      refine ⟨?_, hi⟩
      symm
      apply List.length_takeWhile_eq_of_getElem p s.val i.val hi
      · intro k hk hk'
        have := hlt k hk hk'
        split at this <;> simp_all
      · intro k hk hk'
        have := hgt k hk hk'
        split at this <;> simp_all
  · intro i j hi hj hij
    constructor
    · intro h
      split at h
      · simp at h
      · rename_i hpi
        have : p s.val[j] = false := by
          by_contra hpj
          exact hpi (hpart i j hi hj hij (by simpa using hpj))
        simp [this]
    · intro h
      split at h
      · rename_i hpj
        simp [hpart i j hi hj hij hpj]
      · simp at h

/-- The loop of `binary_search_by`, for any comparator which returns: `base` stays an index of
    the slice. -/
theorem core.slice.Slice.binary_search_by_loop.spec_lt_length {T F : Type _}
    (inst : core.ops.function.FnMut F T Ordering) (s : Slice T)
    (hf : ∀ f x, x ∈ s.val → inst.call_mut f x ⦃ _ => True ⦄)
    (f : F) (size base : Nat) (hsize : 1 ≤ size) (hbound : base + size ≤ s.length) :
    core.slice.Slice.binary_search_by_loop inst s f base size ⦃ r => r.1 < s.length ⦄ := by
  induction size using Nat.strong_induction_on generalizing base f with
  | _ size ih =>
  rw [binary_search_by_loop]
  split
  · have hmid : base + size / 2 < s.length := by scalar_tac
    simp only [hmid, ↓reduceDIte]
    apply spec_bind (hf f _ (List.getElem_mem hmid))
    rintro ⟨cmp, f'⟩ -
    simp only
    split
    · exact ih (size - size / 2) (by scalar_tac) f' base (by scalar_tac) (by scalar_tac)
    · exact ih (size - size / 2) (by scalar_tac) f' (base + size / 2) (by scalar_tac)
        (by scalar_tac)
  · simp only [spec_ok]
    scalar_tac

/-- `core::slice::{[@T]}::binary_search_by`, for any comparator which returns: `Ok i` is an index
    of the slice, and `Err i` is at most its length. -/
theorem core.slice.Slice.binary_search_by.spec_le_length {T F : Type _}
    (inst : core.ops.function.FnMut F T Ordering) (s : Slice T) (f : F)
    (hf : ∀ f x, x ∈ s.val → inst.call_mut f x ⦃ _ => True ⦄) :
    core.slice.Slice.binary_search_by inst s f ⦃ r => match r with
      | .Ok i => i.val < s.length
      | .Err i => i.val ≤ s.length ⦄ := by
  unfold binary_search_by
  split
  · simp only [spec_ok]
    scalar_tac
  · apply spec_bind (binary_search_by_loop.spec_lt_length inst s hf f s.length 0 (by scalar_tac)
      (by scalar_tac))
    rintro ⟨base, f'⟩ hb
    simp only at hb
    simp only [hb, ↓reduceDIte]
    apply spec_bind (hf f' _ (List.getElem_mem hb))
    rintro ⟨cmp, f''⟩ -
    simp only
    split
    · simp only [spec_ok]
      scalar_tac
    · split <;> simp only [spec_ok] <;> scalar_tac

/-- `core::slice::{[@T]}::partition_point`, for any predicate which returns (it may change its
    state and the slice need not be partitioned): the result is at most the length of the
    slice. -/
theorem core.slice.Slice.partition_point.spec_le_length {T P : Type _}
    (inst : core.ops.function.FnMut P T Bool) (s : Slice T) (pred : P)
    (hf : ∀ pred x, x ∈ s.val → inst.call_mut pred x ⦃ _ => True ⦄) :
    core.slice.Slice.partition_point inst s pred ⦃ r => r.val ≤ s.length ⦄ := by
  unfold partition_point
  apply spec_bind (binary_search_by.spec_le_length _ s pred ?_)
  · rintro (i | i) h <;> simp only [spec_ok] <;> scalar_tac
  · intro p x hx
    simp only [partition_point.closure]
    apply spec_bind (hf p x hx)
    rintro ⟨b, p'⟩ -
    simp [spec_ok]

/-! ## Examples of the documentation of `partition_point` -/

/-- A pure predicate as a closure whose state is the predicate. -/
private def predFnMut : core.ops.function.FnMut (Nat → Bool) Nat Bool := {
  FnOnceInst := { call_once := fun p x => ok (p x) }
  call_mut := fun p x => ok (p x, p)
}

/-- `partition_point` with a pure predicate on a list of natural numbers. -/
private def partitionPointNat (l : List Nat) (p : Nat → Bool)
    (h : l.length ≤ Usize.max := by scalar_tac) : Result Nat := do
  let i ← core.slice.Slice.partition_point predFnMut (Slice.from l h) p
  ok i.val

#guard (partitionPointNat [1, 2, 3, 3, 5, 6, 7] (· < 5)).reducesTo 4
#guard (partitionPointNat [1, 2, 3] (fun _ => true)).reducesTo 3
#guard (partitionPointNat [1, 2, 3] (fun _ => false)).reducesTo 0
#guard (partitionPointNat [] (fun _ => true)).reducesTo 0
#guard (partitionPointNat [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55] (· ≤ 42)).reducesTo 12

end Aeneas.Std

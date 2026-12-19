/- Specifications of `collect` and `Vec::extend` for iterators which yield a known list -/
module
public import Aeneas.Std.SliceIter
public import Aeneas.Std.Alloc.Vec.IntoIter
public import Aeneas.Std.Array.IntoIter
public section

namespace Aeneas.Std

open Result WP core.iter.traits.iterator

/-- `Yields inst it l`: calling `next` on `it`, then on the iterators it returns, returns the items
    of `l` and then `None`. Every call returns. -/
inductive core.iter.traits.iterator.Iterator.Yields {I : Type u} {T : Type v}
    (inst : core.iter.traits.iterator.Iterator I T) : I → List T → Prop where
  | nil (it it' : I) : inst.next it = ok (none, it') → Iterator.Yields inst it []
  | cons (it it' : I) (x : T) (l : List T) :
    inst.next it = ok (some x, it') → Iterator.Yields inst it' l → Iterator.Yields inst it (x :: l)

namespace core.iter.traits.iterator.Iterator.Yields

/-! ## `collect` and `extend` -/

theorem iterToList {I : Type u} {T : Type v} {inst : Iterator I T} {it : I} {l : List T}
    (h : Yields inst it l) (acc : List T) :
    alloc.vec.FromIteratorVec.iterToList inst it acc = ok (acc.reverse ++ l) := by
  induction h generalizing acc with
  | nil it it' hn =>
    rw [alloc.vec.FromIteratorVec.iterToList]
    simp [hn]
  | cons it it' x l hn _ ih =>
    rw [alloc.vec.FromIteratorVec.iterToList]
    simp [hn, ih]

/-- `collect` into a `Vec` of an iterator which yields `l`. -/
theorem collect {I : Type} {T : Type} {inst : Iterator I T} {it : I} {l : List T}
    (h : Yields inst it l) (hl : l.length ≤ Usize.max) :
    Iterator.collect.default inst (core.iter.traits.collect.FromIteratorVec T) it
    ⦃ v => v.val = l ⦄ := by
  simp [Iterator.collect.default, alloc.vec.FromIteratorVec.from_iter, h.iterToList, hl, spec_ok]

/-- The loop of `Vec::extend` on an iterator which yields `l`. -/
theorem extend_loop {I : Type u} {T : Type v} {inst : Iterator I T} {it : I} {l : List T}
    (h : Yields inst it l) (v : alloc.vec.Vec T) (hl : v.length + l.length ≤ Usize.max) :
    alloc.vec.Vec.extend_loop inst v it ⦃ v' => v'.val = v.val ++ l ⦄ := by
  induction h generalizing v with
  | nil it it' hn =>
    rw [alloc.vec.Vec.extend_loop]
    simp [hn, spec_ok]
  | cons it it' x l hn _ ih =>
    rw [alloc.vec.Vec.extend_loop]
    simp only [hn, bind_ok, uncurry_apply_pair]
    simp only [List.length_cons] at hl
    apply spec_bind (alloc.vec.Vec.push_spec v x (by scalar_tac))
    intro v1 hv1
    have hl1 : v1.length + l.length ≤ Usize.max := by
      simp only [alloc.vec.Vec.length, hv1, List.length_append, List.length_singleton]
      scalar_tac
    apply spec_mono (ih v1 hl1)
    intro v' hv'
    simp [hv', hv1]

/-- `Vec::extend` with an iterator which yields `l`. -/
theorem extend {I : Type u} {T : Type v} {IntoIter : Type w}
    (inst : core.iter.traits.collect.IntoIterator I T IntoIter) (x : I) (it : IntoIter)
    (hx : inst.into_iter x = ok it) {l : List T} (h : Yields inst.iteratorInst it l)
    (v : alloc.vec.Vec T) (hl : v.length + l.length ≤ Usize.max) :
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend inst v x
    ⦃ v' => v'.val = v.val ++ l ⦄ := by
  simp only [alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend, hx, bind_ok]
  exact h.extend_loop v hl

/-- The fold loop on an iterator which yields `l`, with a closure which returns `g acc x` and keeps
    its state: `l.foldl g acc`. -/
theorem fold_loop {I : Type u} {T : Type v} {B : Type w} {F : Type x}
    {inst : Iterator I T} {fInst : core.ops.function.FnMut F (B × T) B} {it : I} {l : List T}
    (h : Yields inst it l) (st : F) (g : B → T → B)
    (hg : ∀ acc, ∀ x ∈ l, fInst.call_mut st (acc, x) = ok (g acc x, st)) (acc : B) :
    Iterator.fold_loop inst fInst it acc st = ok (l.foldl g acc) := by
  induction h generalizing acc with
  | nil it it' hn =>
    rw [Iterator.fold_loop]
    simp [hn]
  | cons it it' x l hn _ ih =>
    rw [Iterator.fold_loop]
    simp [hn, hg acc x (by simp), ih (fun a y hy => hg a y (by simp [hy]))]

/-- `reduce` on an iterator which yields `l`, with a closure which returns `g acc x` and keeps its
    state: `None` if `l` is empty, and the fold of the tail of `l` from its head otherwise. -/
theorem reduce {I : Type u} {T : Type v} {F : Type w}
    {inst : Iterator I T} {fInst : core.ops.function.FnMut F (T × T) T} {it : I} {l : List T}
    (h : Yields inst it l) (st : F) (g : T → T → T)
    (hg : ∀ acc, ∀ x ∈ l, fInst.call_mut st (acc, x) = ok (g acc x, st)) :
    Iterator.reduce.default inst fInst it st = ok (l.head?.map (fun hd => l.tail.foldl g hd)) := by
  cases h with
  | nil _ it' hn => simp [Iterator.reduce.default, hn]
  | cons _ it' x l hn hl =>
    simp [Iterator.reduce.default, hn,
      hl.fold_loop st g (fun acc y hy => hg acc y (by simp [hy])) x]

/-! ## Iterators of the standard library -/

/-- `Copied` of an iterator which yields `l` yields `l`. -/
theorem copied {I : Type u} {T : Type v} {inst : Iterator I T} {it : I} {l : List T}
    (h : Yields inst it l) (copyInst : core.marker.Copy T) :
    Yields (core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator inst copyInst)
      ⟨it⟩ l := by
  induction h with
  | nil it it' hn =>
    apply Yields.nil _ ⟨it'⟩
    simp [core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next, hn]
  | cons it it' x l hn _ ih =>
    apply Yields.cons _ ⟨it'⟩ x l _ ih
    simp [core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next, hn]

/-- A slice iterator yields the remaining elements of the slice. -/
theorem sliceIter {T : Type u} (it : core.slice.iter.Iter T) :
    Yields (IteratorSliceIter T) it (it.slice.val.drop it.i) := by
  generalize hn : it.slice.length - it.i = n
  induction n generalizing it with
  | zero =>
    have hle : it.slice.length ≤ it.i := by omega
    rw [List.drop_eq_nil_of_le (by simpa using hle)]
    apply Yields.nil it it
    simp only [core.slice.iter.IteratorSliceIter.next]
    split
    · scalar_tac
    · rfl
  | succ n ih =>
    have hlt : it.i < it.slice.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hlt]
    apply Yields.cons it { it with i := it.i + 1 }
    · simp only [core.slice.iter.IteratorSliceIter.next]
      split
      · rfl
      · scalar_tac
    · exact ih { it with i := it.i + 1 } (by simp only; omega)

/-- The iterator of an array by value yields its remaining elements. -/
theorem arrayIntoIter {T : Type u} {N : Usize} (it : core.array.iter.IntoIter T N) :
    Yields (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N) it
      (it.data.val.drop it.i) := by
  generalize hn : it.data.val.length - it.i = n
  induction n generalizing it with
  | zero =>
    have hle : it.data.val.length ≤ it.i := by omega
    rw [List.drop_eq_nil_of_le hle]
    apply Yields.nil it it
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
    split
    · omega
    · rfl
  | succ n ih =>
    have hlt : it.i < it.data.val.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    apply Yields.cons it { it with i := it.i + 1 }
    · simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
      split
      · rfl
      · omega
    · exact ih { it with i := it.i + 1 } (by simp only; omega)

/-- The iterator of a `Vec` yields its elements. -/
theorem vecIntoIter {T : Type u} (v : alloc.vec.into_iter.IntoIter T) :
    Yields (IteratorVecIntoIter T) v (alloc.vec.Vec.val v) := by
  generalize hl : alloc.vec.Vec.val v = l
  induction l generalizing v with
  | nil =>
    apply Yields.nil v v
    simp only [alloc.vec.into_iter.IteratorIntoIter.next]
    split <;> simp_all
  | cons x l ih =>
    have hb : l.length ≤ Usize.max := by
      have := alloc.vec.Vec.property v
      simp only [hl, List.length_cons] at this
      omega
    apply Yields.cons v (alloc.vec.Vec.from l hb)
    · simp only [alloc.vec.into_iter.IteratorIntoIter.next]
      split <;> simp_all
    · exact ih _ (by simp)

/-- `Map` of an iterator which yields `l`, with a closure which returns `g x` and keeps its
    state. -/
theorem map {I : Type u} {T : Type v} {B : Type w} {F : Type x}
    {inst : Iterator I T} {fInst : core.ops.function.FnMut F T B} {it : I} {l : List T}
    (h : Yields inst it l) (st : F) (g : T → B)
    (hg : ∀ x ∈ l, fInst.call_mut st x = ok (g x, st)) :
    Yields (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator inst fInst) ⟨it, st⟩
      (l.map g) := by
  induction h with
  | nil it it' hn =>
    apply Yields.nil _ ⟨it', st⟩
    simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, hn]
  | cons it it' x l hn _ ih =>
    apply Yields.cons _ ⟨it', st⟩
    · simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, hn,
        hg x (by simp)]
    · exact ih (fun y hy => hg y (by simp [hy]))

/-- `Map` of an iterator which yields `l`, with a closure which keeps its state and returns the
    items of `l'`. -/
theorem map_forall₂ {I : Type u} {T : Type v} {B : Type w} {F : Type x}
    {inst : Iterator I T} {fInst : core.ops.function.FnMut F T B} {it : I} {l : List T}
    (h : Yields inst it l) (st : F) {l' : List B}
    (hl' : List.Forall₂ (fun x y => fInst.call_mut st x = ok (y, st)) l l') :
    Yields (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator inst fInst) ⟨it, st⟩
      l' := by
  induction h generalizing l' with
  | nil it it' hn =>
    cases hl'
    apply Yields.nil _ ⟨it', st⟩
    simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, hn]
  | cons it it' x l hn _ ih =>
    cases hl' with
    | cons hxy hl' =>
      apply Yields.cons _ ⟨it', st⟩
      · simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, hn, hxy]
      · exact ih hl'

/-- An iterator yields the same items from two states on which `next` returns the same. -/
theorem of_next_eq {I : Type u} {T : Type v} {inst : Iterator I T} {a b : I} {l : List T}
    (hn : inst.next a = inst.next b) (h : Yields inst b l) : Yields inst a l := by
  cases h with
  | nil _ b' hb => exact Yields.nil a b' (hn.trans hb)
  | cons _ b' x l hb hl => exact Yields.cons a b' x l (hn.trans hb) hl

/-- `Filter` of an iterator which yields `l`, with a predicate which returns `g x` and keeps its
    state, yields the items of `l` on which `g` holds. -/
theorem filter {I : Type u} {T : Type v} {P : Type w}
    {inst : Iterator I T} {pInst : core.ops.function.FnMut P T Bool} {it : I} {l : List T}
    (h : Yields inst it l) (st : P) (g : T → Bool)
    (hg : ∀ x ∈ l, pInst.call_mut st x = ok (g x, st)) :
    Yields (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator inst pInst)
      ⟨it, st⟩ (l.filter g) := by
  induction h with
  | nil it it' hn =>
    apply Yields.nil _ ⟨it', st⟩
    simp only [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next]
    rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next_loop]
    simp [hn]
  | cons it it' x l hn _ ih =>
    have ih := ih (fun y hy => hg y (by simp [hy]))
    have hx := hg x (by simp)
    -- The `next` of the adapter from `it` is the `next` from `it'` when `x` is skipped.
    have hstep : (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator inst
        pInst).next ⟨it, st⟩ =
        if g x then ok (some x, ⟨it', st⟩)
        else (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator inst
          pInst).next ⟨it', st⟩ := by
      simp only [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next]
      rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next_loop]
      cases hgx : g x <;>
        simp [hn, hx, hgx]
    cases hgx : g x
    · simp only [List.filter_cons, hgx, Bool.false_eq_true, ↓reduceIte]
      exact of_next_eq (hstep.trans (by rw [hgx]; rfl)) ih
    · simp only [List.filter_cons, hgx, ↓reduceIte]
      exact Yields.cons _ ⟨it', st⟩ x _ (hstep.trans (by rw [hgx]; rfl)) ih

theorem usize_sub_one {n : Usize} (h : n.val ≠ 0) :
    ∃ n', n - 1#usize = ok n' ∧ n'.val = n.val - 1 := by
  have := UScalar.sub_equiv n 1#usize
  split at this
  · rename_i z hz
    exact ⟨z, by simpa using hz, by scalar_tac⟩
  · scalar_tac
  · contradiction

/-- `Take` of an iterator which yields `l` yields the first `n` items of `l`. -/
theorem take {I : Type u} {T : Type v} {inst : Iterator I T} {it : I} {l : List T}
    (h : Yields inst it l) (n : Usize) :
    Yields (IteratorTake inst) ⟨it, n⟩ (l.take n.val) := by
  induction h generalizing n with
  | nil it it' hn =>
    rw [List.take_nil]
    by_cases hn0 : n.val = 0
    · apply Yields.nil _ ⟨it, n⟩
      simp [core.iter.adapters.take.IteratorTake.next, hn0]
    · obtain ⟨n', hsub, -⟩ := usize_sub_one hn0
      apply Yields.nil _ ⟨it', n'⟩
      simp [core.iter.adapters.take.IteratorTake.next, hn0, hsub, hn]
  | cons it it' x l hn _ ih =>
    by_cases hn0 : n.val = 0
    · rw [hn0, List.take_zero]
      apply Yields.nil _ ⟨it, n⟩
      simp [core.iter.adapters.take.IteratorTake.next, hn0]
    · obtain ⟨n', hsub, hn'⟩ := usize_sub_one hn0
      have : n.val = n'.val + 1 := by omega
      rw [this, List.take_succ_cons]
      apply Yields.cons _ ⟨it', n'⟩
      · simp [core.iter.adapters.take.IteratorTake.next, hn0, hsub, hn]
      · exact ih n'

/-- A closure which returns on the items of `l` and keeps its state returns the items of a list. -/
theorem exists_forall₂ {T : Type u} {B : Type v} {F : Type w}
    (fInst : core.ops.function.FnMut F T B) (st : F) (l : List T)
    (h : ∀ x ∈ l, ∃ y, fInst.call_mut st x = ok (y, st)) :
    ∃ l', List.Forall₂ (fun x y => fInst.call_mut st x = ok (y, st)) l l' := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons x l ih =>
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨l', hl'⟩ := ih (fun z hz => h z (by simp [hz]))
    exact ⟨y :: l', .cons hy hl'⟩

/-- The list returned by a closure which returns `g x` is the image of `g`. -/
theorem forall₂_eq_map {T : Type u} {B : Type v} {F : Type w}
    (fInst : core.ops.function.FnMut F T B) (st : F) {l : List T} {l' : List B}
    (h : List.Forall₂ (fun x y => fInst.call_mut st x = ok (y, st)) l l') (g : T → B)
    (hg : ∀ x ∈ l, fInst.call_mut st x = ok (g x, st)) : l' = l.map g := by
  induction h with
  | nil => rfl
  | @cons x y l l' hxy _ ih =>
    rw [hg x (by simp), Result.ok.injEq, Prod.mk.injEq] at hxy
    simp only [List.map_cons, hxy.1, ih (fun z hz => hg z (by simp [hz]))]

end core.iter.traits.iterator.Iterator.Yields

/-! ## `collect` of the iterators of slices -/

/-- `collect` into a `Vec` of `Map` over a slice iterator, with a closure which returns `g x` and
    keeps its state: the images of the remaining elements. -/
theorem core.iter.traits.iterator.Iterator.collect.default.map_slice_iter.spec_map
    {T B F : Type} (fInst : core.ops.function.FnMut F T B) (g : T → B)
    (m : core.iter.adapters.map.Map (core.slice.iter.Iter T) F)
    (hg : ∀ x ∈ m.iter.slice.val, fInst.call_mut m.f x = ok (g x, m.f)) :
    Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator (IteratorSliceIter T) fInst)
      (core.iter.traits.collect.FromIteratorVec B) m
    ⦃ v => v.val = (m.iter.slice.val.drop m.iter.i).map g ⦄ := by
  have h := (Iterator.Yields.sliceIter m.iter).map (fInst := fInst) m.f g
    (fun x hx => hg x (List.mem_of_mem_drop hx))
  exact h.collect (by simp only [List.length_map, List.length_drop]; scalar_tac)

/-- `s.iter().map(f).collect::<Vec<_>>()`, with a closure which returns `g x` and keeps its
    state: `s.val.map g`. -/
theorem core.iter.traits.iterator.Iterator.collect.default.slice_iter_map.spec
    {T B F : Type} (fInst : core.ops.function.FnMut F T B) (g : T → B) (s : Slice T) (st : F)
    (hg : ∀ x ∈ s.val, fInst.call_mut st x = ok (g x, st)) :
    (do
      let it ← core.slice.Slice.iter s
      let m ← Iterator.map.default (IteratorSliceIter T) fInst it st
      Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator (IteratorSliceIter T)
          fInst)
        (core.iter.traits.collect.FromIteratorVec B) m)
    ⦃ v => v.val = s.val.map g ⦄ := by
  simp only [core.slice.Slice.iter, Iterator.map.default_eq, bind_ok]
  apply spec_mono (collect.default.map_slice_iter.spec_map fInst g ⟨⟨s, 0⟩, st⟩ hg)
  intro v hv
  simpa using hv

/-- `collect` into a `Vec` of `Map` over a slice iterator, with a closure which returns and keeps
    its state: for every `g` describing the closure on the elements of the slice, the images by `g`
    of the remaining elements. -/
@[step]
theorem core.iter.traits.iterator.Iterator.collect.default.map_slice_iter.spec
    {T B F : Type} (fInst : core.ops.function.FnMut F T B)
    (m : core.iter.adapters.map.Map (core.slice.iter.Iter T) F)
    (hf : ∀ x ∈ m.iter.slice.val, ∃ y, fInst.call_mut m.f x = ok (y, m.f)) :
    Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator (IteratorSliceIter T) fInst)
      (core.iter.traits.collect.FromIteratorVec B) m
    ⦃ v => v.val.length = (m.iter.slice.val.drop m.iter.i).length ∧
      ∀ g : T → B, (∀ x ∈ m.iter.slice.val, fInst.call_mut m.f x = ok (g x, m.f)) →
        v.val = (m.iter.slice.val.drop m.iter.i).map g ⦄ := by
  obtain ⟨l', hl'⟩ := Iterator.Yields.exists_forall₂ fInst m.f (m.iter.slice.val.drop m.iter.i)
    (fun x hx => hf x (List.mem_of_mem_drop hx))
  have h := (Iterator.Yields.sliceIter m.iter).map_forall₂ (fInst := fInst) m.f hl'
  apply spec_mono (h.collect (by rw [← hl'.length_eq]; simp only [List.length_drop]; scalar_tac))
  intro v hv
  refine ⟨by rw [hv, hl'.length_eq], fun g hg => ?_⟩
  rw [hv]
  exact Iterator.Yields.forall₂_eq_map fInst m.f hl' g
    (fun x hx => hg x (List.mem_of_mem_drop hx))

/-- `collect` into a `Vec` of `Take` over a slice iterator: the first `n` remaining elements. -/
@[step]
theorem core.iter.traits.iterator.Iterator.collect.default.take_slice_iter.spec
    {T : Type} (t : core.iter.adapters.take.Take (core.slice.iter.Iter T)) :
    Iterator.collect.default (IteratorTake (IteratorSliceIter T))
      (core.iter.traits.collect.FromIteratorVec T) t
    ⦃ v => v.val = (t.iter.slice.val.drop t.iter.i).take t.n.val ⦄ := by
  have h := (Iterator.Yields.sliceIter t.iter).take t.n
  exact h.collect (by simp only [List.length_take, List.length_drop]; scalar_tac)

/-- `s.into_iter().take(n).collect::<Vec<_>>()` with `n` at least the length of `s`: the elements
    of `s`. -/
theorem core.iter.traits.iterator.Iterator.collect.default.slice_into_iter_take.spec
    {T : Type} (s : Slice T) (n : Usize) (hn : s.length ≤ n.val) :
    (do
      let it ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s
      let t ← (IteratorSliceIter T).take it n
      Iterator.collect.default (IteratorTake (IteratorSliceIter T))
        (core.iter.traits.collect.FromIteratorVec T) t)
    ⦃ v => v.val = s.val ⦄ := by
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok,
    IteratorSliceIter, Iterator.take.default]
  apply spec_mono (collect.default.take_slice_iter.spec ⟨⟨s, 0⟩, n⟩)
  intro v hv
  simp only [List.drop_zero] at hv
  rw [hv, List.take_of_length_le (by simpa using hn)]

/-- `collect` into a `Vec` of `Take` over the iterator of an array by value: the first `n`
    remaining elements. -/
@[step]
theorem core.iter.traits.iterator.Iterator.collect.default.take_array_into_iter.spec
    {T : Type} {N : Usize} (t : core.iter.adapters.take.Take (core.array.iter.IntoIter T N)) :
    Iterator.collect.default
      (IteratorTake (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N))
      (core.iter.traits.collect.FromIteratorVec T) t
    ⦃ v => v.val = (t.iter.data.val.drop t.iter.i).take t.n.val ⦄ := by
  have h := (Iterator.Yields.arrayIntoIter t.iter).take t.n
  exact h.collect (by
    simp only [List.length_take, List.length_drop, Array.property]
    have := N.hBounds
    scalar_tac)

/-! ## `extend` with the iterators of vectors -/

/-- `v.extend(w.into_iter().map(f))`, with a closure which returns `g x` and keeps its state:
    `v ++ w.map g`. -/
theorem alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend.map_vec_into_iter.spec_map
    {T B F : Type} (fInst : core.ops.function.FnMut F T B) (g : T → B) (v : alloc.vec.Vec B)
    (m : core.iter.adapters.map.Map (alloc.vec.into_iter.IntoIter T) F)
    (hg : ∀ x ∈ alloc.vec.Vec.val m.iter, fInst.call_mut m.f x = ok (g x, m.f))
    (hl : v.length + (alloc.vec.Vec.val m.iter).length ≤ Usize.max) :
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
      (core.iter.traits.collect.IntoIterator.Blanket
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator (IteratorVecIntoIter T)
          fInst)) v m
    ⦃ v' => v'.val = v.val ++ (alloc.vec.Vec.val m.iter).map g ⦄ := by
  have h := (Iterator.Yields.vecIntoIter m.iter).map (fInst := fInst) m.f g hg
  exact Iterator.Yields.extend _ m m rfl h v (by simpa using hl)

/-- `v.extend(w.into_iter().map(f))`, with a closure which returns and keeps its state: for every
    `g` describing the closure on the elements of `w`, `v ++ w.map g`. -/
@[step]
theorem alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend.map_vec_into_iter.spec
    {T B F : Type} (fInst : core.ops.function.FnMut F T B) (v : alloc.vec.Vec B)
    (m : core.iter.adapters.map.Map (alloc.vec.into_iter.IntoIter T) F)
    (hf : ∀ x ∈ alloc.vec.Vec.val m.iter, ∃ y, fInst.call_mut m.f x = ok (y, m.f))
    (hl : v.length + (alloc.vec.Vec.val m.iter).length ≤ Usize.max) :
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
      (core.iter.traits.collect.IntoIterator.Blanket
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator (IteratorVecIntoIter T)
          fInst)) v m
    ⦃ v' => v'.val.length = v.val.length + (alloc.vec.Vec.val m.iter).length ∧
      ∀ g : T → B, (∀ x ∈ alloc.vec.Vec.val m.iter, fInst.call_mut m.f x = ok (g x, m.f)) →
        v'.val = v.val ++ (alloc.vec.Vec.val m.iter).map g ⦄ := by
  obtain ⟨l', hl'⟩ := Iterator.Yields.exists_forall₂ fInst m.f (alloc.vec.Vec.val m.iter) hf
  have h := (Iterator.Yields.vecIntoIter m.iter).map_forall₂ (fInst := fInst) m.f hl'
  apply spec_mono (Iterator.Yields.extend _ m m rfl h v (by rw [← hl'.length_eq]; simpa using hl))
  intro v' hv'
  refine ⟨by rw [hv', List.length_append, hl'.length_eq], fun g hg => ?_⟩
  rw [hv', Iterator.Yields.forall₂_eq_map fInst m.f hl' g hg]

end Aeneas.Std

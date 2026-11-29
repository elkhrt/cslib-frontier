module
-- upstream: candidate

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic

/-!
# Clow Sequences and Conflict Scanning

Core data structures, list-rotation/splitting primitives, and conflict-scanning lemmas for
Mahajan–Vinay clow-sequence determinant expansion (`det_eq_sum_clowSeq`).
-/

public section

namespace Matrix

open Finset Matrix

/-- A clow on `Fin n`: a closed walk starting at its unique strictly smallest vertex `head`,
followed by `tail` of vertices all strictly greater than `head`. -/
structure Clow (n : ℕ) where
  /-- Strictly smallest vertex of the clow (its starting vertex). -/
  head : Fin n
  /-- Remaining vertices along the closed walk. -/
  tail : List (Fin n)
  /-- Every vertex in `tail` is strictly greater than `head`. -/
  gt_head : ∀ v ∈ tail, head < v
deriving DecidableEq

/-- Extensionality for `Clow n`. -/
theorem Clow.ext {n : ℕ} {c₁ c₂ : Clow n} (hh : c₁.head = c₂.head) (ht : c₁.tail = c₂.tail) :
    c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only at hh ht
  subst hh ht
  rfl

/-- Number of edges (and vertices listed) in a clow. -/
@[expose] def Clow.length {n : ℕ} (c : Clow n) : ℕ := c.tail.length + 1

/-- The vertex sequence `head :: tail` of a clow. -/
@[expose] def Clow.verts {n : ℕ} (c : Clow n) : List (Fin n) := c.head :: c.tail

/-- Directed step pairs `(v_i, v_{i+1})` around the closed walk `head :: tail`. -/
@[expose] def Clow.adjPairs {n : ℕ} (c : Clow n) : List (Fin n × Fin n) :=
  (c.head :: c.tail).zip (c.tail ++ [c.head])

/-- Matrix weight of a clow over a commutative ring `R`. -/
@[expose] def Clow.weight {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (c : Clow n) : R :=
  (c.adjPairs.map fun p => M p.1 p.2).prod

/-- A clow sequence of length `n`: a list of clows with strictly increasing heads whose lengths
sum to `n`. -/
structure ClowSeq (n : ℕ) where
  /-- Ordered list of clows. -/
  clows : List (Clow n)
  /-- Strictly increasing clow heads. -/
  sorted : clows.Pairwise (fun c₁ c₂ => c₁.head < c₂.head)
  /-- Total length equals `n`. -/
  sum_len : (clows.map Clow.length).sum = n
deriving DecidableEq

/-- Extensionality for `ClowSeq n`. -/
theorem clowSeq_ext_clows {n : ℕ} {C₁ C₂ : ClowSeq n} (h : C₁.clows = C₂.clows) :
    C₁ = C₂ := by
  cases C₁
  cases C₂
  simp only at h
  subst h
  rfl

/-- Product of matrix weights of the clows in a clow sequence. -/
@[expose] def ClowSeq.weight {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (C : ClowSeq n) : R :=
  (C.clows.map (Clow.weight M)).prod

/-- Concatenated vertex list of all clows in a clow sequence. -/
@[expose] def ClowSeq.allVerts {n : ℕ} (C : ClowSeq n) : List (Fin n) :=
  C.clows.flatMap Clow.verts

/-- A clow sequence is simple (a cycle cover / permutation) when its vertices have no repeats. -/
@[expose] def ClowSeq.IsSimple {n : ℕ} (C : ClowSeq n) : Prop :=
  C.allVerts.Nodup

instance {n : ℕ} : DecidablePred (@ClowSeq.IsSimple n) := fun C =>
  inferInstanceAs (Decidable C.allVerts.Nodup)

private theorem clow_length_le_sum {n : ℕ} {cs : List (Clow n)}
    (hsum : (cs.map Clow.length).sum = n) {c : Clow n} (hc : c ∈ cs) :
    c.tail.length ≤ n := by
  have hl : c.length ≤ (cs.map Clow.length).sum :=
    List.single_le_sum (fun x _ => Nat.zero_le x) c.length (List.mem_map_of_mem hc)
  rw [hsum] at hl
  dsimp only [Clow.length] at hl
  omega

private theorem clows_length_le_sum {n : ℕ} {cs : List (Clow n)}
    (hsum : (cs.map Clow.length).sum = n) : cs.length ≤ n := by
  have hlen : cs.length ≤ (cs.map Clow.length).sum := by
    clear hsum
    induction cs with
    | nil => simp
    | cons c tl ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Clow.length]
      omega
  omega

noncomputable instance instFintypeClowSeq (n : ℕ) : Fintype (ClowSeq n) :=
  have hfin_list : ∀ (α : Type) [Finite α] (m : ℕ), Finite { l : List α // l.length ≤ m } := by
    intro α _ m
    induction m with
    | zero =>
      refine Finite.of_injective (fun _ => ()) fun ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ _ => ?_
      have h1 : l₁ = [] := List.length_eq_zero_iff.mp (by omega)
      have h2 : l₂ = [] := List.length_eq_zero_iff.mp (by omega)
      subst h1 h2; rfl
    | succ m ih =>
      let step : { l : List α // l.length ≤ m + 1 } →
          Option (α × { l : List α // l.length ≤ m }) := fun ⟨l, hl⟩ =>
        match l with
        | [] => none
        | x :: xs => some (x, ⟨xs, by simp only [List.length_cons] at hl; omega⟩)
      refine Finite.of_injective step fun ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ heq => ?_
      cases l₁ with
      | nil =>
        cases l₂ with
        | nil => rfl
        | cons _ _ => simp [step] at heq
      | cons x₁ xs₁ =>
        cases l₂ with
        | nil => simp [step] at heq
        | cons x₂ xs₂ =>
          simp only [step, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rfl
  let hfin1 : Finite { l : List (Fin n) // l.length ≤ n } := hfin_list (Fin n) n
  let hfin2 : Finite { l : List (Fin n × { v : List (Fin n) // v.length ≤ n }) // l.length ≤ n } :=
    hfin_list _ n
  have hlen_clow : ∀ {cs : List (Clow n)} (_hsum : (cs.map Clow.length).sum = n)
      {c : Clow n} (_hc : c ∈ cs), c.tail.length ≤ n := by
    intro cs hsum c hc
    have hl : c.length ≤ (cs.map Clow.length).sum :=
      List.single_le_sum (fun x _ => Nat.zero_le x) c.length (List.mem_map_of_mem hc)
    rw [hsum] at hl
    dsimp only [Clow.length] at hl
    omega
  have hlen_clows : ∀ {cs : List (Clow n)} (_hsum : (cs.map Clow.length).sum = n),
      cs.length ≤ n := by
    intro cs hsum
    have hlen : cs.length ≤ (cs.map Clow.length).sum := by
      clear hsum
      induction cs with
      | nil => simp
      | cons c tl ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Clow.length]
        omega
    omega
  let enc : ClowSeq n →
      { p : List (Fin n × { l : List (Fin n) // l.length ≤ n }) // p.length ≤ n } :=
    fun C =>
      ⟨C.clows.attach.map fun ⟨c, hc⟩ =>
          (c.head, ⟨c.tail, hlen_clow C.sum_len hc⟩),
        by simp [hlen_clows C.sum_len]⟩
  have henc : Function.Injective enc := by
    intro C₁ C₂ heq
    have hmap : C₁.clows.map (fun c => (c.head, c.tail)) =
        C₂.clows.map (fun c => (c.head, c.tail)) := by
      have h1 := congrArg (fun p => p.1.map fun x => (x.1, x.2.1)) heq
      simpa [enc, Function.comp_def] using h1
    have hlen : C₁.clows.length = C₂.clows.length := by
      simpa using congrArg List.length hmap
    have hcl : C₁.clows = C₂.clows := by
      refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have hi := congrArg (fun l => l[i]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
      exact Clow.ext hi.1 hi.2
    exact clowSeq_ext_clows hcl
  @Fintype.ofFinite (ClowSeq n) (Finite.of_injective enc henc)

/-- Express `C.weight M` as the product over the flattened list of directed edges. -/
theorem clowSeq_weight_eq_flatMap {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (C : ClowSeq n) :
    C.weight M = ((C.clows.flatMap Clow.adjPairs).map fun p => M p.1 p.2).prod := by
  dsimp only [ClowSeq.weight, Clow.weight]
  induction C.clows with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
      List.prod_append, Clow.weight, ih]

/-- Permutation congruence for `List.flatMap`. -/
theorem perm_flatMap {α β : Type*} (f : α → List β) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Directed step pairs around a closed list `l`. -/
@[expose] def cyclePairs {α : Type*} (l : List α) : List (α × α) :=
  l.zip (l.rotate 1)

/-- `c.adjPairs` agrees with `cyclePairs c.verts`. -/
theorem adjPairs_eq_cyclePairs {n : ℕ} (c : Clow n) :
    c.adjPairs = cyclePairs c.verts := by
  simp [Clow.adjPairs, Clow.verts, cyclePairs, List.rotate_cons_succ]

private theorem cyclePairs_rotate_one {α : Type*} (l : List α) :
    cyclePairs (l.rotate 1) = (cyclePairs l).rotate 1 := by
  cases l with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => simp [cyclePairs]
    | cons b tl =>
      simp only [cyclePairs, List.rotate_cons_succ, List.rotate_zero]
      have hlen : (b :: tl).length = (tl ++ [a]).length := by simp
      have hl : ((b :: tl) ++ [a]).rotate 1 = (tl ++ [a]) ++ [b] := by
        simp [List.rotate_cons_succ]
      rw [hl]
      change ((b :: tl) ++ [a]).zip ((tl ++ [a]) ++ [b]) =
        (((a, b) :: (b :: tl).zip (tl ++ [a])) : List (α × α)).rotate 1
      rw [List.zip_append hlen]
      simp [List.rotate_cons_succ]

private theorem cyclePairs_rotate {α : Type*} (l : List α) (k : ℕ) :
    cyclePairs (l.rotate k) = (cyclePairs l).rotate k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, cyclePairs_rotate_one, ih, List.rotate_rotate]

/-- Rotated lists have permutation-equivalent `cyclePairs`. -/
theorem cyclePairs_perm_of_isRotated {α : Type*} {l₁ l₂ : List α} (h : l₁ ~r l₂) :
    (cyclePairs l₁).Perm (cyclePairs l₂) := by
  obtain ⟨k, rfl⟩ := h
  rw [cyclePairs_rotate]
  exact (List.rotate_perm (cyclePairs l₁) k).symm

private theorem cyclePairs_append_same_head {α : Type*} (x : α) (mid rest : List α) :
    cyclePairs ((x :: mid) ++ (x :: rest)) =
      cyclePairs (x :: mid) ++ cyclePairs (x :: rest) := by
  dsimp only [cyclePairs]
  simp only [List.cons_append, List.rotate_cons_succ, List.rotate_zero]
  have heq : (mid ++ x :: rest) ++ [x] = (mid ++ [x]) ++ (rest ++ [x]) := by
    rw [List.append_assoc, List.append_assoc]
    rfl
  rw [heq]
  exact @List.zip_append _ _ (x :: mid) (x :: rest) (mid ++ [x]) (rest ++ [x]) (by simp)

/-- Splicing `(x :: b)` out of `a ++ x :: b ++ x :: rest` preserves the multiset of
directed pairs. -/
theorem cyclePairs_splice_perm {α : Type*} (a b rest : List α) (x : α) :
    (cyclePairs (a ++ x :: b ++ x :: rest)).Perm
      (cyclePairs (x :: b) ++ cyclePairs (a ++ x :: rest)) := by
  have h1 : a ++ (x :: b ++ x :: rest) ~r (x :: b ++ x :: rest) ++ a := List.isRotated_append
  have h2 : (x :: b ++ x :: rest) ++ a = (x :: b) ++ (x :: (rest ++ a)) := by
    simp [List.append_assoc]
  have h3 : (x :: rest) ++ a ~r a ++ (x :: rest) := List.isRotated_append
  have hp1 := cyclePairs_perm_of_isRotated h1
  rw [h2, cyclePairs_append_same_head] at hp1
  simpa [List.append_assoc] using
    hp1.trans (List.Perm.append_left _ (cyclePairs_perm_of_isRotated h3))

/-- Two rotated `Nodup` lists with equal head must be identical. -/
theorem isRotated_eq_of_head_eq {α : Type*} {l₁ l₂ : List α} (hnd : l₁.Nodup)
    (hrot : l₁ ~r l₂) (a b : List α) (x : α) (h₁ : l₁ = x :: a) (h₂ : l₂ = x :: b) :
    l₁ = l₂ := by
  obtain ⟨k, hk⟩ := hrot
  have hne : l₁ ≠ [] := by simp [h₁]
  have hmod : l₁.rotate (k % l₁.length) = l₁.rotate k := List.rotate_mod l₁ k
  have h0_lt : 0 < l₁.length := List.length_pos_of_ne_nil hne
  have hk_lt : k % l₁.length < l₁.length := Nat.mod_lt k h0_lt
  have hg : l₁[k % l₁.length]'hk_lt = x := by
    have hget := List.getElem_rotate l₁ (k % l₁.length) 0 (by simpa using h0_lt)
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hk_lt] at hget
    have hrot_eq : l₁.rotate (k % l₁.length) = x :: b := hmod.trans (hk.trans h₂)
    have h0' : (l₁.rotate (k % l₁.length))[0]'(by simpa using h0_lt) = x := by
      simp [hrot_eq]
    exact hget.symm.trans h0'
  have hk0 : k % l₁.length = 0 := by
    have h0_eq : l₁[0]'h0_lt = x := by simp [h₁]
    exact congrArg Fin.val
      (List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨k % l₁.length, hk_lt⟩) (a₂ := ⟨0, h0_lt⟩) (hg.trans h0_eq.symm))
  rw [← hk, ← hmod, hk0, List.rotate_zero]

/-- Split a list around the first occurrence of `x`. -/
@[expose] def splitAtElem {α : Type*} [DecidableEq α] (x : α) : List α → List α × List α
  | [] => ([], [])
  | y :: ys =>
    if y = x then ([], ys)
    else
      let p := splitAtElem x ys
      (y :: p.1, p.2)

/-- Specification of `splitAtElem` when `x ∈ l`. -/
theorem splitAtElem_spec {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    (splitAtElem x l).1 ++ x :: (splitAtElem x l).2 = l ∧ x ∉ (splitAtElem x l).1 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    dsimp only [splitAtElem]
    by_cases hy : y = x
    · subst hy
      simp
    · simp only [hy, ↓reduceIte]
      have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hy)
      obtain ⟨heq, hnot⟩ := ih hx'
      exact ⟨by simp [heq], by simp [Ne.symm hy, hnot]⟩

/-- `splitAtElem` recovers `(a, b)` on a `Nodup` list `a ++ x :: b`. -/
theorem splitAtElem_nodup_append {α : Type*} [DecidableEq α] {x : α}
    {a b : List α} (hnd : (a ++ x :: b).Nodup) : splitAtElem x (a ++ x :: b) = (a, b) := by
  induction a with
  | nil => simp [splitAtElem]
  | cons y ys ih =>
    have hy : y ≠ x := by
      intro h
      subst h
      have := (List.nodup_cons.mp hnd).1
      simp at this
    have hnd' : (ys ++ x :: b).Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.cons_append, splitAtElem, hy, ↓reduceIte, ih hnd']

/-- Rotate list `l` so that `x` comes first. -/
@[expose] def rotateTo {α : Type*} [DecidableEq α] (x : α) (l : List α) : List α :=
  let p := splitAtElem x l
  x :: (p.2 ++ p.1)

/-- `rotateTo x l` is a rotation of `l` whenever `x ∈ l`. -/
theorem rotateTo_isRotated {α : Type*} [DecidableEq α] {x : α} {l : List α}
    (hx : x ∈ l) : l ~r rotateTo x l := by
  obtain ⟨heq, _⟩ := splitAtElem_spec hx
  have hrot : (splitAtElem x l).1 ++ (x :: (splitAtElem x l).2) ~r
      (x :: (splitAtElem x l).2) ++ (splitAtElem x l).1 := List.isRotated_append
  simpa [rotateTo, heq, List.cons_append] using hrot

/-- `rotateTo x` on `a ++ x :: b` equals `x :: (b ++ a)` when `Nodup`. -/
theorem rotateTo_append_eq {α : Type*} [DecidableEq α] {x : α} {a b : List α}
    (hnd : (a ++ x :: b).Nodup) : rotateTo x (a ++ x :: b) = x :: (b ++ a) := by
  simp [rotateTo, splitAtElem_nodup_append hnd]

/-- Minimum element of a nonempty list of `Fin n`. -/
@[expose] def listMin {n : ℕ} : (l : List (Fin n)) → l ≠ [] → Fin n
  | [x], _ => x
  | x :: y :: zs, _ => min x (listMin (y :: zs) (by simp))

/-- `listMin l hl` belongs to `l`. -/
theorem listMin_mem {n : ℕ} (l : List (Fin n)) (hl : l ≠ []) : listMin l hl ∈ l := by
  match l with
  | [] => contradiction
  | [x] => simp [listMin]
  | x :: y :: zs =>
    dsimp only [listMin]
    rcases min_choice x (listMin (y :: zs) (by simp)) with h | h <;> rw [h]
    · simp
    · exact List.mem_cons_of_mem x (listMin_mem (y :: zs) (by simp))

/-- `listMin l hl` is `≤` every element of `l`. -/
theorem listMin_le {n : ℕ} (l : List (Fin n)) (hl : l ≠ []) {v : Fin n} (hv : v ∈ l) :
    listMin l hl ≤ v := by
  match l with
  | [] => contradiction
  | [x] =>
    simp only [List.mem_singleton] at hv
    subst hv
    simp [listMin]
  | x :: y :: zs =>
    dsimp only [listMin]
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (listMin_le (y :: zs) (by simp) hv')

/-- Construct a `Clow n` by rotating a nonempty `Nodup` vertex list to its minimum element. -/
@[expose] def rotateToMin {n : ℕ} (W : List (Fin n)) (hW : W ≠ []) (hnd : W.Nodup) : Clow n :=
  let h := listMin W hW
  let p := splitAtElem h W
  { head := h
    tail := p.2 ++ p.1
    gt_head := fun v hv => by
      have hh_mem : h ∈ W := listMin_mem W hW
      obtain ⟨heq, _⟩ := splitAtElem_spec hh_mem
      have hnd_split : (p.1 ++ h :: p.2).Nodup := heq.symm ▸ hnd
      have hv_mem : v ∈ W := by
        rw [← heq]
        simp only [List.mem_append, List.mem_cons] at hv ⊢
        tauto
      have hle : h ≤ v := listMin_le W hW hv_mem
      have hne : v ≠ h := by
        intro hvh
        subst hvh
        have h1 := List.nodup_append.mp hnd_split
        rcases List.mem_append.mp hv with hp2 | hp1
        · exact (List.nodup_cons.mp h1.2.1).1 hp2
        · exact h1.2.2 _ hp1 _ List.mem_cons_self rfl
      exact lt_of_le_of_ne hle hne.symm }

/-- `W` is rotated to `(rotateToMin W hW hnd).verts`. -/
theorem rotateToMin_verts_isRotated {n : ℕ} (W : List (Fin n)) (hW : W ≠ [])
    (hnd : W.Nodup) : W ~r (rotateToMin W hW hnd).verts := by
  simpa [rotateToMin, Clow.verts, rotateTo] using rotateTo_isRotated (listMin_mem W hW)

/-- The head of `rotateToMin W hW hnd` belongs to `W`. -/
theorem rotateToMin_head_mem {n : ℕ} (W : List (Fin n)) (hW : W ≠ [])
    (hnd : W.Nodup) : (rotateToMin W hW hnd).head ∈ W :=
  listMin_mem W hW

/-- Rotating a `Nodup` clow to any vertex and then back to its minimum recovers the clow. -/
theorem rotateToMin_rotateTo_eq {n : ℕ} (c : Clow n) (hnd : c.verts.Nodup)
    {x : Fin n} (hx : x ∈ c.verts) :
    let W := rotateTo x c.verts
    have hW : W ≠ [] := by simp [W, rotateTo]
    have hWnd : W.Nodup := ((rotateTo_isRotated hx).nodup_iff).mp hnd
    rotateToMin W hW hWnd = c := by
  intro W hW hWnd
  have hrot : c.verts ~r (rotateToMin W hW hWnd).verts :=
    (rotateTo_isRotated hx).trans (rotateToMin_verts_isRotated W hW hWnd)
  have hhead_le : (rotateToMin W hW hWnd).head ≤ c.head := by
    have hc_in_W : c.head ∈ W := (rotateTo_isRotated hx).mem_iff.mp (by simp [Clow.verts])
    exact listMin_le W hW hc_in_W
  have hc_le_head : c.head ≤ (rotateToMin W hW hWnd).head := by
    have hm_in_c : (rotateToMin W hW hWnd).head ∈ c.verts :=
      hrot.mem_iff.mpr (by simp [Clow.verts])
    rcases List.mem_cons.mp hm_in_c with h_eq | h_mem
    · exact h_eq.symm.le
    · exact (c.gt_head _ h_mem).le
  have hhead_eq : c.head = (rotateToMin W hW hWnd).head := le_antisymm hc_le_head hhead_le
  have hverts_eq : c.verts = (rotateToMin W hW hWnd).verts :=
    isRotated_eq_of_head_eq hnd hrot c.tail (rotateToMin W hW hWnd).tail c.head
      rfl (by simp [Clow.verts, hhead_eq])
  cases h1 : rotateToMin W hW hWnd
  cases c
  simp only [Clow.verts] at hverts_eq
  rw [h1] at hverts_eq
  injection hverts_eq with hh ht
  subst hh ht
  rfl

/-- Insert a clow into a list of clows sorted by strictly increasing `head`. -/
@[expose] def insertSortedClow {n : ℕ} (c : Clow n) : List (Clow n) → List (Clow n)
  | [] => [c]
  | x :: xs => if c.head < x.head then c :: x :: xs else x :: insertSortedClow c xs

/-- `insertSortedClow c cs` is a permutation of `c :: cs`. -/
theorem insertSortedClow_perm {n : ℕ} (c : Clow n) (cs : List (Clow n)) :
    (insertSortedClow c cs).Perm (c :: cs) := by
  induction cs with
  | nil => simp [insertSortedClow]
  | cons x xs ih =>
    dsimp only [insertSortedClow]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap c x xs)

/-- `insertSortedClow c cs` preserves strictly increasing `head`. -/
theorem insertSortedClow_pairwise {n : ℕ} {c : Clow n} {cs : List (Clow n)}
    (hs : cs.Pairwise (fun a b => a.head < b.head)) (hne : ∀ x ∈ cs, c.head ≠ x.head) :
    (insertSortedClow c cs).Pairwise (fun a b => a.head < b.head) := by
  induction cs with
  | nil => simp [insertSortedClow]
  | cons x xs ih =>
    dsimp only [insertSortedClow]
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hs⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hlt
      · exact hlt.trans ((List.pairwise_cons.mp hs).1 y hy')
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_,
        ih (List.pairwise_cons.mp hs).2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
      have hy' := (insertSortedClow_perm c xs).mem_iff.mp hy
      rcases List.mem_cons.mp hy' with rfl | hyxs
      · exact lt_of_le_of_ne (not_lt.mp hlt) (hne x List.mem_cons_self).symm
      · exact (List.pairwise_cons.mp hs).1 y hyxs

/-- Locate the first clow in a list containing `x` and split around it. -/
@[expose] def splitClowWith {n : ℕ} (x : Fin n) :
    List (Clow n) → Option (List (Clow n) × Clow n × List (Clow n))
  | [] => none
  | c :: cs =>
    if x ∈ c.verts then some ([], c, cs)
    else (splitClowWith x cs).map fun p => (c :: p.1, p.2.1, p.2.2)

/-- Specification of `splitClowWith` when `x ∈ cs.flatMap Clow.verts`. -/
theorem splitClowWith_spec {n : ℕ} {x : Fin n} {cs : List (Clow n)}
    (hx : x ∈ cs.flatMap Clow.verts) :
    ∃ l tgt r, splitClowWith x cs = some (l, tgt, r) ∧
      cs = l ++ [tgt] ++ r ∧ x ∈ tgt.verts ∧ x ∉ l.flatMap Clow.verts := by
  induction cs with
  | nil => simp at hx
  | cons c cs ih =>
    dsimp only [splitClowWith]
    by_cases hxc : x ∈ c.verts
    · exact ⟨[], c, cs, by simp [hxc], rfl, hxc, by simp⟩
    · have hxcs : x ∈ cs.flatMap Clow.verts := by
        simpa [List.flatMap_cons, hxc] using hx
      obtain ⟨l, tgt, r, hsp, hcs, hxt, hnl⟩ := ih hxcs
      refine ⟨c :: l, tgt, r, by simp [hxc, hsp], by simp [hcs], hxt, by simp [hxc, hnl]⟩

/-- Splitting at a vertex inside a newly inserted clow recovers the original list `after`. -/
theorem splitClowWith_insertSortedClow {n : ℕ} {x : Fin n} {cNew : Clow n}
    {after : List (Clow n)} (hxc : x ∈ cNew.verts)
    (hdisj : x ∉ after.flatMap Clow.verts) :
    ∃ l r, splitClowWith x (insertSortedClow cNew after) = some (l, cNew, r) ∧
      l ++ r = after := by
  induction after with
  | nil =>
    refine ⟨[], [], ?_, rfl⟩
    simp [insertSortedClow, splitClowWith, hxc]
  | cons d ds ih =>
    have hxd : x ∉ d.verts := fun h => hdisj (by simp [List.flatMap_cons, h])
    have hxds : x ∉ ds.flatMap Clow.verts := fun h => hdisj (by simp [List.flatMap_cons, h])
    obtain ⟨l, r, hsp, hlr⟩ := ih hxds
    dsimp only [insertSortedClow]
    split_ifs with hlt
    · refine ⟨[], d :: ds, ?_, rfl⟩
      simp [splitClowWith, hxc]
    · refine ⟨d :: l, r, ?_, by simp [hlr]⟩
      simp [splitClowWith, hxd, hsp]

/-- Re-inserting `tgt` into `l ++ r` restores `l ++ tgt :: r` when sorted. -/
theorem insertSortedClow_of_split {n : ℕ} {l r : List (Clow n)} {tgt : Clow n}
    (hs : (l ++ tgt :: r).Pairwise (fun a b => a.head < b.head)) :
    insertSortedClow tgt (l ++ r) = l ++ tgt :: r := by
  induction l with
  | nil =>
    cases r with
    | nil => simp [insertSortedClow]
    | cons d ds =>
      have hlt : tgt.head < d.head := (List.pairwise_cons.mp hs).1 d List.mem_cons_self
      simp [insertSortedClow, hlt]
  | cons c cs ih =>
    have hlt : c.head < tgt.head :=
      (List.pairwise_cons.mp hs).1 tgt (by simp)
    have hnot : ¬ tgt.head < c.head := lt_asymm hlt
    simp only [List.cons_append, insertSortedClow, hnot, ↓reduceIte]
    congr 1
    exact ih (List.pairwise_cons.mp hs).2

/-- Outcome of the first repeated vertex found while scanning a clow: either it hits an already
seen vertex in a later clow (`merge`) or repeats within the current clow (`split`). -/
inductive HitData (n : ℕ)
  /-- Vertex `x` was already seen in a later clow. -/
  | merge (pref : List (Fin n)) (x : Fin n) (rest : List (Fin n))
  /-- Vertex `x` already appeared earlier in the same clow prefix `pref`. -/
  | split (pref : List (Fin n)) (x : Fin n) (rest : List (Fin n))

/-- Scan a clow's vertex list for the first vertex colliding with `seen` or repeating in `pref`. -/
@[expose] def scanVerts {n : ℕ} (seen pref : List (Fin n)) : List (Fin n) → Option (HitData n)
  | [] => none
  | x :: rest =>
    if x ∈ seen then some (.merge pref x rest)
    else if x ∈ pref then some (.split pref x rest)
    else scanVerts seen (pref ++ [x]) rest

private theorem disjoint_iff_ne {α : Type*} {l₁ l₂ : List α} :
    l₁.Disjoint l₂ ↔ ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b :=
  ⟨fun h _ ha _ hb hab => h ha (hab ▸ hb), fun h _ ha hb => h _ ha _ hb rfl⟩

/-- `scanVerts` returns `none` iff `pref ++ xs` is `Nodup` and `xs` is disjoint from `seen`. -/
theorem scanVerts_none_iff {n : ℕ} (seen pref xs : List (Fin n))
    (hp : pref.Nodup) (hpd : pref.Disjoint seen) :
    scanVerts seen pref xs = none ↔ (pref ++ xs).Nodup ∧ xs.Disjoint seen := by
  induction xs generalizing pref with
  | nil => simp [scanVerts, hp]
  | cons x rest ih =>
    dsimp only [scanVerts]
    split_ifs with hxs hxp
    · simp only [false_iff, not_and]
      intro _ hdisj
      exact hdisj List.mem_cons_self hxs
    · simp only [false_iff, not_and]
      intro hnd _
      exact (List.nodup_append.mp hnd).2.2 x hxp x List.mem_cons_self rfl
    · have hp' : (pref ++ [x]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hp, List.nodup_singleton x, fun a ha b hb hax =>
          hxp (by simp only [List.mem_singleton] at hb; exact (hb ▸ hax) ▸ ha)⟩
      have hpd' : (pref ++ [x]).Disjoint seen := by
        intro v hv hvs
        rcases List.mem_append.mp hv with h | h
        · exact hpd h hvs
        · simp only [List.mem_singleton] at h
          subst h
          exact hxs hvs
      rw [ih (pref ++ [x]) hp' hpd']
      simp only [List.append_assoc, List.singleton_append]
      constructor
      · rintro ⟨hnd, hdisj⟩
        exact ⟨hnd, List.disjoint_cons_left.mpr ⟨hxs, hdisj⟩⟩
      · rintro ⟨hnd, hdisj⟩
        exact ⟨hnd, (List.disjoint_cons_left.mp hdisj).2⟩

/-- `scanVerts` finds `.merge` on `pref₂ ++ x :: rest` when `x ∈ seen`. -/
theorem scanVerts_merge_eq {n : ℕ} (seen pref₁ pref₂ : List (Fin n)) (x : Fin n)
    (rest : List (Fin n)) (hp : (pref₁ ++ pref₂).Nodup) (hpd : (pref₁ ++ pref₂).Disjoint seen)
    (hx : x ∈ seen) :
    scanVerts seen pref₁ (pref₂ ++ x :: rest) = some (.merge (pref₁ ++ pref₂) x rest) := by
  induction pref₂ generalizing pref₁ with
  | nil => simp [scanVerts, hx]
  | cons y ys ih =>
    have hy_not_seen : y ∉ seen := hpd (by simp)
    have hy_not_pref : y ∉ pref₁ := by
      intro h
      rw [List.nodup_append] at hp
      exact hp.2.2 y h y List.mem_cons_self rfl
    simp only [List.cons_append, scanVerts, hy_not_seen, ↓reduceIte, hy_not_pref]
    have hp' : ((pref₁ ++ [y]) ++ ys).Nodup := by simpa [List.append_assoc] using hp
    have hpd' : ((pref₁ ++ [y]) ++ ys).Disjoint seen := by
      simpa [List.append_assoc] using hpd
    simpa [List.append_assoc] using ih (pref₁ ++ [y]) hp' hpd'

/-- `scanVerts` finds `.split` on `pref₂ ++ x :: rest` when `x ∉ seen` and `x ∈ pref₁ ++ pref₂`. -/
theorem scanVerts_split_eq {n : ℕ} (seen pref₁ pref₂ : List (Fin n)) (x : Fin n)
    (rest : List (Fin n)) (hp : (pref₁ ++ pref₂).Nodup) (hpd : (pref₁ ++ pref₂).Disjoint seen)
    (hx_ns : x ∉ seen) (hx_p : x ∈ pref₁ ++ pref₂) :
    scanVerts seen pref₁ (pref₂ ++ x :: rest) = some (.split (pref₁ ++ pref₂) x rest) := by
  induction pref₂ generalizing pref₁ with
  | nil =>
    simp only [List.nil_append, List.append_nil, scanVerts, hx_ns, ↓reduceIte]
    simp only [List.append_nil] at hx_p
    simp [hx_p]
  | cons y ys ih =>
    have hy_not_seen : y ∉ seen := hpd (by simp)
    have hy_not_pref : y ∉ pref₁ := by
      intro h
      rw [List.nodup_append] at hp
      exact hp.2.2 y h y List.mem_cons_self rfl
    simp only [List.cons_append, scanVerts, hy_not_seen, ↓reduceIte, hy_not_pref]
    have hp' : ((pref₁ ++ [y]) ++ ys).Nodup := by simpa [List.append_assoc] using hp
    have hpd' : ((pref₁ ++ [y]) ++ ys).Disjoint seen := by
      simpa [List.append_assoc] using hpd
    have hxp' : x ∈ (pref₁ ++ [y]) ++ ys := by simpa [List.append_assoc] using hx_p
    simpa [List.append_assoc] using ih (pref₁ ++ [y]) hp' hpd' hxp'

/-- Specification of `scanVerts` when it returns `some hit`. -/
theorem scanVerts_some_spec {n : ℕ} (seen pref xs : List (Fin n)) (hit : HitData n)
    (hp : pref.Nodup) (hpd : pref.Disjoint seen) (hs : scanVerts seen pref xs = some hit) :
    match hit with
    | .merge p x rest => pref ++ xs = p ++ x :: rest ∧ p.Nodup ∧ p.Disjoint seen ∧ x ∈ seen
    | .split p x rest =>
      pref ++ xs = p ++ x :: rest ∧ p.Nodup ∧ p.Disjoint seen ∧ x ∉ seen ∧ x ∈ p := by
  induction xs generalizing pref with
  | nil => simp [scanVerts] at hs
  | cons x rest ih =>
    dsimp only [scanVerts] at hs
    split_ifs at hs with hxs hxp
    · cases hs
      exact ⟨rfl, hp, hpd, hxs⟩
    · cases hs
      exact ⟨rfl, hp, hpd, hxs, hxp⟩
    · have hp' : (pref ++ [x]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hp, List.nodup_singleton x, fun a ha b hb hax =>
          hxp (by simp only [List.mem_singleton] at hb; exact (hb ▸ hax) ▸ ha)⟩
      have hpd' : (pref ++ [x]).Disjoint seen := by
        intro v hv hvs
        rcases List.mem_append.mp hv with h | h
        · exact hpd h hvs
        · simp only [List.mem_singleton] at h
          subst h
          exact hxs hvs
      have hrec := ih (pref ++ [x]) hp' hpd' hs
      cases hit with
      | merge p x' rest' => simpa [List.append_assoc] using hrec
      | split p x' rest' => simpa [List.append_assoc] using hrec

/-- First conflict discovered while scanning a clow sequence from right to left. -/
structure Conflict (n : ℕ) where
  /-- Reversed prefix of clows preceding `cur`. -/
  prefixRev : List (Clow n)
  /-- Current clow containing the first conflict. -/
  cur : Clow n
  /-- Suffix of simple, pairwise disjoint clows following `cur`. -/
  after : List (Clow n)
  /-- Conflict witness within `cur`. -/
  hit : HitData n

/-- Scan a reversed clow list from right to left for the first vertex conflict. -/
@[expose] def scanClows {n : ℕ} (rev after : List (Clow n)) (seen : List (Fin n)) :
    Option (Conflict n) :=
  match rev with
  | [] => none
  | c :: restRev =>
    match scanVerts seen [] c.verts with
    | some hit => some ⟨restRev, c, after, hit⟩
    | none => scanClows restRev (c :: after) (c.verts ++ seen)

/-- `scanClows` returns `none` iff all remaining vertices together with `seen` are `Nodup`. -/
theorem scanClows_none_iff {n : ℕ} (rev after : List (Clow n)) (seen : List (Fin n))
    (hs_nd : seen.Nodup) :
    scanClows rev after seen = none ↔ (rev.flatMap Clow.verts ++ seen).Nodup := by
  induction rev generalizing after seen with
  | nil => simp [scanClows, hs_nd]
  | cons c restRev ih =>
    dsimp only [scanClows]
    cases hsv : scanVerts seen [] c.verts with
    | some hit =>
      simp only [reduceCtorEq, false_iff]
      intro hnd
      have hsub : List.Sublist (c.verts ++ seen) ((c :: restRev).flatMap Clow.verts ++ seen) := by
        rw [List.flatMap_cons, List.append_assoc]
        exact List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _)
      have hnd1 : (c.verts ++ seen).Nodup := hnd.sublist hsub
      have hc_parts := List.nodup_append.mp hnd1
      have h_none := (scanVerts_none_iff seen [] c.verts List.nodup_nil
        (List.disjoint_nil_left _)).mpr ⟨by simpa using hc_parts.1,
          disjoint_iff_ne.mpr hc_parts.2.2⟩
      rw [h_none] at hsv
      contradiction
    | none =>
      have h0 := (scanVerts_none_iff seen [] c.verts List.nodup_nil
        (List.disjoint_nil_left _)).mp hsv
      have hc_nd : (c.verts ++ seen).Nodup :=
        List.nodup_append.mpr ⟨by simpa using h0.1, hs_nd, disjoint_iff_ne.mp h0.2⟩
      rw [ih (c :: after) (c.verts ++ seen) hc_nd]
      have hperm : (restRev.flatMap Clow.verts ++ (c.verts ++ seen)).Perm
          ((c :: restRev).flatMap Clow.verts ++ seen) := by
        rw [List.flatMap_cons, List.append_assoc]
        refine List.Perm.trans List.perm_append_comm ?_
        rw [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      exact hperm.nodup_iff

/-- Specification of `scanClows` when it returns `some K`. -/
theorem scanClows_eq_some_spec {n : ℕ} (rev after : List (Clow n)) (seen : List (Fin n))
    (hs_nd : seen.Nodup) (hs_eq : seen = after.flatMap Clow.verts) (K : Conflict n)
    (hK : scanClows rev after seen = some K) :
    rev.reverse ++ after = K.prefixRev.reverse ++ [K.cur] ++ K.after ∧
      (K.after.flatMap Clow.verts).Nodup ∧
      scanVerts (K.after.flatMap Clow.verts) [] K.cur.verts = some K.hit := by
  induction rev generalizing after seen with
  | nil => simp [scanClows] at hK
  | cons c restRev ih =>
    dsimp only [scanClows] at hK
    cases hsv : scanVerts seen [] c.verts with
    | some hit =>
      rw [hsv] at hK
      injection hK with hKeq
      subst hKeq
      refine ⟨by simp, ?_, ?_⟩
      · exact hs_eq ▸ hs_nd
      · simpa [hs_eq] using hsv
    | none =>
      rw [hsv] at hK
      have h0 := (scanVerts_none_iff seen [] c.verts List.nodup_nil
        (List.disjoint_nil_left _)).mp hsv
      have hc_nd : (c.verts ++ seen).Nodup :=
        List.nodup_append.mpr ⟨by simpa using h0.1, hs_nd, disjoint_iff_ne.mp h0.2⟩
      have hrec := ih (c :: after) (c.verts ++ seen) hc_nd (by simp [List.flatMap_cons, hs_eq]) hK
      simpa [List.reverse_cons, List.append_assoc] using hrec

/-- `scanClows` on `B.reverse ++ [c] ++ P.reverse` returns `c` with conflict `hit` when `B`
has no repeated vertices. -/
theorem scanClows_prefix_eq {n : ℕ} (P B : List (Clow n)) (c : Clow n) (hit : HitData n)
    (hB : (B.flatMap Clow.verts).Nodup)
    (hc : scanVerts (B.flatMap Clow.verts) [] c.verts = some hit) :
    scanClows (B.reverse ++ [c] ++ P.reverse) [] [] = some ⟨P.reverse, c, B, hit⟩ := by
  have hgen : ∀ rev after seen, rev.reverse ++ after = B → seen = after.flatMap Clow.verts →
      seen.Nodup →
      (∀ d ∈ rev, d.verts.Nodup ∧ d.verts.Disjoint seen) →
      (rev.flatMap Clow.verts).Nodup →
      scanClows (rev ++ c :: P.reverse) after seen =
        some ⟨P.reverse, c, B, hit⟩ := by
    intro rev
    induction rev with
    | nil =>
      intro after seen hB_eq hseq _ _ _
      simp only [List.nil_append, List.reverse_nil] at hB_eq ⊢
      subst hB_eq
      subst hseq
      dsimp only [scanClows]
      rw [hc]
    | cons d ds ih =>
      intro after seen hB_eq hseq hnd hd_ok hflat
      dsimp only [List.cons_append, scanClows]
      have hd0 := hd_ok d List.mem_cons_self
      have hnone : scanVerts seen [] d.verts = none :=
        (scanVerts_none_iff seen [] d.verts List.nodup_nil (List.disjoint_nil_left _)).mpr
          ⟨by simpa using hd0.1, hd0.2⟩
      rw [hnone]
      have hnd' : (d.verts ++ seen).Nodup :=
        List.nodup_append.mpr ⟨hd0.1, hnd, disjoint_iff_ne.mp hd0.2⟩
      have hds_ok : ∀ e ∈ ds, e.verts.Nodup ∧ e.verts.Disjoint (d.verts ++ seen) := by
        intro e he
        have he0 := hd_ok e (List.mem_cons_of_mem _ he)
        have hflat' : (d.verts ++ ds.flatMap Clow.verts).Nodup := by
          rw [List.flatMap_cons] at hflat
          exact hflat
        have hdisj_ed : e.verts.Disjoint d.verts := by
          intro v hve hvd
          have hve' : v ∈ ds.flatMap Clow.verts := List.mem_flatMap.mpr ⟨e, he, hve⟩
          exact (List.nodup_append.mp hflat').2.2 v hvd v hve' rfl
        exact ⟨he0.1, List.disjoint_append_right.mpr ⟨hdisj_ed, he0.2⟩⟩
      have hflat_ds : (ds.flatMap Clow.verts).Nodup := by
        rw [List.flatMap_cons, List.nodup_append] at hflat
        exact hflat.2.1
      have hB_eq' : ds.reverse ++ d :: after = B := by
        simpa [List.reverse_cons, List.append_assoc] using hB_eq
      exact ih (d :: after) (d.verts ++ seen) hB_eq' (by simp [List.flatMap_cons, hseq])
        hnd' hds_ok hflat_ds
  have hB_rev_flat : (B.reverse.flatMap Clow.verts).Nodup :=
    (perm_flatMap Clow.verts (List.reverse_perm B)).nodup_iff.mpr hB
  have hB_disj : ∀ d ∈ B.reverse, d.verts.Nodup ∧ d.verts.Disjoint ([] : List (Fin n)) := by
    intro d hd
    have hdm : d ∈ B := List.mem_reverse.mp hd
    obtain ⟨l1, l2, hB_eq⟩ := List.append_of_mem hdm
    have hnd_d : d.verts.Nodup := by
      have : (l1.flatMap Clow.verts ++ d.verts ++ l2.flatMap Clow.verts).Nodup := by
        simpa [hB_eq, List.flatMap_append, List.flatMap_cons, List.append_assoc] using hB
      exact (List.nodup_append.mp (List.nodup_append.mp this).1).2.1
    exact ⟨hnd_d, List.disjoint_nil_right _⟩
  have hres := hgen B.reverse [] [] (by simp) rfl List.nodup_nil hB_disj hB_rev_flat
  simpa [List.append_assoc] using hres

end Matrix

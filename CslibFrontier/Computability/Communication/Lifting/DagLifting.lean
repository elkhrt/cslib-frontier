module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Depth
public import CslibFrontier.Computability.Communication.Lifting.Partition
public import CslibFrontier.Computability.Communication.Lifting.Volume
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified DAG-Like Query-to-Communication Lifting for Triangle-DAGs and Rectangle-DAGs

This module proves a unified DAG-like query-to-communication lifting theorem for index-gadget
composed CNF search problems, covering both combinatorial Rectangle-DAGs and real-halfspace
Triangle-DAGs simultaneously:

* `TriangleDAG F`: a topologically ordered DAG of vertices carrying real halfspace triangles
  `{(x, y) | A k x + B k y < thresh k}` covering all inputs at the root, with each leaf
  certifying a falsified clause `c ∈ F` on the composed index gadget `ind x y` and each internal
  vertex covered by the union of two strictly earlier children.
* `RectangleDAG F`: a DAG of combinatorial rectangles `X k × Y k` solving the index-lifted CNF
  search problem, embedded losslessly into `TriangleDAG F` of identical size and depth via
  `RectangleDAG.toTriangleDAG`.
* `dagLifting_triangleDAG`: any `TriangleDAG F` of size `S` and depth `D` yields a width-`2 * w`,
  depth-`D * w` resolution refutation of `F` under explicit gadget-size, density, and deficiency
  thresholds.
* `dagLifting_rectangleDAG`: specialization to `RectangleDAG F`.

The proof proceeds by bottom-up deletion of low-rank Bob slices and non-dense Alice inputs,
followed by a top-down invariant combining median triangle splitting, the density-restoring
full-range lemma, block fixing, and depth-bounded existential pebble Duplicator strategies.

## Main definitions

* `CslibFrontier.Computability.Communication.Lifting.TriangleStep`,
  `CslibFrontier.Computability.Communication.Lifting.TriangleDAG`:
  triangle-DAG solvers for index-lifted CNF search problems.
* `CslibFrontier.Computability.Communication.Lifting.RectangleDAG`:
  rectangle-DAG solvers for index-lifted CNF search problems.

## Main results

* `CslibFrontier.Computability.Communication.Lifting.RectangleDAG.toTriangleDAG`:
  lossless embedding of rectangle-DAGs into triangle-DAGs preserving size and depth.
* `CslibFrontier.Computability.Communication.Lifting.dagLifting_triangleDAG`:
  unified DAG-like lifting theorem for triangle-DAGs.
* `CslibFrontier.Computability.Communication.Lifting.dagLifting_rectangleDAG`:
  DAG-like lifting theorem for rectangle-DAGs.
-/

public section

namespace CslibFrontier.Computability.Communication.Lifting

open Cslib.Logic.PL
open Cslib.Communication.Lifting
open CslibFrontier.Logics.Propositional.Resolution
open scoped Finset

/-! ### Triangle-DAGs and Rectangle-DAGs -/

/-- Step justification at a vertex of a `TriangleDAG` or `RectangleDAG` of size `size`. -/
inductive TriangleStep {n : ℕ} (F : CNF (Fin n)) (size : ℕ) where
  /-- Leaf node labeling a clause `c ∈ F`. -/
  | leaf (c : Clause (Fin n)) (hc : c ∈ F)
  /-- Internal node splitting into two strictly earlier vertices `u₁, u₂`. -/
  | split (u₁ u₂ : Fin size)

/-- A **Triangle-DAG** solving the index-lifted search problem of `F`: vertices
`0, ..., size - 1` carry real triangles `{(x, y) | A k x + B k y < thresh k}` with root
`size - 1` covering all inputs, every leaf falsifying a clause `c ∈ F` on `ind x y`, and every
internal vertex covered by two strictly earlier children. -/
structure TriangleDAG {n m : ℕ} (F : CNF (Fin n)) where
  /-- Number of vertices in the DAG (at least 1). -/
  size : ℕ
  /-- The DAG has at least one vertex (the root `size - 1`). -/
  size_pos : 0 < size
  /-- Alice's real weight function at each vertex. -/
  A : Fin size → (Fin n → Fin m) → ℝ
  /-- Bob's real weight function at each vertex. -/
  B : Fin size → (Fin n → Fin m → Bool) → ℝ
  /-- Threshold at each vertex. -/
  thresh : Fin size → ℝ
  /-- The root vertex `size - 1` covers all input pairs `(x, y)`. -/
  root_univ : ∀ x y,
    A ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩ x +
    B ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩ y <
    thresh ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩
  /-- Leaf or internal split label at each vertex. -/
  step : Fin size → TriangleStep F size
  /-- Topological ordering and soundness at every vertex. -/
  step_spec : ∀ k : Fin size,
    match step k with
    | .leaf c _ => ∀ x y, A k x + B k y < thresh k → c.eval (ind x y) = false
    | .split u₁ u₂ => u₁.val < k.val ∧ u₂.val < k.val ∧
        ∀ x y, A k x + B k y < thresh k →
          A u₁ x + B u₁ y < thresh u₁ ∨ A u₂ x + B u₂ y < thresh u₂

namespace TriangleDAG

variable {n m : ℕ} {F : CNF (Fin n)}

/-- The root vertex `size - 1` of a `TriangleDAG`. -/
@[expose] def root (T : TriangleDAG (n := n) (m := m) F) : Fin T.size :=
  ⟨T.size - 1, Nat.sub_lt T.size_pos Nat.one_pos⟩

/-- Height (depth) of vertex `k` in a `TriangleDAG`, defined by strong recursion on `k.val`. -/
def depthAt (T : TriangleDAG (n := n) (m := m) F) : Fin T.size → ℕ :=
  fun k => depthAux k.val k.isLt
where
  depthAux : ∀ (v : ℕ), v < T.size → ℕ := fun v hv =>
    match h : T.step ⟨v, hv⟩ with
    | .leaf _ _ => 0
    | .split u₁ u₂ =>
      have hspec := T.step_spec ⟨v, hv⟩
      have hu₁ : u₁.val < v := by rw [h] at hspec; exact hspec.1
      have hu₂ : u₂.val < v := by rw [h] at hspec; exact hspec.2.1
      max (depthAux u₁.val u₁.isLt) (depthAux u₂.val u₂.isLt) + 1
  termination_by v => v

/-- Depth of a `TriangleDAG`: the height of its root vertex `size - 1`. -/
@[expose] def depth (T : TriangleDAG (n := n) (m := m) F) : ℕ :=
  T.depthAt T.root

/-- A leaf vertex of a `TriangleDAG` has depth `0`. -/
theorem depthAt_eq_zero_of_leaf {T : TriangleDAG (n := n) (m := m) F} {k : Fin T.size}
    {c : Clause (Fin n)} {hc : c ∈ F} (h : T.step k = .leaf c hc) :
    T.depthAt k = 0 := by
  unfold depthAt
  rw [depthAt.depthAux]
  split
  · rfl
  · rename_i u₁ u₂ h'
    rw [Fin.eta] at h'
    rw [h] at h'; cases h'

/-- An internal split vertex of a `TriangleDAG` has depth one more than the maximum depth of its
two children. -/
theorem depthAt_eq_of_split {T : TriangleDAG (n := n) (m := m) F} {k u₁ u₂ : Fin T.size}
    (h : T.step k = .split u₁ u₂) :
    T.depthAt k = max (T.depthAt u₁) (T.depthAt u₂) + 1 := by
  unfold depthAt
  conv_lhs => rw [depthAt.depthAux]
  split
  · rename_i c hc h'
    rw [Fin.eta] at h'
    rw [h] at h'; cases h'
  · rename_i v₁ v₂ h'
    rw [Fin.eta] at h'
    rw [h] at h'
    cases h'
    rfl

/-- The depth at the root vertex equals `T.depth`. -/
theorem depthAt_root_eq_depth (T : TriangleDAG (n := n) (m := m) F) :
    T.depthAt T.root = T.depth := rfl

end TriangleDAG

/-- A **Rectangle-DAG** solving the index-lifted search problem of `F`: each vertex `k` carries a
combinatorial rectangle `X k × Y k`. -/
structure RectangleDAG {n m : ℕ} (F : CNF (Fin n)) where
  /-- Number of vertices in the DAG (at least 1). -/
  size : ℕ
  /-- The DAG has at least one vertex. -/
  size_pos : 0 < size
  /-- Alice side of the rectangle at each vertex. -/
  X : Fin size → Set (Fin n → Fin m)
  /-- Bob side of the rectangle at each vertex. -/
  Y : Fin size → Set (Fin n → Fin m → Bool)
  /-- The root covers all inputs. -/
  root_univ : ∀ x y,
    x ∈ X ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩ ∧
    y ∈ Y ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩
  /-- Leaf or internal split label at each vertex. -/
  step : Fin size → TriangleStep F size
  /-- Topological ordering and soundness at every vertex. -/
  step_spec : ∀ k : Fin size,
    match step k with
    | .leaf c _ => ∀ x y, x ∈ X k → y ∈ Y k → c.eval (ind x y) = false
    | .split u₁ u₂ => u₁.val < k.val ∧ u₂.val < k.val ∧
        ∀ x y, x ∈ X k → y ∈ Y k → (x ∈ X u₁ ∧ y ∈ Y u₁) ∨ (x ∈ X u₂ ∧ y ∈ Y u₂)

/-- Lossless embedding of a `RectangleDAG` into a `TriangleDAG` with identical `size`, `step`,
and `depth`: encode `x ∈ X k ∧ y ∈ Y k` as `1[x ∉ X k] + 1[y ∉ Y k] < 1`. -/
@[expose] noncomputable def RectangleDAG.toTriangleDAG {n m : ℕ} {F : CNF (Fin n)}
    (R : RectangleDAG (n := n) (m := m) F) : TriangleDAG (n := n) (m := m) F where
  size := R.size
  size_pos := R.size_pos
  A k x := by classical exact if x ∈ R.X k then 0 else 1
  B k y := by classical exact if y ∈ R.Y k then 0 else 1
  thresh _ := 1
  root_univ x y := by
    classical
    obtain ⟨hx, hy⟩ := R.root_univ x y
    simp [hx, hy]
  step := R.step
  step_spec k := by
    classical
    have hspec := R.step_spec k
    cases hst : R.step k with
    | leaf c hc =>
      rw [hst] at hspec
      intro x y hlt
      by_cases hx : x ∈ R.X k <;> by_cases hy : y ∈ R.Y k
      · exact hspec x y hx hy
      · simp [hx, hy] at hlt
      · simp [hx, hy] at hlt
      · simp [hx, hy] at hlt; linarith
    | split u₁ u₂ =>
      rw [hst] at hspec
      refine ⟨hspec.1, hspec.2.1, fun x y hlt => ?_⟩
      by_cases hx : x ∈ R.X k <;> by_cases hy : y ∈ R.Y k
      · rcases hspec.2.2 x y hx hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; simp [h1, h2]
        · right; simp [h1, h2]
      · simp [hx, hy] at hlt
      · simp [hx, hy] at hlt
      · simp [hx, hy] at hlt; linarith

/-- Depth of a `RectangleDAG` (inherited from `toTriangleDAG`). -/
@[expose] noncomputable def RectangleDAG.depth {n m : ℕ} {F : CNF (Fin n)}
    (R : RectangleDAG (n := n) (m := m) F) : ℕ :=
  R.toTriangleDAG.depth

/-! ### Helper Lemmas: Median Split, Slice Encoding, and Bounded Dense Pieces -/

/-- Any nonempty finite set `Q` has an element `y_mid ∈ Q` splitting `f : α → ℝ` so that both
`{y ∈ Q | f y ≤ f y_mid}` and `{y ∈ Q | f y_mid ≤ f y}` contain at least half of `Q`. -/
private theorem exists_median_split {α : Type*} (Q : Finset α)
    (hQ : Q.Nonempty) (f : α → ℝ) :
    ∃ y_mid ∈ Q,
      #Q ≤ 2 * #(Q.filter fun y => f y ≤ f y_mid) ∧
      #Q ≤ 2 * #(Q.filter fun y => f y_mid ≤ f y) := by
  classical
  let S := Q.filter fun y => #Q ≤ 2 * #(Q.filter fun y' => f y' ≤ f y)
  have hSne : S.Nonempty := by
    obtain ⟨ymax, hymax, hmax⟩ := Finset.exists_max_image Q f hQ
    have hfilt : Q.filter (fun y' => f y' ≤ f ymax) = Q :=
      Finset.filter_true_of_mem fun y' hy' => hmax y' hy'
    exact ⟨ymax, Finset.mem_filter.mpr ⟨hymax, by rw [hfilt]; omega⟩⟩
  obtain ⟨ymid, hymidS, hmin⟩ := Finset.exists_min_image S f hSne
  obtain ⟨hymidQ, hlo⟩ := Finset.mem_filter.mp hymidS
  refine ⟨ymid, hymidQ, hlo, ?_⟩
  let Qlt := Q.filter fun y' => f y' < f ymid
  let Qhi := Q.filter fun y' => f ymid ≤ f y'
  have hpart : #Q ≤ #Qlt + #Qhi := by
    have hsub : Q ⊆ Qlt ∪ Qhi := fun y hy => by
      by_cases h : f y < f ymid
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, not_lt.mp h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le Qlt Qhi)
  have hlt_small : 2 * #Qlt < #Q ∨ #Qlt = 0 := by
    by_cases hne : Qlt.Nonempty
    · left
      obtain ⟨ylt, hylt, hmax_lt⟩ := Finset.exists_max_image Qlt f hne
      obtain ⟨hyltQ, hylt_lt⟩ := Finset.mem_filter.mp hylt
      have hnotS : ylt ∉ S := fun hS => not_le.mpr hylt_lt (hmin ylt hS)
      have hcard_ylt : 2 * #(Q.filter fun y' => f y' ≤ f ylt) < #Q := by
        by_contra hge
        exact hnotS (Finset.mem_filter.mpr ⟨hyltQ, not_lt.mp hge⟩)
      have hsub : Qlt ⊆ Q.filter fun y' => f y' ≤ f ylt := fun y hy =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, hmax_lt y hy⟩
      have hle := Finset.card_le_card hsub
      omega
    · right
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
  change #Q ≤ 2 * #Qhi
  rcases hlt_small with h1 | h0 <;> omega

/-- A slice code `f : Fin w → Option (Fin n × Fin m × Bool)` determines the set of Bob inputs
satisfying `y i a = b` for every entry `some (i, a, b)` in the range of `f`. -/
private def SliceCode (n m w : ℕ) : Type :=
  Fin w → Option (Fin n × Fin m × Bool)

private noncomputable instance instFintypeSliceCode (n m w : ℕ) : Fintype (SliceCode n m w) := by
  unfold SliceCode; infer_instance

private theorem card_sliceCode (n m w : ℕ) :
    Fintype.card (SliceCode n m w) = (2 * n * m + 1) ^ w := by
  unfold SliceCode
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
  congr 1; ring

/-- Predicate that Bob's input `y` matches slice code `fc`. -/
private def MatchesSlice {n m w : ℕ} (fc : SliceCode n m w) (y : Fin n → Fin m → Bool) : Prop :=
  ∀ j : Fin w, match fc j with
    | none => True
    | some (i, a, b) => y i a = b

/-- Any `(I, α, ρ)` with `#I ≤ w` is exactly represented by some `fc : SliceCode n m w`. -/
private theorem exists_sliceCode {n m w : ℕ} (I : Finset (Fin n)) (hI : #I ≤ w)
    (α : Fin n → Fin m) (ρ : Fin n → Bool) :
    ∃ fc : SliceCode n m w, ∀ y : Fin n → Fin m → Bool,
      MatchesSlice fc y ↔ ∀ i ∈ I, y i (α i) = ρ i := by
  let L := I.toList
  have hLlen : L.length ≤ w := by simpa [L, Finset.length_toList] using hI
  let fc : SliceCode n m w := fun j =>
    if h : j.val < L.length then
      let i := L[j.val]'h
      some (i, α i, ρ i)
    else none
  refine ⟨fc, fun y => ⟨fun h i hi => ?_, fun h j => ?_⟩⟩
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hi)
    have h' := h ⟨t, lt_of_lt_of_le ht hLlen⟩
    have htL : t < L.length := ht
    simp only [fc, htL, ↓reduceDIte] at h'
    exact h'
  · simp only [fc]
    split_ifs with hj
    · exact h (L[j.val]'hj) (Finset.mem_toList.mp (List.getElem_mem hj))
    · trivial

/-- A `(w, τ)`-dense piece inside `W` containing `x`: a subset `P ⊆ W` with `x ∈ P`, fixed on
some `I` (`#I ≤ w`), and `τ`-dense on `Iᶜ`. -/
private def HasDensePiece {n m : ℕ} (w : ℕ) (τ : ℝ) (W : Finset (Fin n → Fin m))
    (x : Fin n → Fin m) : Prop :=
  ∃ (I : Finset (Fin n)) (α : Fin n → Fin m) (P : Finset (Fin n → Fin m)),
    #I ≤ w ∧ x ∈ P ∧ P ⊆ W ∧ (∀ x' ∈ P, ∀ i ∈ I, x' i = α i) ∧ IsDense τ Iᶜ P

/-- One step of Bob's bottom-up low-rank tail deletion at vertex `k`. -/
private noncomputable def bobDelStep {n m : ℕ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F)
    (w Δ : ℕ) (k : ℕ) (hk : k < T.size) (Ycur : Finset (Fin n → Fin m → Bool)) :
    Finset (Fin n → Fin m → Bool) := by
  classical
  exact (Finset.univ : Finset (SliceCode n m w)).biUnion fun fc =>
    let slice := Ycur.filter (MatchesSlice fc)
    slice.filter fun y =>
      (#(slice.filter fun y' => T.B ⟨k, hk⟩ y' ≤ T.B ⟨k, hk⟩ y) : ℝ) * (2 : ℝ) ^ Δ <
        (2 : ℝ) ^ (n * m)

/-- Bob's surviving input set after deleting bad inputs for vertices `0, ..., j - 1`. -/
private noncomputable def bobSurviving {n m : ℕ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F) (w Δ : ℕ) : ℕ → Finset (Fin n → Fin m → Bool)
  | 0 => Finset.univ
  | j + 1 =>
    if h : j < T.size then
      bobSurviving T w Δ j \ bobDelStep T w Δ j h (bobSurviving T w Δ j)
    else bobSurviving T w Δ j

private theorem bobSurviving_anti {n m w Δ : ℕ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F) {u k : ℕ} (huk : u ≤ k) :
    bobSurviving T w Δ k ⊆ bobSurviving T w Δ u := by
  induction k with
  | zero =>
    have : u = 0 := by omega
    subst this; exact subset_rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le huk with hlt | rfl
    · refine (?_ : bobSurviving T w Δ (k + 1) ⊆ bobSurviving T w Δ k).trans (ih (by omega))
      simp only [bobSurviving]
      split_ifs
      · exact Finset.sdiff_subset
      · exact subset_rfl
    · exact subset_rfl

private theorem bobDelStep_card {n m w Δ : ℕ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F)
    (hBob : 4 * (T.size : ℝ) * ((2 * n * m + 1 : ℕ) : ℝ) ^ w ≤ (2 : ℝ) ^ Δ)
    (j : ℕ) (hj : j < T.size) (Ycur : Finset (Fin n → Fin m → Bool)) :
    (#(bobDelStep T w Δ j hj Ycur) : ℝ) * (4 * (T.size : ℝ)) ≤ (2 : ℝ) ^ (n * m) := by
  classical
  have hslice_le : ∀ fc : SliceCode n m w,
      (#((Ycur.filter (MatchesSlice fc)).filter fun y =>
          (#((Ycur.filter (MatchesSlice fc)).filter fun y' =>
            T.B ⟨j, hj⟩ y' ≤ T.B ⟨j, hj⟩ y) : ℝ) * (2 : ℝ) ^ Δ < (2 : ℝ) ^ (n * m)) : ℝ) *
        (2 : ℝ) ^ Δ ≤ (2 : ℝ) ^ (n * m) := by
    intro fc
    let slice := Ycur.filter (MatchesSlice fc)
    let bad := slice.filter fun y =>
      (#(slice.filter fun y' => T.B ⟨j, hj⟩ y' ≤ T.B ⟨j, hj⟩ y) : ℝ) * (2 : ℝ) ^ Δ <
        (2 : ℝ) ^ (n * m)
    by_cases hne : bad.Nonempty
    · obtain ⟨ymax, hymax, hmax⟩ := Finset.exists_max_image bad (T.B ⟨j, hj⟩) hne
      have hsub : bad ⊆ slice.filter fun y' => T.B ⟨j, hj⟩ y' ≤ T.B ⟨j, hj⟩ ymax := fun y hy =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, hmax y hy⟩
      have hle : (#bad : ℝ) ≤ #(slice.filter fun y' => T.B ⟨j, hj⟩ y' ≤ T.B ⟨j, hj⟩ ymax) := by
        exact_mod_cast Finset.card_le_card hsub
      have hlt := (Finset.mem_filter.mp hymax).2
      have h2Δ : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp only [bad] at hne
      rw [hne]; simp
  have hsum_le : (#(bobDelStep T w Δ j hj Ycur) : ℝ) * (2 : ℝ) ^ Δ ≤
      ((Fintype.card (SliceCode n m w) : ℝ)) * (2 : ℝ) ^ (n * m) := by
    have h1_nat : #(bobDelStep T w Δ j hj Ycur) ≤
        ∑ fc : SliceCode n m w,
          #((Ycur.filter (MatchesSlice fc)).filter fun y =>
            (#((Ycur.filter (MatchesSlice fc)).filter fun y' =>
              T.B ⟨j, hj⟩ y' ≤ T.B ⟨j, hj⟩ y) : ℝ) * (2 : ℝ) ^ Δ < (2 : ℝ) ^ (n * m)) := by
      unfold bobDelStep
      exact Finset.card_biUnion_le
    have h1 : (#(bobDelStep T w Δ j hj Ycur) : ℝ) ≤
        ∑ fc : SliceCode n m w,
          (#((Ycur.filter (MatchesSlice fc)).filter fun y =>
            (#((Ycur.filter (MatchesSlice fc)).filter fun y' =>
              T.B ⟨j, hj⟩ y' ≤ T.B ⟨j, hj⟩ y) : ℝ) * (2 : ℝ) ^ Δ < (2 : ℝ) ^ (n * m)) : ℝ) := by
      exact_mod_cast h1_nat
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Δ)
    rw [Finset.sum_mul] at h2
    have h3 : (∑ fc : SliceCode n m w,
        (#((Ycur.filter (MatchesSlice fc)).filter fun y =>
          (#((Ycur.filter (MatchesSlice fc)).filter fun y' =>
            T.B ⟨j, hj⟩ y' ≤ T.B ⟨j, hj⟩ y) : ℝ) * (2 : ℝ) ^ Δ < (2 : ℝ) ^ (n * m)) : ℝ) *
          (2 : ℝ) ^ Δ) ≤ ∑ _fc : SliceCode n m w, (2 : ℝ) ^ (n * m) :=
      Finset.sum_le_sum fun fc _ => hslice_le fc
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    exact h2.trans h3
  rw [card_sliceCode] at hsum_le
  have hcast : (((2 * n * m + 1) ^ w : ℕ) : ℝ) = ((2 * n * m + 1 : ℕ) : ℝ) ^ w := by
    push_cast; rfl
  rw [hcast] at hsum_le
  have hpow_pos : (0 : ℝ) < ((2 * n * m + 1 : ℕ) : ℝ) ^ w := by positivity
  have hmul := mul_le_mul_of_nonneg_left hBob
    (by positivity : (0 : ℝ) ≤ #(bobDelStep T w Δ j hj Ycur))
  have hcomb : (#(bobDelStep T w Δ j hj Ycur) : ℝ) * (4 * (T.size : ℝ)) *
      ((2 * n * m + 1 : ℕ) : ℝ) ^ w ≤
      (2 : ℝ) ^ (n * m) * ((2 * n * m + 1 : ℕ) : ℝ) ^ w := by linarith
  exact le_of_mul_le_mul_right hcomb hpow_pos

private theorem bobSurviving_size {n m w Δ : ℕ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F)
    (hBob : 4 * (T.size : ℝ) * ((2 * n * m + 1 : ℕ) : ℝ) ^ w ≤ (2 : ℝ) ^ Δ) :
    ∀ j ≤ T.size,
      (2 : ℝ) ^ (n * m) * (4 * (T.size : ℝ) - (j : ℝ)) ≤
        (#(bobSurviving T w Δ j) : ℝ) * (4 * (T.size : ℝ)) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [bobSurviving, Nat.cast_zero, sub_zero]
    have hcard : (#(Finset.univ : Finset (Fin n → Fin m → Bool)) : ℝ) = (2 : ℝ) ^ (n * m) := by
      simp [Fintype.card_pi, ← pow_mul, mul_comm]
    rw [hcard]
  | succ j ih =>
    intro hj
    have hjlt : j < T.size := by omega
    have hprev := ih (by omega)
    have hdiff : bobSurviving T w Δ (j + 1) =
        bobSurviving T w Δ j \ bobDelStep T w Δ j hjlt (bobSurviving T w Δ j) := by
      simp [bobSurviving, hjlt]
    have hcard_ge : #(bobSurviving T w Δ j) ≤
        #(bobSurviving T w Δ (j + 1)) + #(bobDelStep T w Δ j hjlt (bobSurviving T w Δ j)) := by
      rw [hdiff]
      exact Finset.card_le_card_sdiff_add_card
    have hcard_ge' : (#(bobSurviving T w Δ j) : ℝ) ≤
        (#(bobSurviving T w Δ (j + 1)) : ℝ) +
          #(bobDelStep T w Δ j hjlt (bobSurviving T w Δ j)) := by
      exact_mod_cast hcard_ge
    have hstep := bobDelStep_card T hBob j hjlt (bobSurviving T w Δ j)
    push_cast
    nlinarith

private theorem bobSurviving_reset {n m w Δ : ℕ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F)
    {u k : Fin T.size} (huk : u.val < k.val)
    {y : Fin n → Fin m → Bool} (hyk : y ∈ bobSurviving T w Δ k.val)
    (I : Finset (Fin n)) (hI : #I ≤ w)
    (α : Fin n → Fin m) (ρ : Fin n → Bool) (hyρ : ∀ i ∈ I, y i (α i) = ρ i) :
    ∃ (η : Fin n → Fin m → Bool) (Q_new : Finset (Fin n → Fin m → Bool)),
      Q_new.Nonempty ∧ Q_new ⊆ bobSurviving T w Δ u.val ∧
      (∀ y' ∈ Q_new, T.B u y' ≤ T.B u y) ∧
      (∀ y' ∈ Q_new, ∀ i ∈ I, y' i = η i) ∧
      (∀ i ∈ I, η i (α i) = ρ i) ∧
      (2 : ℝ) ^ (#Iᶜ * m) ≤ (2 : ℝ) ^ Δ * #Q_new := by
  classical
  have hyu1 : y ∈ bobSurviving T w Δ (u.val + 1) := bobSurviving_anti T (by omega) hyk
  have hyu1_eq : bobSurviving T w Δ (u.val + 1) =
      bobSurviving T w Δ u.val \ bobDelStep T w Δ u.val u.isLt (bobSurviving T w Δ u.val) := by
    simp [bobSurviving, u.isLt]
  rw [hyu1_eq] at hyu1
  obtain ⟨hyu, hynot⟩ := Finset.mem_sdiff.mp hyu1
  obtain ⟨fc, hfc⟩ := exists_sliceCode (m := m) I hI α ρ
  have hy_slice : y ∈ (bobSurviving T w Δ u.val).filter (MatchesSlice fc) :=
    Finset.mem_filter.mpr ⟨hyu, (hfc y).mpr hyρ⟩
  have hy_not_bad : ¬ ((#(((bobSurviving T w Δ u.val).filter (MatchesSlice fc)).filter fun y' =>
      T.B u y' ≤ T.B u y) : ℝ) * (2 : ℝ) ^ Δ < (2 : ℝ) ^ (n * m)) := by
    intro hlt
    apply hynot
    unfold bobDelStep
    exact Finset.mem_biUnion.mpr ⟨fc, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hy_slice, hlt⟩⟩
  push Not at hy_not_bad
  let Z : Finset (Fin n → Fin m → Bool) :=
    ((bobSurviving T w Δ u.val).filter (MatchesSlice fc)).filter fun y' => T.B u y' ≤ T.B u y
  have hZ_large : (2 : ℝ) ^ (n * m) ≤ (#Z : ℝ) * (2 : ℝ) ^ Δ := hy_not_bad
  have hZ_allow : allowing Z I α ρ = Z := by
    ext y'
    simp only [allowing, Finset.mem_filter, and_iff_left_iff_imp]
    intro hy'
    exact (hfc y').mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy').1).2
  obtain ⟨η, hη, hfix⟩ := exists_fix_blocks Z I α ρ
  rw [hZ_allow] at hfix
  let Q_new := Z.filter fun y' => ∀ i ∈ I, y' i = η i
  have hpow_split : (2 : ℝ) ^ (n * m) = (2 : ℝ) ^ (#Iᶜ * m) * (2 : ℝ) ^ (m * #I) := by
    rw [← pow_add]
    congr 1
    have hcard := Finset.card_add_card_compl I
    rw [Fintype.card_fin] at hcard
    have : #Iᶜ * m + m * #I = (#I + #Iᶜ) * m := by ring
    rw [this, hcard]
  have hQ_card : (2 : ℝ) ^ (#Iᶜ * m) ≤ (2 : ℝ) ^ Δ * #Q_new := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m * #I) := by positivity
    have h1 : (2 : ℝ) ^ (#Iᶜ * m) * (2 : ℝ) ^ (m * #I) ≤
        ((2 : ℝ) ^ Δ * #Q_new) * (2 : ℝ) ^ (m * #I) := by
      rw [← hpow_split]
      calc (2 : ℝ) ^ (n * m) ≤ (#Z : ℝ) * (2 : ℝ) ^ Δ := hZ_large
        _ ≤ (#Q_new * (2 : ℝ) ^ (m * #I)) * (2 : ℝ) ^ Δ :=
            mul_le_mul_of_nonneg_right hfix (by positivity)
        _ = ((2 : ℝ) ^ Δ * #Q_new) * (2 : ℝ) ^ (m * #I) := by ring
    exact le_of_mul_le_mul_right h1 h2m_pos
  have hQ_ne : Q_new.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (#Q_new : ℝ) := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (#Iᶜ * m) := by positivity
      have h2 : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
      nlinarith
    exact_mod_cast hpos
  refine ⟨η, Q_new, hQ_ne, fun y' hy' => (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hy').1).1).1,
    fun y' hy' => (Finset.mem_filter.mp (Finset.mem_filter.mp hy').1).2,
    fun y' hy' => (Finset.mem_filter.mp hy').2, hη, hQ_card⟩

/-- One step of Alice's bottom-up deletion of inputs lacking a `(w, τ)`-dense piece at `k`. -/
private noncomputable def aliceDelStep {n m : ℕ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F) (w : ℕ) (τ : ℝ) (k : ℕ) (hk : k < T.size)
    (Xcur : Finset (Fin n → Fin m)) : Finset (Fin n → Fin m) := by
  classical
  exact Xcur.filter fun x =>
    ¬ HasDensePiece w τ (Xcur.filter fun x' => T.A ⟨k, hk⟩ x' ≤ T.A ⟨k, hk⟩ x) x

/-- Alice's surviving input set after deleting bad inputs for vertices `0, ..., j - 1`. -/
private noncomputable def aliceSurviving {n m : ℕ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F) (w : ℕ) (τ : ℝ) : ℕ → Finset (Fin n → Fin m)
  | 0 => Finset.univ
  | j + 1 =>
    if h : j < T.size then
      aliceSurviving T w τ j \ aliceDelStep T w τ j h (aliceSurviving T w τ j)
    else aliceSurviving T w τ j

private theorem aliceSurviving_anti {n m w : ℕ} {τ : ℝ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F) {u k : ℕ} (huk : u ≤ k) :
    aliceSurviving T w τ k ⊆ aliceSurviving T w τ u := by
  induction k with
  | zero =>
    have : u = 0 := by omega
    subst this; exact subset_rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le huk with hlt | rfl
    · refine (?_ : aliceSurviving T w τ (k + 1) ⊆ aliceSurviving T w τ k).trans (ih (by omega))
      simp only [aliceSurviving]
      split_ifs
      · exact Finset.sdiff_subset
      · exact subset_rfl
    · exact subset_rfl

private theorem aliceDelStep_card {n m w : ℕ} {τ : ℝ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F)
    (hτ : 0 < τ) (hτm : 2 * τ ≤ (m : ℝ))
    (hAlice : 4 * (T.size : ℝ) * τ ^ w < (m : ℝ) ^ w)
    (j : ℕ) (hj : j < T.size) (Xcur : Finset (Fin n → Fin m)) :
    (#(aliceDelStep T w τ j hj Xcur) : ℝ) * (4 * (T.size : ℝ)) < (m : ℝ) ^ n := by
  classical
  have hS_pos : (0 : ℝ) < (T.size : ℝ) := by exact_mod_cast T.size_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let E := aliceDelStep T w τ j hj Xcur
  by_contra hge
  push Not at hge
  have hEne : E.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (#E : ℝ) := by
      have hm' : (0 : ℝ) < (m : ℝ) ^ n := by positivity
      nlinarith
    exact_mod_cast hpos
  obtain ⟨I, α, -, hPne, hPE, hPfix, hPdense, hPcard⟩ :=
    exists_dense_agreeOn hτ (Finset.univ : Finset (Fin n)) hEne
  let P := agreeOn E I α
  have hI_le : #I ≤ w := by
    by_contra hIgt
    push Not at hIgt
    have hP_le : (#P : ℝ) ≤ (m : ℝ) ^ #Iᶜ := by
      exact_mod_cast card_le_pow_of_fixed (J := I) (X := P) fun x hx x' hx' i hi => by
        rw [hPfix x hx i hi, hPfix x' hx' i hi]
    have hE_le : (#E : ℝ) ≤ (m : ℝ) ^ #Iᶜ * τ ^ #I :=
      hPcard.trans (mul_le_mul_of_nonneg_right hP_le (by positivity))
    have hcard_n : #I + #Iᶜ = n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hτ_le_m : τ ≤ (m : ℝ) := by linarith
    have hdiff_pow : τ ^ #I * (m : ℝ) ^ w ≤ τ ^ w * (m : ℝ) ^ #I := by
      have hsub : #I = w + (#I - w) := by omega
      rw [hsub, pow_add, pow_add]
      have hle : τ ^ (#I - w) ≤ (m : ℝ) ^ (#I - w) := pow_le_pow_left₀ hτ.le hτ_le_m _
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ τ ^ w * (m : ℝ) ^ w)
      linarith
    have h2 : (m : ℝ) ^ n * (m : ℝ) ^ w ≤ (#E : ℝ) * (4 * (T.size : ℝ)) * (m : ℝ) ^ w :=
      mul_le_mul_of_nonneg_right hge (by positivity)
    have h3 : (#E : ℝ) * (4 * (T.size : ℝ)) * (m : ℝ) ^ w ≤
        (m : ℝ) ^ #Iᶜ * (τ ^ #I * (m : ℝ) ^ w) * (4 * (T.size : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hE_le
        (by positivity : (0 : ℝ) ≤ 4 * (T.size : ℝ) * (m : ℝ) ^ w)
      linarith
    have h4 : (m : ℝ) ^ #Iᶜ * (τ ^ #I * (m : ℝ) ^ w) * (4 * (T.size : ℝ)) ≤
        (m : ℝ) ^ #Iᶜ * (τ ^ w * (m : ℝ) ^ #I) * (4 * (T.size : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hdiff_pow (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ #Iᶜ)
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 4 * (T.size : ℝ))
      linarith
    have h5 : (m : ℝ) ^ #Iᶜ * (τ ^ w * (m : ℝ) ^ #I) * (4 * (T.size : ℝ)) =
        (m : ℝ) ^ n * (4 * (T.size : ℝ) * τ ^ w) := by
      have : (m : ℝ) ^ #Iᶜ * (m : ℝ) ^ #I = (m : ℝ) ^ n := by
        rw [← pow_add, Nat.add_comm #Iᶜ #I, hcard_n]
      calc (m : ℝ) ^ #Iᶜ * (τ ^ w * (m : ℝ) ^ #I) * (4 * (T.size : ℝ))
          = ((m : ℝ) ^ #Iᶜ * (m : ℝ) ^ #I) * (4 * (T.size : ℝ) * τ ^ w) := by ring
        _ = (m : ℝ) ^ n * (4 * (T.size : ℝ) * τ ^ w) := by rw [this]
    have h6 : (m : ℝ) ^ n * (4 * (T.size : ℝ) * τ ^ w) < (m : ℝ) ^ n * (m : ℝ) ^ w :=
      mul_lt_mul_of_pos_left hAlice (by positivity)
    linarith
  obtain ⟨xmax, hxmaxP, hmax⟩ := Finset.exists_max_image P (T.A ⟨j, hj⟩) hPne
  have hxmaxE : xmax ∈ E := hPE hxmaxP
  have hnotPiece := (Finset.mem_filter.mp hxmaxE).2
  apply hnotPiece
  refine ⟨I, α, P, hI_le, hxmaxP, fun x' hx' => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (hPE hx')).1, hmax x' hx'⟩, hPfix, ?_⟩
  simpa [Finset.compl_eq_univ_sdiff] using hPdense

private theorem aliceSurviving_size {n m w : ℕ} {τ : ℝ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F)
    (hτ : 0 < τ) (hτm : 2 * τ ≤ (m : ℝ))
    (hAlice : 4 * (T.size : ℝ) * τ ^ w < (m : ℝ) ^ w) :
    ∀ j ≤ T.size,
      (m : ℝ) ^ n * (4 * (T.size : ℝ) - (j : ℝ)) ≤
        (#(aliceSurviving T w τ j) : ℝ) * (4 * (T.size : ℝ)) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [aliceSurviving, Nat.cast_zero, sub_zero]
    have hcard : (#(Finset.univ : Finset (Fin n → Fin m)) : ℝ) = (m : ℝ) ^ n := by
      simp [Fintype.card_pi]
    rw [hcard]
  | succ j ih =>
    intro hj
    have hjlt : j < T.size := by omega
    have hprev := ih (by omega)
    have hdiff : aliceSurviving T w τ (j + 1) =
        aliceSurviving T w τ j \ aliceDelStep T w τ j hjlt (aliceSurviving T w τ j) := by
      simp [aliceSurviving, hjlt]
    have hcard_ge : #(aliceSurviving T w τ j) ≤
        #(aliceSurviving T w τ (j + 1)) +
          #(aliceDelStep T w τ j hjlt (aliceSurviving T w τ j)) := by
      rw [hdiff]
      exact Finset.card_le_card_sdiff_add_card
    have hcard_ge' : (#(aliceSurviving T w τ j) : ℝ) ≤
        (#(aliceSurviving T w τ (j + 1)) : ℝ) +
          #(aliceDelStep T w τ j hjlt (aliceSurviving T w τ j)) := by
      exact_mod_cast hcard_ge
    have hstep := (aliceDelStep_card T hτ hτm hAlice j hjlt (aliceSurviving T w τ j)).le
    push_cast
    nlinarith

private theorem aliceSurviving_cov {n m w : ℕ} {τ : ℝ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F)
    {u k : Fin T.size} (huk : u.val < k.val)
    {x : Fin n → Fin m} (hxk : x ∈ aliceSurviving T w τ k.val) :
    HasDensePiece w τ ((aliceSurviving T w τ u.val).filter fun x' => T.A u x' ≤ T.A u x) x := by
  classical
  have hxu1 : x ∈ aliceSurviving T w τ (u.val + 1) := aliceSurviving_anti T (by omega) hxk
  have hxu1_eq : aliceSurviving T w τ (u.val + 1) =
      aliceSurviving T w τ u.val \
        aliceDelStep T w τ u.val u.isLt (aliceSurviving T w τ u.val) := by
    simp [aliceSurviving, u.isLt]
  rw [hxu1_eq] at hxu1
  obtain ⟨hxu, hxnot⟩ := Finset.mem_sdiff.mp hxu1
  by_contra hno
  exact hxnot (Finset.mem_filter.mpr ⟨hxu, hno⟩)

/-! ### Unified DAG-Like Lifting Theorem -/

/-- Unified DAG-like query-to-communication lifting theorem for `TriangleDAG`:
given a `TriangleDAG` of size `S := T.size` and depth `D := T.depth` solving the index-lifted
search problem of `F`, if `τ > 0`, `2 * τ ≤ m`, `4 * S * τ ^ w < m ^ w`,
`4 * S * (2 * n * m + 1) ^ w ≤ 2 ^ Δ`, `32 * n * (Δ + 2) ≤ τ`, and `F` has no clause of width
`2 * w + 1`, then `F` admits a resolution refutation of width at most `2 * w` and depth at most
`D * w`. -/
theorem dagLifting_triangleDAG {n m w Δ : ℕ} {τ : ℝ} {F : CNF (Fin n)}
    (T : TriangleDAG (n := n) (m := m) F)
    (hFwidth : ∀ c ∈ F, c.width ≠ 2 * w + 1)
    (hτ : 0 < τ) (hτm : 2 * τ ≤ (m : ℝ))
    (hAlice : 4 * (T.size : ℝ) * τ ^ w < (m : ℝ) ^ w)
    (hBob : 4 * (T.size : ℝ) * ((2 * n * m + 1 : ℕ) : ℝ) ^ w ≤ (2 : ℝ) ^ Δ)
    (hFull : 32 * (n : ℝ) * ((Δ : ℝ) + 2) ≤ τ) :
    RefutableInWidthDepth F (2 * w) (T.depth * w) := by
  classical
  by_contra hnotRef
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hS_pos : (0 : ℝ) < (T.size : ℝ) := by exact_mod_cast T.size_pos
  have hΔ_ge : 2 ≤ Δ := by
    have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ Δ := by
      have hS1 : (1 : ℝ) ≤ (T.size : ℝ) := by exact_mod_cast T.size_pos
      have hpow1 : (1 : ℝ) ≤ ((2 * n * m + 1 : ℕ) : ℝ) ^ w := by
        have : (1 : ℝ) ≤ ((2 * n * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        exact one_le_pow₀ this
      nlinarith
    by_contra hlt
    have : Δ = 0 ∨ Δ = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at h1
  let S_dup := BoundedDuplicatorStrategy.ofNotRefutableInWidthDepth hFwidth hnotRef
  let Ystar : Fin T.size → Finset (Fin n → Fin m → Bool) := fun k => bobSurviving T w Δ k.val
  let Xstar : Fin T.size → Finset (Fin n → Fin m) := fun k => aliceSurviving T w τ k.val
  have hYstar_size := bobSurviving_size T hBob
  have hBobReset := @bobSurviving_reset n m w Δ F T
  have hXstar_size := aliceSurviving_size T hτ hτm hAlice
  have hAliceCov := @aliceSurviving_cov n m w τ F T
  let Xall : Finset (Fin n → Fin m) := Finset.univ
  have hXall_card : (#Xall : ℝ) = (m : ℝ) ^ n := by simp [Xall, Fintype.card_pi]
  let Good : Fin T.size → Prop := fun k =>
    ∃ (t : ℕ) (I : Finset (Fin n)) (α : Fin n → Fin m) (ρ : Fin n → Bool)
      (η : Fin n → Fin m → Bool)
      (P : Finset (Fin n → Fin m)) (Q : Finset (Fin n → Fin m → Bool)),
      T.depthAt k * w ≤ t ∧
      #I ≤ w ∧
      S_dup.Mem t ρ I ∧
      P.Nonempty ∧ P ⊆ Xstar k ∧ (∀ x ∈ P, ∀ i ∈ I, x i = α i) ∧ IsDense τ Iᶜ P ∧
      Q.Nonempty ∧ Q ⊆ Ystar k ∧ (∀ y ∈ Q, ∀ i ∈ I, y i = η i) ∧
        (∀ i ∈ I, η i (α i) = ρ i) ∧ (2 : ℝ) ^ (#Iᶜ * m) ≤ (2 : ℝ) ^ Δ * #Q ∧
      (∀ x ∈ P, ∀ y ∈ Q, T.A k x + T.B k y < T.thresh k)
  have hnotGood : ∀ (idx : ℕ) (hidx : idx < T.size), ¬ Good ⟨idx, hidx⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx hgood
      let k : Fin T.size := ⟨idx, hidx⟩
      obtain ⟨t, I, α, ρ, η, P, Q, ht_ge, hI_le, hmem, hPne, hPX, hPfix, hPdense,
        hQne, hQY, hQfix, hηρ, hQcard, hPQ_T⟩ := hgood
      have hspec := T.step_spec k
      cases hst : T.step k with
      | leaf c hc =>
        rw [hst] at hspec
        have hnf := S_dup.not_falsifies hmem c hc
        simp only [CNF.Falsifies, not_forall, not_and] at hnf
        obtain ⟨l, hl, hnot_fl⟩ := hnf
        by_cases hli : l.1 ∈ I
        · have hρl : ρ l.1 = l.2 := by
            have := hnot_fl hli
            cases h1 : ρ l.1 <;> cases h2 : l.2 <;> simp_all
          obtain ⟨x, hx⟩ := hPne
          obtain ⟨y, hy⟩ := hQne
          have hev : c.eval (ind x y) = true := by
            rw [Clause.eval_eq_true_iff]
            refine ⟨l, hl, ?_⟩
            simp only [ind_apply, hQfix y hy l.1 hli, hPfix x hx l.1 hli, hηρ l.1 hli, hρl]
          have hfal := hspec x y (hPQ_T x hx y hy)
          rw [hev] at hfal; cases hfal
        · have hcard_Ic : (#Iᶜ : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Finset.card_le_univ Iᶜ).trans (by simp)
          have hfull_ok : 16 * (#Iᶜ : ℝ) * ((Δ : ℝ) + 1) ≤ τ := by nlinarith
          obtain ⟨x, hx, y, hy, hxy⟩ := exists_forall_eq_of_isDense (F := Iᶜ) (X := P) (Y := Q)
            (r := τ) (D := Δ) hτ hPne
            (fun x₁ hx₁ x₂ hx₂ i hi => by
              have hiI : i ∈ I := by simpa using hi
              rw [hPfix x₁ hx₁ i hiI, hPfix x₂ hx₂ i hiI])
            hPdense
            (fun y₁ hy₁ y₂ hy₂ i hi => by
              have hiI : i ∈ I := by simpa using hi
              rw [hQfix y₁ hy₁ i hiI, hQfix y₂ hy₂ i hiI])
            hQcard hfull_ok (fun _ _ => l.2)
          have hev : c.eval (ind x y) = true := by
            rw [Clause.eval_eq_true_iff]
            exact ⟨l, hl, by simpa [ind_apply] using hxy l.1 (Finset.mem_compl.mpr hli)⟩
          have hfal := hspec x y (hPQ_T x hx y hy)
          rw [hev] at hfal; cases hfal
      | split u₁ u₂ =>
        rw [hst] at hspec
        obtain ⟨hu₁_lt, hu₂_lt, hcov⟩ := hspec
        have hdk : T.depthAt k = max (T.depthAt u₁) (T.depthAt u₂) + 1 :=
          TriangleDAG.depthAt_eq_of_split hst
        obtain ⟨ymid, hymidQ, hQlo_card, hQhi_card⟩ := exists_median_split Q hQne (T.B u₁)
        let Qlo := Q.filter fun y => T.B u₁ y ≤ T.B u₁ ymid
        let Qhi := Q.filter fun y => T.B u₁ ymid ≤ T.B u₁ y
        let thr : ℝ := T.thresh u₁ - T.B u₁ ymid
        let P₁ := P.filter fun x => T.A u₁ x < thr
        let P₂ := P.filter fun x => thr ≤ T.A u₁ x
        have hP_sum : #P ≤ #P₁ + #P₂ := by
          have hsub : P ⊆ P₁ ∪ P₂ := fun x hx => by
            by_cases h : T.A u₁ x < thr
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, not_lt.mp h⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le P₁ P₂)
        have hsplit_child : ∃ (u : Fin T.size) (P' : Finset (Fin n → Fin m))
            (Q' : Finset (Fin n → Fin m → Bool)),
            u.val < idx ∧ T.depthAt u + 1 ≤ T.depthAt k ∧
            P' ⊆ P ∧ #P ≤ 2 * #P' ∧ Q' ⊆ Q ∧ #Q ≤ 2 * #Q' ∧
            (∀ x ∈ P', ∀ y ∈ Q', T.A u x + T.B u y < T.thresh u) := by
          by_cases hP1 : #P ≤ 2 * #P₁
          · refine ⟨u₁, P₁, Qlo, hu₁_lt, by omega, Finset.filter_subset _ _, hP1,
              Finset.filter_subset _ _, hQlo_card, fun x hx y hy => ?_⟩
            have hx' := (Finset.mem_filter.mp hx).2
            have hy' := (Finset.mem_filter.mp hy).2
            linarith
          · refine ⟨u₂, P₂, Qhi, hu₂_lt, by omega, Finset.filter_subset _ _, by omega,
              Finset.filter_subset _ _, hQhi_card, fun x hx y hy => ?_⟩
            have hxP := (Finset.mem_filter.mp hx).1
            have hx' := (Finset.mem_filter.mp hx).2
            have hyQ := (Finset.mem_filter.mp hy).1
            have hy' := (Finset.mem_filter.mp hy).2
            rcases hcov x y (hPQ_T x hxP y hyQ) with h1 | h2
            · linarith
            · exact h2
        obtain ⟨u, P', Q', hu_lt, hdu_lt, hP'P, hP'card, hQ'Q, hQ'card, hP'Q'⟩ := hsplit_child
        have hP'ne : P'.Nonempty := by
          refine Finset.card_pos.mp ?_
          have := Finset.card_pos.mpr hPne; omega
        have hP'dense : IsDense (τ / 2) Iᶜ P' :=
          hPdense.of_subset hτ.le (by norm_num) hP'P (by exact_mod_cast hP'card)
        have hQ'card_real : (2 : ℝ) ^ (#Iᶜ * m) ≤ (2 : ℝ) ^ (Δ + 1) * #Q' := by
          have h1 : (#Q : ℝ) ≤ 2 * (#Q' : ℝ) := by exact_mod_cast hQ'card
          have h2 : (2 : ℝ) ^ (Δ + 1) = (2 : ℝ) ^ Δ * 2 := pow_succ (2 : ℝ) Δ
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) Δ]
        have hpiece_ext : ∀ x : Fin n → Fin m, x ∈ P' →
            ∃ (Ix : Finset (Fin n)) (αx : Fin n → Fin m) (Px : Finset (Fin n → Fin m))
              (ρx : Fin n → Bool),
              #Ix ≤ w ∧ x ∈ Px ∧ Px ⊆ (Xstar u).filter (fun x' => T.A u x' ≤ T.A u x) ∧
              (∀ x' ∈ Px, ∀ i ∈ Ix, x' i = αx i) ∧ IsDense τ Ixᶜ Px ∧
              (∀ i ∈ I, ρx i = ρ i) ∧ S_dup.Mem (t - #(Ix \ I)) ρx (I ∪ Ix) := by
          intro x hx
          obtain ⟨Ix, αx, Px, hIxw, hxPx, hPxsub, hPxfix, hPxdense⟩ :=
            hAliceCov (u := u) (k := k) hu_lt (hPX (hP'P hx))
          have hcardU : #(I ∪ Ix) ≤ 2 * w + 1 :=
            (Finset.card_union_le I Ix).trans (by omega)
          have hdiff_le : #(Ix \ I) ≤ w := (Finset.card_le_card Finset.sdiff_subset).trans hIxw
          have hsteps : #(Ix \ I) ≤ t := by
            change T.depthAt k * w ≤ t at ht_ge
            have h1 : (T.depthAt u + 1) * w ≤ T.depthAt k * w := Nat.mul_le_mul_right w hdu_lt
            have h2 : T.depthAt u * w + w = (T.depthAt u + 1) * w := by ring
            omega
          obtain ⟨ρx, hρx_mem, hρx_ag⟩ :=
            S_dup.exists_extend_union hmem Ix hcardU hsteps
          exact ⟨Ix, αx, Px, ρx, hIxw, hxPx, hPxsub, hPxfix, hPxdense, hρx_ag, hρx_mem⟩
        let β : (Fin n → Fin m) → Fin n → Bool := fun x =>
          if hx : x ∈ P' then (hpiece_ext x hx).choose_spec.choose_spec.choose_spec.choose
          else fun _ => false
        have hcard_Ic : (#Iᶜ : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ Iᶜ).trans (by simp)
        have hfull_ok : 16 * (#Iᶜ : ℝ) * (((Δ + 1 : ℕ) : ℝ) + 1) ≤ τ / 2 := by
          push_cast; nlinarith
        obtain ⟨x, hxP', y, hyQ', hxy⟩ := exists_forall_eq_of_isDense (F := Iᶜ) (X := P') (Y := Q')
          (r := τ / 2) (D := Δ + 1) (by positivity) hP'ne
          (fun x₁ hx₁ x₂ hx₂ i hi => by
            have hiI : i ∈ I := by simpa using hi
            rw [hPfix x₁ (hP'P hx₁) i hiI, hPfix x₂ (hP'P hx₂) i hiI])
          hP'dense
          (fun y₁ hy₁ y₂ hy₂ i hi => by
            have hiI : i ∈ I := by simpa using hi
            rw [hQfix y₁ (hQ'Q hy₁) i hiI, hQfix y₂ (hQ'Q hy₂) i hiI])
          hQ'card_real hfull_ok β
        let hch := hpiece_ext x hxP'
        let Ix := hch.choose
        let αx := hch.choose_spec.choose
        let Px := hch.choose_spec.choose_spec.choose
        let ρx := hch.choose_spec.choose_spec.choose_spec.choose
        obtain ⟨hIxw, hxPx, hPxsub, hPxfix, hPxdense, hρx_ag, hρx_mem⟩ :=
          hch.choose_spec.choose_spec.choose_spec.choose_spec
        have hβx : β x = ρx := by simp only [β, hxP', ↓reduceDIte, ρx]
        have hy_match : ∀ i ∈ Ix, y i (αx i) = ρx i := by
          intro i hiIx
          have hxi : x i = αx i := hPxfix x hxPx i hiIx
          rw [← hxi]
          by_cases hiI : i ∈ I
          · rw [hQfix y (hQ'Q hyQ') i hiI, hPfix x (hP'P hxP') i hiI, hηρ i hiI,
              (hρx_ag i hiI).symm]
          · rw [hxy i (Finset.mem_compl.mpr hiI), hβx]
        obtain ⟨η_new, Q_new, hQnew_ne, hQnew_Y, hQnew_B, hQnew_fix, hηnew_ρ, hQnew_card⟩ :=
          hBobReset hu_lt (hQY (hQ'Q hyQ')) Ix hIxw αx ρx hy_match
        have htu_final : T.depthAt u * w ≤ t - #(Ix \ I) := by
          change T.depthAt k * w ≤ t at ht_ge
          have hdiff_le : #(Ix \ I) ≤ w := (Finset.card_le_card Finset.sdiff_subset).trans hIxw
          have h1 : (T.depthAt u + 1) * w ≤ T.depthAt k * w := Nat.mul_le_mul_right w hdu_lt
          have h2 : T.depthAt u * w + w = (T.depthAt u + 1) * w := by ring
          omega
        have hmem_u : S_dup.Mem (t - #(Ix \ I)) ρx Ix :=
          S_dup.restrict hρx_mem Finset.subset_union_right
        refine ih u.val hu_lt u.isLt
          ⟨t - #(Ix \ I), Ix, αx, ρx, η_new, Px, Q_new, htu_final, hIxw, hmem_u,
            ⟨x, hxPx⟩, fun x' hx' => (Finset.mem_filter.mp (hPxsub hx')).1, hPxfix, hPxdense,
            hQnew_ne, hQnew_Y, hQnew_fix, hηnew_ρ, hQnew_card, fun x' hx' y' hy' => ?_⟩
        have hAx' : T.A u x' ≤ T.A u x := (Finset.mem_filter.mp (hPxsub hx')).2
        have hBy' : T.B u y' ≤ T.B u y := hQnew_B y' hy'
        have hxyT : T.A u x + T.B u y < T.thresh u := hP'Q' x hxP' y hyQ'
        linarith
  apply hnotGood (T.size - 1) (Nat.sub_lt T.size_pos Nat.one_pos)
  let r := T.root
  have hr_le : r.val ≤ T.size := le_of_lt r.isLt
  have hXr_card : (#Xall : ℝ) ≤ 2 * (#(Xstar r) : ℝ) := by
    have h1 := hXstar_size r.val hr_le
    have h2 : (r.val : ℝ) ≤ (T.size : ℝ) := by exact_mod_cast hr_le
    rw [hXall_card]
    nlinarith
  have hXr_ne : (Xstar r).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (#(Xstar r) : ℝ) := by
      have hm' : (0 : ℝ) < (m : ℝ) ^ n := by positivity
      rw [hXall_card] at hXr_card; linarith
    exact_mod_cast hpos
  have hXr_dense : IsDense τ (∅ : Finset (Fin n))ᶜ (Xstar r) := by
    have h1 : IsDense (m : ℝ) Finset.univ Xall := isDense_univ (by positivity) le_rfl Finset.univ
    have h2 : IsDense ((m : ℝ) / 2) Finset.univ (Xstar r) :=
      h1.of_subset (by positivity) (by norm_num) (Finset.subset_univ _) hXr_card
    intro J _ hJne α
    have h3 := h2 J (Finset.subset_univ J) hJne α
    have hpow : τ ^ #J ≤ ((m : ℝ) / 2) ^ #J := pow_le_pow_left₀ hτ.le (by linarith) #J
    have hnn : (0 : ℝ) ≤ (#((Xstar r).filter fun x => ∀ i ∈ J, x i = α i) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hpow hnn]
  have hYr_card : (2 : ℝ) ^ (#(∅ : Finset (Fin n))ᶜ * m) ≤ (2 : ℝ) ^ Δ * #(Ystar r) := by
    have h1 := hYstar_size r.val hr_le
    have h2 : (r.val : ℝ) ≤ (T.size : ℝ) := by exact_mod_cast hr_le
    have h3 : (2 : ℝ) ^ (n * m) ≤ 2 * (#(Ystar r) : ℝ) := by nlinarith
    have h4 : (2 : ℝ) ≤ (2 : ℝ) ^ Δ := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ Δ :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      simpa using this
    have hcard_c : #(∅ : Finset (Fin n))ᶜ = n := by simp
    rw [hcard_c]
    nlinarith [show (0 : ℝ) ≤ (#(Ystar r) : ℝ) by positivity]
  have hYr_ne : (Ystar r).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (#(Ystar r) : ℝ) := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (#(∅ : Finset (Fin n))ᶜ * m) := by positivity
      have h2 : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
      nlinarith
    exact_mod_cast hpos
  exact ⟨T.depth * w, ∅, fun _ => ⟨0, hm_pos⟩, fun _ => false, fun _ _ => false, Xstar r, Ystar r,
    Nat.le_refl _,
    by simp, S_dup.empty_mem (fun _ => false),
    hXr_ne, subset_rfl, (fun _ _ _ h => by cases h), hXr_dense,
    hYr_ne, subset_rfl, (fun _ _ _ h => by cases h), (fun _ h => by cases h), hYr_card,
    fun x _ y _ => T.root_univ x y⟩

/-- DAG-like query-to-communication lifting theorem for `RectangleDAG`:
specialization of `dagLifting_triangleDAG` via `RectangleDAG.toTriangleDAG`. -/
theorem dagLifting_rectangleDAG {n m w Δ : ℕ} {τ : ℝ} {F : CNF (Fin n)}
    (R : RectangleDAG (n := n) (m := m) F)
    (hFwidth : ∀ c ∈ F, c.width ≠ 2 * w + 1)
    (hτ : 0 < τ) (hτm : 2 * τ ≤ (m : ℝ))
    (hAlice : 4 * (R.size : ℝ) * τ ^ w < (m : ℝ) ^ w)
    (hBob : 4 * (R.size : ℝ) * ((2 * n * m + 1 : ℕ) : ℝ) ^ w ≤ (2 : ℝ) ^ Δ)
    (hFull : 32 * (n : ℝ) * ((Δ : ℝ) + 2) ≤ τ) :
    RefutableInWidthDepth F (2 * w) (R.depth * w) :=
  dagLifting_triangleDAG R.toTriangleDAG hFwidth hτ hτm hAlice hBob hFull

end CslibFrontier.Computability.Communication.Lifting

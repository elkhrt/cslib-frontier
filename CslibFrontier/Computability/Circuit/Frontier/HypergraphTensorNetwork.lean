module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hypergraph Tensor Networks, Bucket Elimination, and Diagonal Gate Reduction

Defines hypergraph tensor networks (`Cslib.Circuits.Frontier.HyperTensorNetwork`) with open indices
`O`, contracted indices `C`, hyperedges `F`, and local tensors `tensor : F → (O → α) → (C → α) → R`
over an arbitrary commutative semiring `R`. Connects closed (`O = Empty`) networks to multigraph
tensor networks (`Cslib.Circuits.Frontier.TensorNetwork`), proves correctness of sequential index
elimination (`HyperTensorNetwork.contractIndex`), proves correctness of eliminating diagonal
2-index and 4-index (2-qubit) gate tensors, and compiles arbitrary quantum circuit amplitudes
`⟨y_out | C | ψ_in⟩` into closed hypergraph tensor networks.

## Main definitions

* `Cslib.Circuits.Frontier.HyperTensorNetwork`: hypergraph tensor network with open and bound
  supports and locality witnesses.
* `Cslib.Circuits.Frontier.HyperTensorNetwork.contraction`: full contraction sum over bound
  assignments (with Boolean domain cardinality `card_contraction_domain_bool`).
* `Cslib.Circuits.Frontier.HyperTensorNetwork.ofFrontierNetwork`: embedding from multigraph
  `TensorNetwork` to closed `HyperTensorNetwork`.
* `Cslib.Circuits.Frontier.HyperTensorNetwork.contractIndex`: sequential bucket elimination of one
  contracted index.
* `Cslib.Circuits.Frontier.HyperTensorNetwork.elimDiagPair`,
  `Cslib.Circuits.Frontier.HyperTensorNetwork.elimDiagTwoQubit`: elimination of diagonal 2-index
  and 4-index gate tensors.
* `Cslib.Circuits.Frontier.productState`, `Cslib.Circuits.Frontier.circuitToHyperTensorNetwork`:
  product states and closed hypergraph tensor network compilation for quantum circuits.

## Main results

* `Cslib.Circuits.Frontier.HyperTensorNetwork.contraction_ofFrontierNetwork`: agrees with
  `TensorNetwork.contraction`.
* `Cslib.Circuits.Frontier.HyperTensorNetwork.contraction_contractIndex`: sequential index
  elimination preserves the network contraction.
* `Cslib.Circuits.Frontier.HyperTensorNetwork.twoGate_diag_mulVec`: diagonal matrix contraction
  reduces a double sum to a single sum.
* `Cslib.Circuits.Frontier.HyperTensorNetwork.contraction_elimDiagPair`,
  `Cslib.Circuits.Frontier.HyperTensorNetwork.contraction_elimDiagTwoQubit`: diagonal tensor
  elimination preserves contraction while strictly reducing the contracted index count.
* `Cslib.Circuits.Frontier.placedGate_eval_apply`: index-contraction semantics of placed gates.
* `Cslib.Circuits.Frontier.contraction_circuitToHyperTensorNetwork`: contracting the compiled
  hypergraph network yields `⟨y_out | C | ψ_in⟩`.
-/

public section

namespace Cslib.Circuits.Frontier

/-! ### Hypergraph tensor networks and bucket elimination -/

/-- A hypergraph tensor network over commutative semiring `R` with index alphabet `α`, open
indices `O`, contracted indices `C`, and hyperedges `F`. Each hyperedge `f` depends only on the
index values on `openSupp f` and `boundSupp f`. -/
@[ext]
structure HyperTensorNetwork (R α O C F : Type*) where
  /-- Open indices incident to each hyperedge `f`. -/
  openSupp : F → Set O
  /-- Contracted (bound) indices incident to each hyperedge `f`. -/
  boundSupp : F → Set C
  /-- Tensor value at hyperedge `f` given open assignment `x : O → α` and bound `y : C → α`. -/
  tensor : (f : F) → (O → α) → (C → α) → R
  /-- Locality: `tensor f x y` depends only on `x` on `openSupp f` and `y` on `boundSupp f`. -/
  tensor_congr : ∀ f x₁ x₂ y₁ y₂,
    (∀ i ∈ openSupp f, x₁ i = x₂ i) →
    (∀ j ∈ boundSupp f, y₁ j = y₂ j) →
    tensor f x₁ y₁ = tensor f x₂ y₂

namespace HyperTensorNetwork

section Contraction

variable {R α O C F : Type*}

/-- Hypergraph tensor network contraction `∑_{y : C → α} ∏_{f ∈ F} tensor f x y`. -/
def contraction [CommSemiring R] [Fintype α] [Fintype C] [Fintype F] [DecidableEq C]
    (N : HyperTensorNetwork R α O C F) (x : O → α) : R :=
  ∑ y : C → α, ∏ f : F, N.tensor f x y

/-- For Boolean indices (`α = Bool`), the contraction domain has size `2 ^ |C|`. -/
theorem card_contraction_domain_bool [Fintype C] [DecidableEq C] :
    Fintype.card (C → Bool) = 2 ^ Fintype.card C := by
  simp

/-- Dual conversion from `Cslib.Circuits.Frontier.TensorNetwork R α V E` to a closed
(`O = Empty`) `HyperTensorNetwork`. -/
def ofFrontierNetwork {R α V E : Type*} (N : TensorNetwork R α V E) :
    HyperTensorNetwork R α Empty E V where
  openSupp _ := ∅
  boundSupp v := {e | N.src e = v ∨ N.tgt e = v}
  tensor v _ y := N.tensor v y
  tensor_congr v _ _ y₁ y₂ _ hy := N.tensor_congr v y₁ y₂ hy

/-- Contraction of `ofFrontierNetwork N` equals `TensorNetwork.contraction N`. -/
theorem contraction_ofFrontierNetwork {R α V E : Type*} [CommSemiring R] [Fintype α]
    [Fintype V] [Fintype E] [DecidableEq E]
    (N : TensorNetwork R α V E) :
    (ofFrontierNetwork N).contraction Empty.elim = N.contraction := by
  rw [contraction, ofFrontierNetwork]
  rfl

/-- Extend a partial assignment `y : {j : C // j ≠ j₀} → α` by setting `j₀` to `a`. -/
def insertIdx {α C : Type*} [DecidableEq C] (j₀ : C) (a : α)
    (y : {j : C // j ≠ j₀} → α) (j : C) : α :=
  if h : j = j₀ then a else y ⟨j, h⟩

theorem insertIdx_self {α C : Type*} [DecidableEq C] (j₀ : C) (a : α)
    (y : {j : C // j ≠ j₀} → α) : insertIdx j₀ a y j₀ = a := by
  simp [insertIdx]

theorem insertIdx_ne {α C : Type*} [DecidableEq C] {j₀ j : C} (hj : j ≠ j₀) (a : α)
    (y : {j : C // j ≠ j₀} → α) : insertIdx j₀ a y j = y ⟨j, hj⟩ := by
  simp [insertIdx, hj]

/-- Equivalence splitting `C → α` into `α × ({j : C // j ≠ j₀} → α)`. -/
def splitIdxEquiv {α C : Type*} [DecidableEq C] (j₀ : C) :
    (C → α) ≃ α × ({j : C // j ≠ j₀} → α) where
  toFun y := (y j₀, fun j => y j.1)
  invFun p := insertIdx j₀ p.1 p.2
  left_inv y := by
    funext j
    by_cases hj : j = j₀
    · subst hj; simp [insertIdx_self]
    · simp [insertIdx_ne hj]
  right_inv p := by
    ext
    · simp [insertIdx_self]
    · rename_i j; simp [insertIdx_ne j.2]

/-- Sequential index elimination (bucket elimination): sums over contracted index `j₀ : C` the
product of hyperedges incident to `j₀`, replacing them by one new hyperedge. -/
noncomputable def contractIndex [CommSemiring R] [Fintype α] [Fintype F]
    [DecidableEq C] [Nonempty α] (N : HyperTensorNetwork R α O C F) (j₀ : C)
    [DecidablePred (fun f : F => j₀ ∈ N.boundSupp f)] :
    HyperTensorNetwork R α O {j : C // j ≠ j₀} ({f : F // j₀ ∉ N.boundSupp f} ⊕ Unit) where
  openSupp
    | .inl f => N.openSupp f.1
    | .inr () => ⋃ f ∈ {f : F | j₀ ∈ N.boundSupp f}, N.openSupp f
  boundSupp
    | .inl f => {j | j.1 ∈ N.boundSupp f.1}
    | .inr () => {j | ∃ f : F, j₀ ∈ N.boundSupp f ∧ j.1 ∈ N.boundSupp f}
  tensor
    | .inl f, x, y => N.tensor f.1 x (insertIdx j₀ (Classical.arbitrary α) y)
    | .inr (), x, y =>
      ∑ a : α, ∏ f : {f : F // j₀ ∈ N.boundSupp f}, N.tensor f.1 x (insertIdx j₀ a y)
  tensor_congr := by
    rintro (f | ⟨⟩) x₁ x₂ y₁ y₂ hx hy
    · refine N.tensor_congr f.1 x₁ x₂ _ _ hx fun j hj => ?_
      have hne : j ≠ j₀ := fun h => f.2 (h ▸ hj)
      rw [insertIdx_ne hne, insertIdx_ne hne]
      exact hy ⟨j, hne⟩ hj
    · refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun f _ => ?_
      refine N.tensor_congr f.1 x₁ x₂ _ _ (fun i hi => hx i ?_) (fun j hj => ?_)
      · exact Set.mem_iUnion₂.mpr ⟨f.1, f.2, hi⟩
      · by_cases hjj : j = j₀
        · subst hjj; simp [insertIdx_self]
        · rw [insertIdx_ne hjj, insertIdx_ne hjj]
          exact hy ⟨j, hjj⟩ ⟨f.1, f.2, hj⟩

/-- Bucket elimination preserves tensor network contraction identically. -/
theorem contraction_contractIndex [CommSemiring R] [Fintype α] [Fintype C] [Fintype F]
    [DecidableEq C] [Nonempty α] (N : HyperTensorNetwork R α O C F) (j₀ : C)
    [DecidablePred (fun f : F => j₀ ∈ N.boundSupp f)] (x : O → α) :
    (N.contractIndex j₀).contraction x = N.contraction x := by
  dsimp [contraction, contractIndex]
  rw [← (splitIdxEquiv (α := α) j₀).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [splitIdxEquiv, Equiv.coe_fn_symm_mk]
  have hsplit (a : α) :
      (∏ f : F, N.tensor f x (insertIdx j₀ a y)) =
        (∏ f : {f : F // j₀ ∉ N.boundSupp f},
            N.tensor f.1 x (insertIdx j₀ (Classical.arbitrary α) y)) *
          (∏ f : {f : F // j₀ ∈ N.boundSupp f}, N.tensor f.1 x (insertIdx j₀ a y)) := by
    let e : F ≃ {f : F // j₀ ∉ N.boundSupp f} ⊕ {f : F // j₀ ∈ N.boundSupp f} :=
      ⟨fun f => if h : j₀ ∈ N.boundSupp f then .inr ⟨f, h⟩ else .inl ⟨f, h⟩,
       Sum.elim Subtype.val Subtype.val,
       fun f => by by_cases hf : j₀ ∈ N.boundSupp f <;> simp [hf],
       by rintro (⟨f, hf⟩ | ⟨f, hf⟩) <;> simp [hf]⟩
    rw [Fintype.prod_equiv e (fun f => N.tensor f x (insertIdx j₀ a y))
      (Sum.elim
        (fun f : {f : F // j₀ ∉ N.boundSupp f} => N.tensor f.1 x (insertIdx j₀ a y))
        (fun f : {f : F // j₀ ∈ N.boundSupp f} => N.tensor f.1 x (insertIdx j₀ a y)))
      (by rintro f; by_cases hf : j₀ ∈ N.boundSupp f <;> simp [e, hf]),
      Fintype.prod_sum_type]
    congr 1
    refine Finset.prod_congr rfl fun f _ => ?_
    refine N.tensor_congr f.1 x x _ _ (fun _ _ => rfl) fun j hj => ?_
    have hne : j ≠ j₀ := fun h => f.2 (h ▸ hj)
    simp [insertIdx_ne hne]
  simp_rw [hsplit, ← Finset.mul_sum, Fintype.prod_sum_type, Fintype.prod_unique]

end Contraction

/-! ### Diagonal gate tensor elimination -/

section Diagonal

open Matrix

variable {R α O C F : Type*}

/-- Multiplying a diagonal matrix `D = diag d` between `U` and `ψ` eliminates one summation
index: `∑_{j,k} U_{ij} D_{jk} ψ_k = ∑_j U_{ij} d_j ψ_j`. -/
theorem twoGate_diag_mulVec {ι κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (U : Matrix κ ι R) (d : ι → R) (ψ : ι → R) (i : κ) :
    (U *ᵥ (Matrix.diagonal d *ᵥ ψ)) i =
      ∑ j : ι, ∑ k : ι, U i j * (if j = k then d j else 0) * ψ k ∧
    ∑ j : ι, ∑ k : ι, U i j * (if j = k then d j else 0) * ψ k =
      ∑ j : ι, U i j * d j * ψ j := by
  have hmid : (U *ᵥ (Matrix.diagonal d *ᵥ ψ)) i =
      ∑ j : ι, ∑ k : ι, U i j * (if j = k then d j else 0) * ψ k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Finset.mul_sum, mul_assoc]
  have hfin : (∑ j : ι, ∑ k : ι, U i j * (if j = k then d j else 0) * ψ k) =
      ∑ j : ι, U i j * d j * ψ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact ⟨hmid, hfin⟩

/-- Any assignment where the two indices of a diagonal 2-index tensor differ yields zero
weight. -/
theorem pathWeight_eq_zero_of_diag_ne [CommSemiring R] [Fintype F]
    [DecidableEq α] (N : HyperTensorNetwork R α O C F) (f₀ : F) (l m : C) (d : α → R)
    (hdiag : ∀ x y, N.tensor f₀ x y = if y l = y m then d (y l) else 0)
    (x : O → α) {y : C → α} (hne : y l ≠ y m) :
    (∏ f : F, N.tensor f x y) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ f₀) ?_
  rw [hdiag]
  split_ifs with h
  · exact absurd h hne
  · rfl

/-- Substitute index `m` by `l` on `{j : C // j ≠ m} → α`. -/
def substIdx [DecidableEq C] (l m : C) (hlm : l ≠ m)
    (y : {j : C // j ≠ m} → α) (j : C) : α :=
  if h : j = m then y ⟨l, hlm⟩ else y ⟨j, h⟩

theorem substIdx_self [DecidableEq C] {l m : C} (hlm : l ≠ m)
    (y : {j : C // j ≠ m} → α) : substIdx l m hlm y m = y ⟨l, hlm⟩ := by
  simp [substIdx]

theorem substIdx_ne [DecidableEq C] {l m j : C} (hlm : l ≠ m) (hj : j ≠ m)
    (y : {j : C // j ≠ m} → α) : substIdx l m hlm y j = y ⟨j, hj⟩ := by
  simp [substIdx, hj]

/-- Eliminate a diagonal 2-index tensor `W_{lm} = d(y_l) δ_{lm}` by merging index `m` into `l`
and replacing `f₀` by the 1-index tensor `d(y_l)`. -/
def elimDiagPair [DecidableEq C] [DecidableEq F]
    (N : HyperTensorNetwork R α O C F) (f₀ : F) (l m : C) (hlm : l ≠ m) (d : α → R) :
    HyperTensorNetwork R α O {j : C // j ≠ m} F where
  openSupp f := if f = f₀ then ∅ else N.openSupp f
  boundSupp f :=
    if f = f₀ then {⟨l, hlm⟩}
    else {j | j.1 ∈ N.boundSupp f ∨ (j.1 = l ∧ m ∈ N.boundSupp f)}
  tensor f x y :=
    if f = f₀ then d (y ⟨l, hlm⟩)
    else N.tensor f x (substIdx l m hlm y)
  tensor_congr f x₁ x₂ y₁ y₂ hx hy := by
    by_cases hf : f = f₀
    · subst hf
      simp only [↓reduceIte]
      rw [hy ⟨l, hlm⟩ (by simp)]
    · simp only [hf, ↓reduceIte]
      refine N.tensor_congr f x₁ x₂ _ _ (fun i hi => hx i (by simp [hf, hi])) fun j hj => ?_
      by_cases hjm : j = m
      · subst hjm
        rw [substIdx_self hlm, substIdx_self hlm]
        exact hy ⟨l, hlm⟩ (by simp [hf, hj])
      · rw [substIdx_ne hlm hjm, substIdx_ne hlm hjm]
        exact hy ⟨j, hjm⟩ (by simp [hf, hj])

theorem card_elimDiagPair [Fintype C] [DecidableEq C] (m : C) :
    Fintype.card {j : C // j ≠ m} + 1 = Fintype.card C := by
  classical
  have h : Fintype.card {j : C // j ≠ m} = Fintype.card C - 1 := by
    rw [Fintype.card_subtype_compl (fun j : C => j = m), Fintype.card_subtype_eq]
  have hle : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨m⟩
  omega

/-- Eliminating a diagonal 2-index tensor preserves contraction. -/
theorem contraction_elimDiagPair [CommSemiring R] [Fintype α] [Fintype C]
    [Fintype F] [DecidableEq α] [DecidableEq C] [DecidableEq F]
    (N : HyperTensorNetwork R α O C F) (f₀ : F) (l m : C) (hlm : l ≠ m) (d : α → R)
    (hdiag : ∀ x y, N.tensor f₀ x y = if y l = y m then d (y l) else 0) (x : O → α) :
    (N.elimDiagPair f₀ l m hlm d).contraction x = N.contraction x := by
  classical
  dsimp [contraction, elimDiagPair]
  have hsplit :
      (∑ y : C → α, ∏ f : F, N.tensor f x y) =
        ∑ y : C → α, if y l = y m then ∏ f : F, N.tensor f x y else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with heq
    · rfl
    · exact pathWeight_eq_zero_of_diag_ne N f₀ l m d hdiag x heq
  let e : ({j : C // j ≠ m} → α) ≃ {y : C → α // y l = y m} :=
    ⟨fun y => ⟨substIdx l m hlm y, by simp [substIdx_ne hlm hlm, substIdx_self hlm]⟩,
     fun y j => y.1 j.1,
     fun y => by funext ⟨j, hj⟩; simp [substIdx_ne hlm hj],
     fun y => Subtype.ext (by
       funext j
       by_cases hj : j = m
       · subst hj; simp [substIdx_self hlm, y.2]
       · simp [substIdx_ne hlm hj])⟩
  rw [hsplit, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
    show (Finset.univ : Finset (C → α)).subtype (fun y => y l = y m) = Finset.univ by ext; simp]
  exact Fintype.sum_equiv e
    (fun y : {j : C // j ≠ m} → α =>
      ∏ f : F, if f = f₀ then d (y ⟨l, hlm⟩) else N.tensor f x (substIdx l m hlm y))
    (fun y : {y : C → α // y l = y m} => ∏ f : F, N.tensor f x y.1)
    fun y => by
      have hprod : (∏ f : F, N.tensor f x (substIdx l m hlm y)) =
          ∏ f : F, if f = f₀ then d (y ⟨l, hlm⟩) else N.tensor f x (substIdx l m hlm y) := by
        refine Finset.prod_congr rfl fun f _ => ?_
        by_cases hf : f = f₀
        · subst hf
          rw [hdiag, substIdx_ne hlm hlm, substIdx_self hlm]
          simp
        · simp [hf]
      exact hprod.symm

/-- Eliminate a diagonal 4-index (2-qubit) gate tensor `W(i₀, i₁, j₀, j₁) = δ_{i₀ j₀} δ_{i₁ j₁}
M(i₀, i₁)` by merging `(j₀, j₁) ↦ (i₀, i₁)` and replacing `f₀` by the 2-index tensor `M`. -/
def elimDiagTwoQubit [DecidableEq C] [DecidableEq F]
    (N : HyperTensorNetwork R α O C F) (f₀ : F) (i₀ i₁ j₀ j₁ : C)
    (hi₀j₀ : i₀ ≠ j₀) (hi₀j₁ : i₀ ≠ j₁) (hi₁j₀ : i₁ ≠ j₀) (hi₁j₁ : i₁ ≠ j₁)
    (hj₀j₁ : j₀ ≠ j₁) (M : α → α → R) :
    HyperTensorNetwork R α O {k : C // k ≠ j₀ ∧ k ≠ j₁} F where
  openSupp f := if f = f₀ then ∅ else N.openSupp f
  boundSupp f :=
    if f = f₀ then {⟨i₀, hi₀j₀, hi₀j₁⟩, ⟨i₁, hi₁j₀, hi₁j₁⟩}
    else {k | k.1 ∈ N.boundSupp f ∨
      (k.1 = i₀ ∧ j₀ ∈ N.boundSupp f) ∨ (k.1 = i₁ ∧ j₁ ∈ N.boundSupp f)}
  tensor f x y :=
    if f = f₀ then M (y ⟨i₀, hi₀j₀, hi₀j₁⟩) (y ⟨i₁, hi₁j₀, hi₁j₁⟩)
    else N.tensor f x fun k =>
      if h0 : k = j₀ then y ⟨i₀, hi₀j₀, hi₀j₁⟩
      else if h1 : k = j₁ then y ⟨i₁, hi₁j₀, hi₁j₁⟩
      else y ⟨k, h0, h1⟩
  tensor_congr f x₁ x₂ y₁ y₂ hx hy := by
    by_cases hf : f = f₀
    · subst hf
      simp only [↓reduceIte]
      rw [hy ⟨i₀, hi₀j₀, hi₀j₁⟩ (by simp), hy ⟨i₁, hi₁j₀, hi₁j₁⟩ (by simp)]
    · simp only [hf, ↓reduceIte]
      refine N.tensor_congr f x₁ x₂ _ _ (fun i hi => hx i (by simp [hf, hi])) fun k hk => ?_
      by_cases hk0 : k = j₀
      · subst hk0
        simp only [↓reduceDIte]
        exact hy ⟨i₀, hi₀j₀, hi₀j₁⟩ (by simp [hf, hk])
      · by_cases hk1 : k = j₁
        · subst hk1
          simp only [hj₀j₁.symm, ↓reduceDIte]
          exact hy ⟨i₁, hi₁j₀, hi₁j₁⟩ (by simp [hf, hk])
        · simp only [hk0, hk1, ↓reduceDIte]
          exact hy ⟨k, hk0, hk1⟩ (by simp [hf, hk])

theorem card_elimDiagTwoQubit [Fintype C] [DecidableEq C] {j₀ j₁ : C} (hj : j₀ ≠ j₁) :
    Fintype.card {k : C // k ≠ j₀ ∧ k ≠ j₁} + 2 = Fintype.card C := by
  classical
  let e : {k : C // k ≠ j₀ ∧ k ≠ j₁} ⊕ Bool ≃ C :=
    ⟨fun s => match s with
       | .inl k => k.1
       | .inr false => j₀
       | .inr true => j₁,
     fun c => if h0 : c = j₀ then .inr false
       else if h1 : c = j₁ then .inr true
       else .inl ⟨c, h0, h1⟩,
     by
       rintro (k | ⟨_ | _⟩)
       · simp [k.2.1, k.2.2]
       · simp
       · simp [hj.symm],
     fun c => by
       by_cases h0 : c = j₀
       · subst h0; simp
       · by_cases h1 : c = j₁
         · subst h1; simp [h0]
         · simp [h0, h1]⟩
  have hc := Fintype.card_congr e
  simpa [Fintype.card_sum, Fintype.card_bool] using hc

/-- Eliminating a diagonal 4-index gate tensor preserves contraction. -/
theorem contraction_elimDiagTwoQubit [CommSemiring R] [Fintype α] [Fintype C]
    [Fintype F] [DecidableEq α] [DecidableEq C] [DecidableEq F]
    (N : HyperTensorNetwork R α O C F) (f₀ : F) (i₀ i₁ j₀ j₁ : C)
    (hi₀j₀ : i₀ ≠ j₀) (hi₀j₁ : i₀ ≠ j₁) (hi₁j₀ : i₁ ≠ j₀) (hi₁j₁ : i₁ ≠ j₁)
    (hj₀j₁ : j₀ ≠ j₁) (M : α → α → R)
    (hdiag : ∀ x y, N.tensor f₀ x y =
      if y i₀ = y j₀ ∧ y i₁ = y j₁ then M (y i₀) (y i₁) else 0) (x : O → α) :
    (N.elimDiagTwoQubit f₀ i₀ i₁ j₀ j₁ hi₀j₀ hi₀j₁ hi₁j₀ hi₁j₁ hj₀j₁ M).contraction x =
      N.contraction x := by
  classical
  dsimp [contraction, elimDiagTwoQubit]
  have hsplit :
      (∑ y : C → α, ∏ f : F, N.tensor f x y) =
        ∑ y : C → α, if y i₀ = y j₀ ∧ y i₁ = y j₁ then ∏ f : F, N.tensor f x y else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with heq
    · rfl
    · have h0 : N.tensor f₀ x y = 0 := by rw [hdiag]; simp [heq]
      exact Finset.prod_eq_zero (f := fun f => N.tensor f x y) (Finset.mem_univ f₀) h0
  let merge (y : {k : C // k ≠ j₀ ∧ k ≠ j₁} → α) (k : C) : α :=
    if h0 : k = j₀ then y ⟨i₀, hi₀j₀, hi₀j₁⟩
    else if h1 : k = j₁ then y ⟨i₁, hi₁j₀, hi₁j₁⟩
    else y ⟨k, h0, h1⟩
  let e : ({k : C // k ≠ j₀ ∧ k ≠ j₁} → α) ≃ {y : C → α // y i₀ = y j₀ ∧ y i₁ = y j₁} :=
    ⟨fun y => ⟨merge y, by
        simp [merge, hi₀j₀, hi₀j₁, hi₁j₀, hi₁j₁, hj₀j₁.symm]⟩,
     fun y k => y.1 k.1,
     fun y => by
       funext ⟨k, hk0, hk1⟩
       simp [merge, hk0, hk1],
     fun y => Subtype.ext (by
       funext k
       by_cases hk0 : k = j₀
       · subst hk0; simp [merge, y.2.1]
       · by_cases hk1 : k = j₁
         · subst hk1; simp [merge, hj₀j₁.symm, y.2.2]
         · simp [merge, hk0, hk1])⟩
  rw [hsplit, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
    show (Finset.univ : Finset (C → α)).subtype (fun y => y i₀ = y j₀ ∧ y i₁ = y j₁) =
      Finset.univ by ext; simp]
  exact Fintype.sum_equiv e
    (fun y : {k : C // k ≠ j₀ ∧ k ≠ j₁} → α =>
      ∏ f : F, if f = f₀ then M (y ⟨i₀, hi₀j₀, hi₀j₁⟩) (y ⟨i₁, hi₁j₀, hi₁j₁⟩)
      else N.tensor f x (merge y))
    (fun y : {y : C → α // y i₀ = y j₀ ∧ y i₁ = y j₁} => ∏ f : F, N.tensor f x y.1)
    fun y => by
      have hprod : (∏ f : F, N.tensor f x (merge y)) =
          ∏ f : F, if f = f₀ then M (y ⟨i₀, hi₀j₀, hi₀j₁⟩) (y ⟨i₁, hi₁j₀, hi₁j₁⟩)
          else N.tensor f x (merge y) := by
        refine Finset.prod_congr rfl fun f _ => ?_
        by_cases hf : f = f₀
        · subst hf
          have hm : merge y i₀ = merge y j₀ ∧ merge y i₁ = merge y j₁ :=
            ⟨by simp [merge, hi₀j₀, hi₀j₁],
              by simp [merge, hi₁j₀, hi₁j₁, hj₀j₁.symm]⟩
          rw [hdiag]
          simp only [eq_true hm, ↓reduceIte]
          simp [merge, hi₀j₀, hi₀j₁, hi₁j₀, hi₁j₁]
        · simp [hf]
      exact hprod.symm

end Diagonal

end HyperTensorNetwork

/-! ### Quantum circuit compilation into hypergraph tensor networks -/

open Matrix Cslib.Quantum

/-- Product state `⨂_k ψ_k` on `n` qubits formed from single-qubit amplitude pairs. -/
noncomputable def productState {n : ℕ} (ψ : Fin n → Bool → ℂ) : Qubits n :=
  WithLp.toLp 2 fun x => ∏ k : Fin n, ψ k (x k)

theorem productState_apply {n : ℕ} (ψ : Fin n → Bool → ℂ) (x : Fin n → Bool) :
    (productState ψ).ofLp x = ∏ k : Fin n, ψ k (x k) := by
  rw [productState, WithLp.ofLp_toLp]

/-- Tensor contraction semantics of an arbitrary placed `k`-qubit gate on a quantum state. -/
theorem placedGate_eval_apply {n : ℕ} (g : PlacedGate n) (ψ : Qubits n) (y : Fin n → Bool) :
    (g.eval ψ).ofLp y =
      ∑ b : Fin g.arity → Bool,
        (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) (y ∘ g.wires) b *
          ψ.ofLp (glue g.wires b y) := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, PlacedGate.matrix_apply]
  have hsum : (∑ x : Fin n → Bool,
      (if ∀ j, (¬∃ i, g.wires i = j) → y j = x j then
        (g.gate : Matrix _ _ ℂ) (y ∘ g.wires) (x ∘ g.wires) else 0) * ψ.ofLp x) =
      ∑ x : Fin n → Bool,
        if AgreeOff g.wires x y then
          (g.gate : Matrix _ _ ℂ) (y ∘ g.wires) (x ∘ g.wires) * ψ.ofLp x
        else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : (∀ j, (¬∃ i, g.wires i = j) → y j = x j) ↔ AgreeOff g.wires x y := by
      constructor
      · intro h j hj; exact (h j (by rintro ⟨i, rfl⟩; exact hj i rfl)).symm
      · intro h j hj; exact (h j (fun i hi => hj ⟨i, hi⟩)).symm
    by_cases h1 : ∀ j, (¬∃ i, g.wires i = j) → y j = x j
    · have h2 := hiff.mp h1
      simp only [eq_true h1, eq_true h2, ↓reduceIte]
    · have h2 : ¬AgreeOff g.wires x y := fun h => h1 (hiff.mpr h)
      simp only [eq_false h1, eq_false h2, ↓reduceIte, zero_mul]
  rw [hsum, sum_agreeOff g.wires y fun x =>
    (g.gate : Matrix _ _ ℂ) (y ∘ g.wires) (x ∘ g.wires) * ψ.ofLp x]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [glue_comp]

/-- Node labels for the closed tensor network representing `⟨y_out | C | ψ_in⟩`:
`.inl false` is the input state tensor `ψ_in`, `.inl true` is the output projection `⟨y_out |`,
and `.inr k` is gate `k` of the circuit. -/
abbrev CircuitNode (m : ℕ) := Bool ⊕ Fin m

/-- Closed hypergraph tensor network computing the amplitude `⟨y_out | C | ψ_in⟩` of a circuit
`C : Circuit n` on `n` qubits, with contracted layer-wire indices `(k, q) : Fin (C.length + 1) ×
Fin n`. -/
noncomputable def circuitToHyperTensorNetwork {n : ℕ} (C : Circuit n) (ψ_in : Qubits n)
    (y_out : Fin n → Bool) :
    HyperTensorNetwork ℂ Bool Empty (Fin (C.length + 1) × Fin n) (CircuitNode C.length) where
  openSupp _ := ∅
  boundSupp
    | .inl false => {p | p.1 = 0}
    | .inl true => {p | p.1 = Fin.last C.length}
    | .inr k => {p | p.1 = k.castSucc ∨ p.1 = k.succ}
  tensor
    | .inl false, _, y => ψ_in.ofLp fun q => y (0, q)
    | .inl true, _, y => if (fun q => y (Fin.last C.length, q)) = y_out then 1 else 0
    | .inr k, _, y =>
      ((C[k].matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (fun q => y (k.succ, q)) (fun q => y (k.castSucc, q)))
  tensor_congr := by
    rintro (b | k) x₁ x₂ y₁ y₂ _ hy
    · cases b
      · have h0 : (fun q => y₁ (0, q)) = fun q => y₂ (0, q) :=
          funext fun q => hy (0, q) rfl
        simp [h0]
      · have hL : (fun q => y₁ (Fin.last C.length, q)) = fun q => y₂ (Fin.last C.length, q) :=
          funext fun q => hy (Fin.last C.length, q) rfl
        simp [hL]
    · have h1 : (fun q => y₁ (k.succ, q)) = fun q => y₂ (k.succ, q) :=
        funext fun q => hy (k.succ, q) (Or.inr rfl)
      have h0 : (fun q => y₁ (k.castSucc, q)) = fun q => y₂ (k.castSucc, q) :=
        funext fun q => hy (k.castSucc, q) (Or.inl rfl)
      simp [h1, h0]

/-- Contracting `circuitToHyperTensorNetwork C ψ_in y_out` equals the circuit output amplitude
`(Circuit.eval C ψ_in).ofLp y_out`. -/
theorem contraction_circuitToHyperTensorNetwork {n : ℕ} (C : Circuit n) (ψ_in : Qubits n)
    (y_out : Fin n → Bool) :
    (circuitToHyperTensorNetwork C ψ_in y_out).contraction Empty.elim =
      (Circuit.eval C ψ_in).ofLp y_out := by
  induction C generalizing ψ_in with
  | nil =>
    dsimp only [HyperTensorNetwork.contraction]
    let e : (Fin (List.length ([] : Circuit n) + 1) × Fin n → Bool) ≃ (Fin n → Bool) :=
      ⟨fun y q => y (0, q), fun b p => b p.2,
        fun y => by funext ⟨k, q⟩; fin_cases k; rfl, fun b => rfl⟩
    have : IsEmpty (Fin ([] : Circuit n).length) := by
      simp only [List.length_nil]
      infer_instance
    have hsum :
        (∑ y : Fin (([] : Circuit n).length + 1) × Fin n → Bool,
          ∏ f : CircuitNode ([] : Circuit n).length,
            (circuitToHyperTensorNetwork ([] : Circuit n) ψ_in y_out).tensor f Empty.elim y) =
        ∑ b : Fin n → Bool, (if b = y_out then (1 : ℂ) else 0) * ψ_in.ofLp b := by
      refine Fintype.sum_equiv e _ _ fun y => ?_
      dsimp only [circuitToHyperTensorNetwork, CircuitNode]
      rw [Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_empty, mul_one]
      rfl
    have hbase : (∑ b : Fin n → Bool,
        (if b = y_out then (1 : ℂ) else 0) * ψ_in.ofLp b) = ψ_in.ofLp y_out := by
      simp
    have heval : Circuit.eval ([] : Circuit n) ψ_in = ψ_in := by
      simp [Circuit.eval, Circuit.matrix_nil]
    calc
      (∑ y : Fin (([] : Circuit n).length + 1) × Fin n → Bool,
          ∏ f : CircuitNode ([] : Circuit n).length,
            (circuitToHyperTensorNetwork ([] : Circuit n) ψ_in y_out).tensor f Empty.elim y)
        = ∑ b : Fin n → Bool, (if b = y_out then (1 : ℂ) else 0) * ψ_in.ofLp b := hsum
      _ = (Circuit.eval ([] : Circuit n) ψ_in).ofLp y_out := by rw [hbase, heval]
  | cons g C ih =>
    have hih := ih (g.eval ψ_in)
    dsimp only [HyperTensorNetwork.contraction]
    let e : (Fin ((g :: C).length + 1) × Fin n → Bool) ≃
        (Fin n → Bool) × (Fin (C.length + 1) × Fin n → Bool) :=
      ⟨fun y => (fun q => y (0, q), fun p => y (p.1.succ, p.2)),
       fun p ⟨k, q⟩ => Fin.cases p.1 (fun k' => fun q' => p.2 (k', q')) k q,
       fun y => by
         funext ⟨k, q⟩
         refine Fin.cases ?_ ?_ k
         · rfl
         · intro k'; rfl,
       fun p => by
         ext q
         · rfl
         · rfl⟩
    have hsum : (∑ y : Fin ((g :: C).length + 1) × Fin n → Bool,
          ∏ f : CircuitNode (g :: C).length,
            (circuitToHyperTensorNetwork (g :: C) ψ_in y_out).tensor f Empty.elim y) =
        ∑ p : (Fin n → Bool) × (Fin (C.length + 1) × Fin n → Bool),
          (if (fun q => p.2 (Fin.last C.length, q)) = y_out then (1 : ℂ) else 0) *
            (ψ_in.ofLp p.1 * ((g.matrix : Matrix _ _ ℂ) (fun q => p.2 (0, q)) p.1) *
              ∏ k : Fin C.length, ((C[k].matrix : Matrix _ _ ℂ)
                (fun q => p.2 (k.succ, q)) (fun q => p.2 (k.castSucc, q)))) := by
      refine Fintype.sum_equiv e _ _ fun y => ?_
      dsimp only [circuitToHyperTensorNetwork, CircuitNode]
      rw [Fintype.prod_sum_type, Fintype.prod_bool]
      have hfin : (∏ k : Fin (g :: C).length,
            ((g :: C)[k].matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
              (fun q => y (k.succ, q)) (fun q => y (k.castSucc, q))) =
          ((g.matrix : Matrix _ _ ℂ) (fun q => y (1, q)) (fun q => y (0, q))) *
            ∏ k : Fin C.length, ((C[k].matrix : Matrix _ _ ℂ)
              (fun q => y (k.succ.succ, q)) (fun q => y (k.castSucc.succ, q))) := by
        let equivFin : Fin (g :: C).length ≃ Fin (C.length + 1) := finCongr List.length_cons
        have hpe := Fintype.prod_equiv equivFin
          (fun k : Fin (g :: C).length =>
            ((g :: C)[k].matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
              (fun q => y (k.succ, q)) (fun q => y (k.castSucc, q)))
          (fun k : Fin (C.length + 1) =>
            (((g :: C)[k.1]'(by simp [k.2])).matrix : Matrix _ _ ℂ)
              (fun q => y (⟨k.1 + 1, by simp only [List.length_cons]; omega⟩, q))
              (fun q => y (⟨k.1, by simp only [List.length_cons]; omega⟩, q)))
          (fun k => rfl)
        rw [hpe, Fin.prod_univ_succ]
        rfl
      have hlast : (Fin.last (g :: C).length : Fin ((g :: C).length + 1)) =
          Fin.succ (Fin.last C.length) := Fin.ext rfl
      rw [hfin, hlast]
      dsimp [e]
      ring
    rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : (∑ zT : Fin (C.length + 1) × Fin n → Bool, ∑ z0 : Fin n → Bool,
        (if (fun q => zT (Fin.last C.length, q)) = y_out then (1 : ℂ) else 0) *
          (ψ_in.ofLp z0 * ((g.matrix : Matrix _ _ ℂ) (fun q => zT (0, q)) z0) *
            ∏ k : Fin C.length, ((C[k].matrix : Matrix _ _ ℂ)
              (fun q => zT (k.succ, q)) (fun q => zT (k.castSucc, q))))) =
        (circuitToHyperTensorNetwork C (g.eval ψ_in) y_out).contraction Empty.elim := by
      dsimp only [HyperTensorNetwork.contraction, circuitToHyperTensorNetwork]
      refine Finset.sum_congr rfl fun zT _ => ?_
      have hfactor : (∑ z0 : Fin n → Bool,
          (if (fun q => zT (Fin.last C.length, q)) = y_out then (1 : ℂ) else 0) *
            (ψ_in.ofLp z0 * ((g.matrix : Matrix _ _ ℂ) (fun q => zT (0, q)) z0) *
              ∏ k : Fin C.length, ((C[k].matrix : Matrix _ _ ℂ)
                (fun q => zT (k.succ, q)) (fun q => zT (k.castSucc, q))))) =
          (if (fun q => zT (Fin.last C.length, q)) = y_out then (1 : ℂ) else 0) *
            (∑ z0 : Fin n → Bool,
              ((g.matrix : Matrix _ _ ℂ) (fun q => zT (0, q)) z0) * ψ_in.ofLp z0) *
            ∏ k : Fin C.length, ((C[k].matrix : Matrix _ _ ℂ)
              (fun q => zT (k.succ, q)) (fun q => zT (k.castSucc, q))) := by
        symm
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z0 _ => ?_
        ring
      have heval : (∑ z0 : Fin n → Bool,
          ((g.matrix : Matrix _ _ ℂ) (fun q => zT (0, q)) z0) * ψ_in.ofLp z0) =
          (g.eval ψ_in).ofLp (fun q => zT (0, q)) := by
        simp [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
      rw [hfactor, heval]
      simp only [CircuitNode, Fintype.prod_sum_type, Fintype.prod_bool]
    rw [hinner, hih, Circuit.eval_cons]

end Cslib.Circuits.Frontier

/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Counting.Holant.SignatureGrid
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Degenerate and product-type tractable Holant signature classes

This module formalizes the first two canonical tractable signature families in Holant counting
complexity theory:

1. **Degenerate signatures (`IsDegenerate`)**: signatures that factor as a scalar multiple of a
   tensor product of unary signatures, `f x = c * ∏ i, u i (x i)`.
   * Closed under arbitrary holographic basis transformations (`IsDegenerate.tensorAct`,
     `IsDegenerate.tensorActRow`).
   * Characterized in the binary Boolean case over a field by vanishing `2 × 2` determinant
     (`isDegenerate_binary_iff_det_eq_zero`).
   * Any signature grid or bipartite signature grid composed solely of degenerate signatures admits
     an exact closed-form factorized evaluation eliminating the exponential sum over edge
     assignments (`SignatureGrid.holant_degenerate`, `BipartiteSignatureGrid.holant_degenerate`).

2. **Product-type signatures (`IsProductType`)**: Boolean signatures expressible as a product of
   unary weights and binary equality (`x_i = x_j`) or disequality (`x_i ≠ x_j`) constraints
   (`SignedEqConstraint`).
   * Strictly generalizes degenerate signatures (`IsDegenerate.isProductType`) and contains
     all equality signatures `=_k`, binary disequality `≠_2`, and generalized equalities
     supported on complementary bitstrings `{a, !a}`.
   * Closed under scaling, pointwise products, diagonal basis transformations, and bit-flip basis
     transformations (`isProductType_mul`, `isProductType_tensorAct_diagonal`,
     `isProductType_tensorAct_bitFlip`).
   * Any signature grid composed of product-type signatures reduces to a global signed-equality
     constraint graph on the edge set `E`: if the constraints are inconsistent, `Holant(Ω) = 0`
     (`SignatureGrid.holant_productType_inconsistent`); if a consistent parity assignment `φ`
     exists, the exponential `2 ^ |E|` partition function factorizes completely into a product
     over connected components of two-term sums (`SignatureGrid.holant_productType_consistent`).

## Main definitions

* `Cslib.Complexity.Holant.IsDegenerate`: tensor-product (rank-1) signatures.
* `Cslib.Complexity.Holant.SignedEqConstraint`: binary Boolean equality/disequality constraints.
* `Cslib.Complexity.Holant.prodTypeEval`, `Cslib.Complexity.Holant.IsProductType`: product-type
  Boolean signatures.
* `Cslib.Complexity.Holant.bitFlipMatrix`: the `2 × 2` Boolean bit-flip matrix `[[0, 1], [1, 0]]`.

## Main results

* `Cslib.Complexity.Holant.IsDegenerate.tensorAct`: holographic invariance of degenerate signatures.
* `Cslib.Complexity.Holant.isDegenerate_binary_iff_det_eq_zero`: determinant characterization of
  binary Boolean degenerate signatures over fields.
* `Cslib.Complexity.Holant.SignatureGrid.holant_degenerate`,
  `Cslib.Complexity.Holant.BipartiteSignatureGrid.holant_degenerate`: closed-form factorized
  evaluation of degenerate Holant grids.
* `Cslib.Complexity.Holant.SignatureGrid.holant_productType_inconsistent`,
  `Cslib.Complexity.Holant.SignatureGrid.holant_productType_consistent`: connected-component
  two-term factorization for arbitrary product-type Holant grids.
-/

@[expose] public section

namespace Cslib.Complexity.Holant

open Matrix Finset

/-! ### `2 × 2` Boolean matrix helpers -/

/-- Explicit `2 × 2` determinant formula for matrices indexed by `Bool`. -/
theorem det_bool {K : Type*} [CommRing K] (M : Matrix Bool Bool K) :
    M.det = M false false * M true true - M false true * M true false := by
  rw [Matrix.det_apply]
  let s : Equiv.Perm Bool := Equiv.swap false true
  have huniv : (Finset.univ : Finset (Equiv.Perm Bool)) = {1, s} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : σ false = false
    · left
      ext b
      cases b
      · exact h
      · have hne : σ true ≠ σ false := σ.injective.ne (by decide)
        rw [h] at hne
        cases h' : σ true
        · exact (hne h').elim
        · rfl
    · right
      have htf : σ false = true := by
        cases h' : σ false
        · exact (h h').elim
        · rfl
      ext b
      cases b
      · simpa [s] using htf
      · have hne : σ true ≠ σ false := σ.injective.ne (by decide)
        rw [htf] at hne
        cases h' : σ true
        · simp [s]
        · exact (hne h').elim
  have hne : (1 : Equiv.Perm Bool) ≠ s := by
    intro h
    have := congrArg (fun e : Equiv.Perm Bool => e false) h
    simp [s] at this
  rw [huniv, Finset.sum_pair hne]
  have hsgn : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by decide)
  simp [hsgn, s]
  ring

/-- The `2 × 2` bit-flip (Pauli `X`) matrix `[[0, 1], [1, 0]]` indexed by `Bool`. -/
def bitFlipMatrix {K : Type*} [Zero K] [One K] : Matrix Bool Bool K :=
  Matrix.of fun a b => if a != b then 1 else 0

/-- Action of a diagonal matrix on a signature multiplies pointwise by the diagonal weights. -/
theorem tensorAct_diagonal {D K : Type*} [CommSemiring K] [DecidableEq D] [Fintype D] {k : ℕ}
    (d : D → K) (f : Signature D K k) :
    tensorAct (Matrix.diagonal d) f = fun x => (∏ i : Fin k, d (x i)) * f x := by
  funext x
  simp only [tensorAct, Matrix.diagonal_apply]
  have hterm : ∀ y : Fin k → D,
      (∏ i : Fin k, if x i = y i then d (x i) else 0) =
        if y = x then ∏ i : Fin k, d (x i) else 0 := by
    intro y
    by_cases hy : y = x
    · subst hy
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)]
      have hex : ∃ i : Fin k, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hy (funext fun i => (hall i).symm)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp [hterm]

/-- Action of the bit-flip matrix `X` on a Boolean signature flips all input bits. -/
theorem tensorAct_bitFlip {K : Type*} [CommSemiring K] {k : ℕ} (f : Signature Bool K k) :
    tensorAct (bitFlipMatrix (K := K)) f = fun x => f (fun i => !x i) := by
  funext x
  simp only [tensorAct, bitFlipMatrix, Matrix.of_apply]
  have hterm : ∀ y : Fin k → Bool,
      (∏ i : Fin k, if (x i != y i) = true then (1 : K) else 0) =
        if y = fun i => !x i then 1 else 0 := by
    intro y
    rw [Finset.prod_boole]
    convert if_congr
      (⟨fun h => funext fun i => by
          have hi := h i (Finset.mem_univ i)
          cases hx : x i <;> cases hy : y i <;> simp_all,
        fun h i _ => by
          rw [h]
          dsimp only
          cases x i <;> rfl⟩ :
        (∀ i ∈ (Finset.univ : Finset (Fin k)), (x i != y i) = true) ↔
          y = fun i => !x i) rfl rfl
  simp only [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Degenerate signatures -/

/-- A signature `f : Signature D K k` is **degenerate** (rank-1) if it factors as a scalar multiple
of a tensor product of unary signatures. -/
def IsDegenerate {D K : Type*} [CommSemiring K] {k : ℕ} (f : Signature D K k) : Prop :=
  ∃ (c : K) (u : Fin k → D → K), ∀ x, f x = c * tensorProd u x

/-- The zero signature is degenerate. -/
theorem isDegenerate_zero {D K : Type*} [CommSemiring K] (k : ℕ) :
    IsDegenerate (fun _ : Fin k → D => (0 : K)) :=
  ⟨0, fun _ _ => 1, fun _ => by simp⟩

/-- Every unary signature is degenerate. -/
theorem isDegenerate_unary {D K : Type*} [CommSemiring K] (f : Signature D K 1) :
    IsDegenerate f :=
  ⟨1, fun _ d => f (fun _ => d), fun x => by
    have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => by fin_cases i; rfl
    simp [tensorProd, hx]⟩

/-- Degenerate signatures are closed under scalar multiplication. -/
theorem IsDegenerate.smul {D K : Type*} [CommSemiring K] {k : ℕ} {f : Signature D K k}
    (hf : IsDegenerate f) (a : K) : IsDegenerate (fun x => a * f x) := by
  obtain ⟨c, u, hu⟩ := hf
  exact ⟨a * c, u, fun x => by dsimp only; rw [hu x, mul_assoc]⟩

/-- Degenerate signatures are closed under pointwise multiplication. -/
theorem IsDegenerate.mul {D K : Type*} [CommSemiring K] {k : ℕ} {f g : Signature D K k}
    (hf : IsDegenerate f) (hg : IsDegenerate g) : IsDegenerate (fun x => f x * g x) := by
  obtain ⟨c₁, u₁, hu₁⟩ := hf
  obtain ⟨c₂, u₂, hu₂⟩ := hg
  refine ⟨c₁ * c₂, fun i d => u₁ i d * u₂ i d, fun x => ?_⟩
  simp only [hu₁, hu₂, tensorProd, Finset.prod_mul_distrib]
  ring

/-- Tensor-power action on a tensor product of unary signatures acts independently on each unary
factor. -/
theorem tensorAct_tensorProd {D K : Type*} [CommSemiring K] [Fintype D] {k : ℕ}
    (M : Matrix D D K) (u : Fin k → D → K) :
    tensorAct M (tensorProd u) = tensorProd (fun i d => ∑ y : D, M d y * u i y) := by
  funext x
  simp only [tensorAct, tensorProd]
  rw [Fintype.prod_sum (fun i y => M (x i) y * u i y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]

/-- **Holographic invariance of degenerate signatures**: every matrix action `tensorAct M` maps
degenerate signatures to degenerate signatures. -/
theorem IsDegenerate.tensorAct {D K : Type*} [CommSemiring K] [Fintype D] {k : ℕ}
    {f : Signature D K k} (hf : IsDegenerate f) (M : Matrix D D K) :
    IsDegenerate (Holant.tensorAct M f) := by
  obtain ⟨c, u, hu⟩ := hf
  refine ⟨c, fun i d => ∑ y : D, M d y * u i y, fun x => ?_⟩
  have hfeq : f = fun y => c * tensorProd u y := funext hu
  rw [hfeq, tensorAct_smul, tensorAct_tensorProd]

/-- Contravariant holographic invariance of degenerate signatures. -/
theorem IsDegenerate.tensorActRow {D K : Type*} [CommSemiring K] [Fintype D] {k : ℕ}
    {f : Signature D K k} (hf : IsDegenerate f) (N : Matrix D D K) :
    IsDegenerate (Holant.tensorActRow f N) := by
  rw [tensorActRow_eq_tensorAct_transpose]
  exact hf.tensorAct Nᵀ

/-- **Determinant characterization of binary Boolean degenerate signatures**: over a field `K`, a
binary Boolean signature `f` is degenerate if and only if its `2 × 2` matrix has determinant `0`. -/
theorem isDegenerate_binary_iff_det_eq_zero {K : Type*} [Field K] (f : Signature Bool K 2) :
    IsDegenerate f ↔ (toMatrix f).det = 0 := by
  rw [det_bool]
  simp only [toMatrix, Matrix.of_apply]
  constructor
  · rintro ⟨c, u, hu⟩
    have h00 := hu ![false, false]
    have h01 := hu ![false, true]
    have h10 := hu ![true, false]
    have h11 := hu ![true, true]
    simp only [tensorProd, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      at h00 h01 h10 h11
    rw [h00, h01, h10, h11]
    ring
  · intro hdet
    have heq : f ![false, false] * f ![true, true] = f ![false, true] * f ![true, false] :=
      sub_eq_zero.mp hdet
    by_cases h00 : f ![false, false] ≠ 0
    · refine ⟨(f ![false, false])⁻¹,
        ![fun b => if b then f ![true, false] else f ![false, false],
          fun b => if b then f ![false, true] else f ![false, false]], fun x => ?_⟩
      have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
      rw [hx]
      cases x 0 <;> cases x 1 <;>
        simp only [tensorProd, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Bool.false_eq_true, ↓reduceIte]
      · field_simp
      · field_simp
      · field_simp
      · rw [mul_comm (f ![true, false]) (f ![false, true]), ← heq]
        field_simp
    · push Not at h00
      have hmul : f ![false, true] * f ![true, false] = 0 := by
        rw [← heq, h00, zero_mul]
      rcases mul_eq_zero.mp hmul with h01 | h10
      · refine ⟨1, ![fun b => if b then 1 else 0,
          fun b => if b then f ![true, true] else f ![true, false]], fun x => ?_⟩
        have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
        rw [hx]
        cases x 0 <;> cases x 1 <;>
          simp [tensorProd, Fin.prod_univ_two, h00, h01]
      · refine ⟨1, ![fun b => if b then f ![true, true] else f ![false, true],
          fun b => if b then 1 else 0], fun x => ?_⟩
        have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
        rw [hx]
        cases x 0 <;> cases x 1 <;>
          simp [tensorProd, Fin.prod_univ_two, h00, h10]

/-- **Closed-form evaluation of degenerate Holant signature grids**: when every vertex signature
`Ω.sig v` factors as `c v * tensorProd (u v)`, the exponential partition sum over `E → D`
factorizes completely into a product over vertices and a product over edges of `|D|`-term sums. -/
theorem SignatureGrid.holant_degenerate {D K V E : Type*} [CommSemiring K] [Fintype V]
    [Fintype E] [DecidableEq E] [Fintype D]
    (Ω : SignatureGrid D K V E)
    (c : V → K) (u : (v : V) → Fin (Ω.arity v) → D → K)
    (hdeg : ∀ v x, Ω.sig v x = c v * tensorProd (u v) x) :
    Ω.holant =
      (∏ v : V, c v) *
        ∏ e : E, ∑ d : D,
          ∏ p ∈ Finset.univ.filter (fun p : Σ v : V, Fin (Ω.arity v) => Ω.incident p.1 p.2 = e),
            u p.1 p.2 d := by
  have hweight : ∀ σ : E → D,
      Ω.assignmentWeight σ =
        (∏ v : V, c v) *
          ∏ e : E,
            ∏ p ∈ Finset.univ.filter (fun p : Σ v : V, Fin (Ω.arity v) => Ω.incident p.1 p.2 = e),
              u p.1 p.2 (σ e) := by
    intro σ
    simp only [assignmentWeight, hdeg, tensorProd, Finset.prod_mul_distrib]
    congr 1
    rw [← Fintype.prod_sigma']
    rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset E))
      (g := fun p : Σ v : V, Fin (Ω.arity v) => Ω.incident p.1 p.2)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  simp only [holant, hweight, ← Finset.mul_sum]
  congr 1
  exact (Fintype.prod_sum (fun e d =>
    ∏ p ∈ Finset.univ.filter (fun p : Σ v : V, Fin (Ω.arity v) => Ω.incident p.1 p.2 = e),
      u p.1 p.2 d)).symm

/-- **Closed-form evaluation of degenerate bipartite Holant grids**: each edge contributes a single
inner product `∑ d : D, a_e d * b_e d` of its left and right unary factors. -/
theorem BipartiteSignatureGrid.holant_degenerate {D K U W E : Type*} [CommSemiring K]
    [Fintype U] [Fintype W] [Fintype E] [DecidableEq E] [Fintype D]
    (Ω : BipartiteSignatureGrid D K U W E)
    (cL : U → K) (a : (u : U) → Fin (Ω.leftArity u) → D → K)
    (cR : W → K) (b : (w : W) → Fin (Ω.rightArity w) → D → K)
    (hL : ∀ u x, Ω.leftSig u x = cL u * tensorProd (a u) x)
    (hR : ∀ w x, Ω.rightSig w x = cR w * tensorProd (b w) x) :
    Ω.holant =
      (∏ u : U, cL u) * (∏ w : W, cR w) *
        ∏ e : E, ∑ d : D,
          a (Ω.leftHalfEdge.symm e).1 (Ω.leftHalfEdge.symm e).2 d *
            b (Ω.rightHalfEdge.symm e).1 (Ω.rightHalfEdge.symm e).2 d := by
  have hterm : ∀ σ : E → D,
      (∏ u : U, Ω.leftSig u (fun i => σ (Ω.leftHalfEdge ⟨u, i⟩))) *
          (∏ w : W, Ω.rightSig w (fun j => σ (Ω.rightHalfEdge ⟨w, j⟩))) =
        (∏ u : U, cL u) * (∏ w : W, cR w) *
          ∏ e : E,
            a (Ω.leftHalfEdge.symm e).1 (Ω.leftHalfEdge.symm e).2 (σ e) *
              b (Ω.rightHalfEdge.symm e).1 (Ω.rightHalfEdge.symm e).2 (σ e) := by
    intro σ
    simp only [hL, hR, tensorProd, Finset.prod_mul_distrib]
    have h1 : (∏ u : U, ∏ i : Fin (Ω.leftArity u), a u i (σ (Ω.leftHalfEdge ⟨u, i⟩))) =
        ∏ e : E, a (Ω.leftHalfEdge.symm e).1 (Ω.leftHalfEdge.symm e).2 (σ e) := by
      rw [← Fintype.prod_sigma']
      refine Fintype.prod_equiv Ω.leftHalfEdge _ _ fun p => ?_
      change Sigma.uncurry (fun u i => a u i (σ (Ω.leftHalfEdge ⟨u, i⟩))) p =
        Sigma.uncurry (fun u i => a u i (σ (Ω.leftHalfEdge p)))
          (Ω.leftHalfEdge.symm (Ω.leftHalfEdge p))
      rw [Ω.leftHalfEdge.symm_apply_apply]
      cases p; rfl
    have h2 : (∏ w : W, ∏ j : Fin (Ω.rightArity w), b w j (σ (Ω.rightHalfEdge ⟨w, j⟩))) =
        ∏ e : E, b (Ω.rightHalfEdge.symm e).1 (Ω.rightHalfEdge.symm e).2 (σ e) := by
      rw [← Fintype.prod_sigma']
      refine Fintype.prod_equiv Ω.rightHalfEdge _ _ fun p => ?_
      change Sigma.uncurry (fun w j => b w j (σ (Ω.rightHalfEdge ⟨w, j⟩))) p =
        Sigma.uncurry (fun w j => b w j (σ (Ω.rightHalfEdge p)))
          (Ω.rightHalfEdge.symm (Ω.rightHalfEdge p))
      rw [Ω.rightHalfEdge.symm_apply_apply]
      cases p; rfl
    rw [h1, h2]
    ring
  simp only [holant, hterm, ← Finset.mul_sum]
  congr 1
  exact (Fintype.prod_sum (fun e d =>
    a (Ω.leftHalfEdge.symm e).1 (Ω.leftHalfEdge.symm e).2 d *
      b (Ω.rightHalfEdge.symm e).1 (Ω.rightHalfEdge.symm e).2 d)).symm

/-! ### Product-type signatures (`𝒫`) -/

/-- A binary signed-equality constraint `xor (x lhs) (x rhs) = parity` on Boolean variables `α`:
`parity = false` enforces equality (`x lhs = x rhs`) and `parity = true` enforces disequality
(`x lhs ≠ x rhs`). -/
structure SignedEqConstraint (α : Type*) where
  /-- First constrained variable. -/
  lhs : α
  /-- Second constrained variable. -/
  rhs : α
  /-- Required XOR parity (`false` for equality, `true` for disequality). -/
  parity : Bool
  deriving DecidableEq, Repr

namespace SignedEqConstraint

variable {α β : Type*}

/-- Satisfaction of a binary signed-equality constraint by a Boolean assignment `x`. -/
def Holds (c : SignedEqConstraint α) (x : α → Bool) : Prop :=
  xor (x c.lhs) (x c.rhs) = c.parity

instance decidableHolds (c : SignedEqConstraint α) (x : α → Bool) : Decidable (c.Holds x) :=
  inferInstanceAs (Decidable (xor (x c.lhs) (x c.rhs) = c.parity))

/-- Map variables of a signed-equality constraint along `f : α → β`. -/
def map (f : α → β) (c : SignedEqConstraint α) : SignedEqConstraint β :=
  ⟨f c.lhs, f c.rhs, c.parity⟩

@[simp]
theorem holds_map (f : α → β) (c : SignedEqConstraint α) (x : β → Bool) :
    (c.map f).Holds x ↔ c.Holds (x ∘ f) :=
  Iff.rfl

/-- Flipping all input bits preserves every binary signed-equality constraint. -/
theorem holds_not (c : SignedEqConstraint α) (x : α → Bool) :
    c.Holds (fun a => !x a) ↔ c.Holds x := by
  simp only [Holds]
  cases x c.lhs <;> cases x c.rhs <;> cases c.parity <;> simp

end SignedEqConstraint

/-- Evaluation of a product-type representation `(scale, unary, eqs)` on `x : α → Bool`: equals
`scale * ∏ a, unary a (x a)` when every signed-equality constraint in `eqs` holds, and `0`
otherwise. -/
def prodTypeEval {K α : Type*} [CommSemiring K] [Fintype α] (scale : K) (unary : α → Bool → K)
    (eqs : List (SignedEqConstraint α)) (x : α → Bool) : K :=
  if ∀ c ∈ eqs, c.Holds x then scale * ∏ a : α, unary a (x a) else 0

/-- A Boolean signature `f : Signature Bool K k` is of **product type** (`𝒫`) if it is expressible
as a product of a scalar, unary weights, and binary equality/disequality constraints. -/
def IsProductType {K : Type*} [CommSemiring K] {k : ℕ} (f : Signature Bool K k) : Prop :=
  ∃ (scale : K) (unary : Fin k → Bool → K) (eqs : List (SignedEqConstraint (Fin k))),
    ∀ x, f x = prodTypeEval scale unary eqs x

/-- Every degenerate Boolean signature is of product type (`𝒟 ⊆ 𝒫`). -/
theorem IsDegenerate.isProductType {K : Type*} [CommSemiring K] {k : ℕ} {f : Signature Bool K k}
    (hf : IsDegenerate f) : IsProductType f := by
  obtain ⟨c, u, hu⟩ := hf
  exact ⟨c, u, [], fun x => by simp [prodTypeEval, hu x, tensorProd]⟩

/-- Every equality signature `=_k` is of product type. -/
theorem isProductType_eqSig {K : Type*} [CommSemiring K] (k : ℕ) :
    IsProductType (eqSig (D := Bool) (K := K) k) := by
  cases k with
  | zero =>
    refine ⟨1, fun _ _ => 1, [], fun x => ?_⟩
    simp [eqSig, prodTypeEval]
  | succ n =>
    refine ⟨1, fun _ _ => 1, List.ofFn fun i : Fin (n + 1) => ⟨0, i, false⟩, fun x => ?_⟩
    simp only [eqSig, prodTypeEval, Finset.prod_const_one, mul_one]
    refine if_congr ⟨fun h c hc => ?_, fun h i j => ?_⟩ rfl rfl
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      simp [SignedEqConstraint.Holds, h 0 i]
    · have hi : xor (x 0) (x i) = false := h ⟨0, i, false⟩ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hj : xor (x 0) (x j) = false := h ⟨0, j, false⟩ (List.mem_ofFn.mpr ⟨j, rfl⟩)
      cases h0 : x 0 <;> cases hxi : x i <;> cases hxj : x j <;> simp_all

/-- Binary disequality `≠_2` is of product type. -/
theorem isProductType_diseqSig {K : Type*} [CommSemiring K] :
    IsProductType (diseqSig (K := K)) := by
  refine ⟨1, fun _ _ => 1, [⟨0, 1, true⟩], fun x => ?_⟩
  simp only [diseqSig, prodTypeEval, List.mem_singleton, forall_eq, SignedEqConstraint.Holds,
    Finset.prod_const_one, mul_one]
  refine if_congr ?_ rfl rfl
  cases x 0 <;> cases x 1 <;> decide

/-- Generalized equality supported on complementary bitstrings `{a, !a}` with weights `(α, β)` is of
product type (for `k ≥ 1`). -/
theorem isProductType_genEq {K : Type*} [CommSemiring K] {k : ℕ} (hk : 1 ≤ k)
    (a : Fin k → Bool) (α β : K) :
    IsProductType (fun x : Fin k → Bool =>
      if x = a then α else if x = (fun i => !a i) then β else 0) := by
  let i0 : Fin k := ⟨0, hk⟩
  refine ⟨1,
    fun i b => if i = i0 then (if b = a i0 then α else β) else 1,
    List.ofFn fun i : Fin k => ⟨i0, i, xor (a i0) (a i)⟩,
    fun x => ?_⟩
  simp only [prodTypeEval, one_mul]
  have hprod :
      (∏ i : Fin k, if i = i0 then (if x i = a i0 then α else β) else 1) =
        if x i0 = a i0 then α else β := by
    rw [Finset.prod_ite_eq']
    simp
  rw [hprod]
  let eqs := List.ofFn fun i : Fin k => SignedEqConstraint.mk i0 i (xor (a i0) (a i))
  change (if x = a then α else if x = (fun i => !a i) then β else 0) =
    if ∀ c ∈ eqs, c.Holds x then (if x i0 = a i0 then α else β) else 0
  by_cases hxa : x = a
  · subst hxa
    have hsat : ∀ c ∈ eqs, c.Holds x := by
      intro c hc
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hsat)]
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hxa)]
    by_cases hxna : x = fun i => !a i
    · subst hxna
      have hsat : ∀ c ∈ eqs, c.Holds (fun i => !a i) := by
        intro c hc
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        simp only [SignedEqConstraint.Holds]
        cases a i0 <;> cases a i <;> decide
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hsat)]
      have hne : (!a i0) ≠ a i0 := by cases a i0 <;> decide
      simp [hne]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxna)]
      have hunsat : ¬ ∀ c ∈ eqs, c.Holds x := by
        intro hsat
        by_cases h0 : x i0 = a i0
        · apply hxa
          funext i
          have hi : xor (x i0) (x i) = xor (a i0) (a i) :=
            hsat _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
          rw [h0] at hi
          cases hai0 : a i0 <;> cases hxi : x i <;> cases hai : a i <;> simp_all
        · apply hxna
          funext i
          have hi : xor (x i0) (x i) = xor (a i0) (a i) :=
            hsat _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
          cases hxi0 : x i0 <;> cases hai0 : a i0 <;> cases hxi : x i <;> cases hai : a i <;>
            simp_all
      rw [ite_eq_right_of_eq_false _ _ (eq_false hunsat)]

/-- Product-type signatures are closed under scalar multiplication. -/
theorem IsProductType.smul {K : Type*} [CommSemiring K] {k : ℕ} {f : Signature Bool K k}
    (hf : IsProductType f) (a : K) : IsProductType (fun x => a * f x) := by
  obtain ⟨s, u, eqs, h⟩ := hf
  refine ⟨a * s, u, eqs, fun x => ?_⟩
  dsimp only
  rw [h x]
  simp only [prodTypeEval]
  split_ifs <;> ring

/-- Product-type signatures are closed under pointwise multiplication. -/
theorem IsProductType.mul {K : Type*} [CommSemiring K] {k : ℕ} {f g : Signature Bool K k}
    (hf : IsProductType f) (hg : IsProductType g) :
    IsProductType (fun x => f x * g x) := by
  obtain ⟨s₁, u₁, eqs₁, h₁⟩ := hf
  obtain ⟨s₂, u₂, eqs₂, h₂⟩ := hg
  refine ⟨s₁ * s₂, fun i b => u₁ i b * u₂ i b, eqs₁ ++ eqs₂, fun x => ?_⟩
  dsimp only
  rw [h₁ x, h₂ x]
  simp only [prodTypeEval, Finset.prod_mul_distrib]
  by_cases hp : ∀ c ∈ eqs₁, c.Holds x
  · by_cases hq : ∀ c ∈ eqs₂, c.Holds x
    · have hpq : ∀ c ∈ eqs₁ ++ eqs₂, c.Holds x := fun c hc =>
        (List.mem_append.mp hc).elim (hp c) (hq c)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true hq),
        ite_eq_left_of_eq_true _ _ (eq_true hpq)]
      ring
    · have hpq : ¬ ∀ c ∈ eqs₁ ++ eqs₂, c.Holds x := fun h =>
        hq fun c hc => h c (List.mem_append.mpr (Or.inr hc))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hpq),
        mul_zero]
  · have hpq : ¬ ∀ c ∈ eqs₁ ++ eqs₂, c.Holds x := fun h =>
      hp fun c hc => h c (List.mem_append.mpr (Or.inl hc))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false hpq),
      zero_mul]

/-- Product-type signatures are closed under diagonal holographic basis transformations. -/
theorem IsProductType.tensorAct_diagonal {K : Type*} [CommSemiring K] {k : ℕ}
    {f : Signature Bool K k} (hf : IsProductType f) (d : Bool → K) :
    IsProductType (Holant.tensorAct (Matrix.diagonal d) f) := by
  rw [Holant.tensorAct_diagonal]
  obtain ⟨s, u, eqs, h⟩ := hf
  refine ⟨s, fun i b => d b * u i b, eqs, fun x => ?_⟩
  dsimp only
  rw [h x]
  simp only [prodTypeEval, Finset.prod_mul_distrib]
  split_ifs <;> ring

/-- Product-type signatures are closed under the bit-flip holographic transformation `X`. -/
theorem IsProductType.tensorAct_bitFlip {K : Type*} [CommSemiring K] {k : ℕ}
    {f : Signature Bool K k} (hf : IsProductType f) :
    IsProductType (Holant.tensorAct bitFlipMatrix f) := by
  rw [Holant.tensorAct_bitFlip]
  obtain ⟨s, u, eqs, h⟩ := hf
  refine ⟨s, fun i b => u i (!b), eqs, fun x => ?_⟩
  dsimp only
  rw [h (fun i => !x i)]
  simp only [prodTypeEval]
  refine if_congr ?_ rfl rfl
  exact forall₂_congr fun c _ => c.holds_not x

/-! ### Component factorization and tractable evaluation of product-type Holant grids -/

/-- Adjacency relation on `E` induced by a list of signed-equality constraints. -/
def constraintAdj {E : Type*} (eqs : List (SignedEqConstraint E)) (e₁ e₂ : E) : Prop :=
  ∃ c ∈ eqs, (c.lhs = e₁ ∧ c.rhs = e₂) ∨ (c.lhs = e₂ ∧ c.rhs = e₁)

/-- Connected components of the signed-equality constraint graph on `E`. -/
def ConstraintComp {E : Type*} (eqs : List (SignedEqConstraint E)) : Type _ :=
  Quot (Relation.EqvGen (constraintAdj eqs))

open scoped Classical in
/-- Fintype instance on connected components of a finite constraint graph. -/
noncomputable instance {E : Type*} [Fintype E] (eqs : List (SignedEqConstraint E)) :
    Fintype (ConstraintComp eqs) :=
  Fintype.ofSurjective (Quot.mk _) Quot.exists_rep

open scoped Classical in
/-- **Signed-equality partition function factorization**: if `φ : E → Bool` satisfies every
constraint in `eqs`, then summing `∏ e, U e (σ e)` over all consistent assignments `σ : E → Bool`
factorizes into a product over connected components `C : ConstraintComp eqs`, each summing over
only two opposite Boolean configurations `φ` and `!φ`. -/
theorem sum_prodTypeEval_consistent {K E : Type*} [CommSemiring K] [Fintype E] [DecidableEq E]
    (U : E → Bool → K) (eqs : List (SignedEqConstraint E))
    (φ : E → Bool) (hφ : ∀ c ∈ eqs, c.Holds φ) :
    (∑ σ : E → Bool, if ∀ c ∈ eqs, c.Holds σ then ∏ e : E, U e (σ e) else 0) =
      ∏ C : ConstraintComp eqs,
        ((∏ e ∈ Finset.univ.filter (fun e : E => Quot.mk _ e = C), U e (φ e)) +
         (∏ e ∈ Finset.univ.filter (fun e : E => Quot.mk _ e = C), U e (!(φ e)))) := by
  let comp : E → ConstraintComp eqs := Quot.mk (Relation.EqvGen (constraintAdj eqs))
  -- A consistent assignment `σ` differs from `φ` by a Boolean constant on each connected component.
  have hcomp_eq : ∀ {σ : E → Bool}, (∀ c ∈ eqs, c.Holds σ) →
      ∀ {e₁ e₂ : E}, Relation.EqvGen (constraintAdj eqs) e₁ e₂ →
        xor (σ e₁) (φ e₁) = xor (σ e₂) (φ e₂) := by
    intro σ hσ e₁ e₂ hrel
    induction hrel with
    | rel a b hab =>
      obtain ⟨c, hc, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := hab
      · have hs := hσ c hc
        have hp := hφ c hc
        simp only [SignedEqConstraint.Holds] at hs hp
        cases h1 : σ c.lhs <;> cases h2 : σ c.rhs <;> cases h3 : φ c.lhs <;> cases h4 : φ c.rhs <;>
          simp_all
      · have hs := hσ c hc
        have hp := hφ c hc
        simp only [SignedEqConstraint.Holds] at hs hp
        cases h1 : σ c.lhs <;> cases h2 : σ c.rhs <;> cases h3 : φ c.lhs <;> cases h4 : φ c.rhs <;>
          simp_all
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [← Finset.sum_filter]
  -- Biject consistent assignments with component assignments `β : ConstraintComp eqs → Bool`.
  trans ∑ β : ConstraintComp eqs → Bool, ∏ e : E, U e (xor (φ e) (β (comp e)))
  · refine Finset.sum_nbij'
      (fun σ C =>
        if hσ : ∀ c ∈ eqs, c.Holds σ then
          Quot.liftOn C (fun e => xor (σ e) (φ e)) (fun _ _ hab => hcomp_eq hσ hab)
        else false)
      (fun β e => xor (φ e) (β (comp e)))
      (fun _ _ => Finset.mem_univ _)
      (fun β _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc => ?_⟩)
      (fun σ hσ => ?_)
      (fun β _ => ?_)
      (fun σ hσ => ?_)
    · have hrel : Relation.EqvGen (constraintAdj eqs) c.lhs c.rhs :=
        Relation.EqvGen.rel _ _ ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
      have hceq : comp c.lhs = comp c.rhs := Quot.sound hrel
      have hp := hφ c hc
      simp only [SignedEqConstraint.Holds] at hp ⊢
      rw [hceq]
      cases h1 : φ c.lhs <;> cases h2 : φ c.rhs <;> cases h3 : β (comp c.rhs) <;> simp_all
    · have hσ' : ∀ c ∈ eqs, c.Holds σ := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
      funext e
      dsimp only
      split_ifs
      change xor (φ e) (xor (σ e) (φ e)) = σ e
      cases φ e <;> cases σ e <;> rfl
    · have hsat : ∀ c ∈ eqs, c.Holds (fun e => xor (φ e) (β (comp e))) := by
        intro c hc
        have hrel : Relation.EqvGen (constraintAdj eqs) c.lhs c.rhs :=
          Relation.EqvGen.rel _ _ ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
        have hceq : comp c.lhs = comp c.rhs := Quot.sound hrel
        have hp := hφ c hc
        simp only [SignedEqConstraint.Holds] at hp ⊢
        rw [hceq]
        cases h1 : φ c.lhs <;> cases h2 : φ c.rhs <;> cases h3 : β (comp c.rhs) <;> simp_all
      funext C
      refine Quot.inductionOn C fun e => ?_
      dsimp only
      split_ifs
      change xor (xor (φ e) (β (comp e))) (φ e) = β (comp e)
      cases φ e <;> cases β (comp e) <;> rfl
    · have hσ' : ∀ c ∈ eqs, c.Holds σ := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp only
      split_ifs
      congr 1
      change σ e = xor (φ e) (xor (σ e) (φ e))
      cases φ e <;> cases σ e <;> rfl
  · -- Factor the sum over `β : ConstraintComp eqs → Bool` across components.
    have hfactor : ∀ β : ConstraintComp eqs → Bool,
        (∏ e : E, U e (xor (φ e) (β (comp e)))) =
          ∏ C : ConstraintComp eqs,
            ∏ e ∈ Finset.univ.filter (fun e : E => comp e = C), U e (xor (φ e) (β C)) := by
      intro β
      rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (ConstraintComp eqs)))
        (g := comp) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun C _ => Finset.prod_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun C b =>
      ∏ e ∈ Finset.univ.filter (fun e : E => comp e = C), U e (xor (φ e) b))]
    refine Finset.prod_congr rfl fun C _ => ?_
    rw [Fintype.sum_bool, add_comm]
    simp only [Bool.xor_false, Bool.xor_true, comp]
    congr 1

/-- Global signed-equality constraints collected from a product-type signature grid `Ω`. -/
noncomputable def globalProductEqs {K V E : Type*} [Fintype V] (Ω : SignatureGrid Bool K V E)
    (eqs : (v : V) → List (SignedEqConstraint (Fin (Ω.arity v)))) :
    List (SignedEqConstraint E) :=
  (Finset.univ.toList).flatMap fun v => (eqs v).map (SignedEqConstraint.map (Ω.incident v))

/-- **Inconsistent product-type Holant grids evaluate to zero**: if no edge assignment satisfies
the combined signed-equality constraints of `Ω`, then `Holant(Ω) = 0`. -/
theorem SignatureGrid.holant_productType_inconsistent {K V E : Type*} [CommSemiring K]
    [Fintype V] [Fintype E] [DecidableEq E]
    (Ω : SignatureGrid Bool K V E)
    (scale : V → K) (u : (v : V) → Fin (Ω.arity v) → Bool → K)
    (eqs : (v : V) → List (SignedEqConstraint (Fin (Ω.arity v))))
    (hpt : ∀ v x, Ω.sig v x = prodTypeEval (scale v) (u v) (eqs v) x)
    (hunsat : ¬ ∃ φ : E → Bool, ∀ c ∈ globalProductEqs Ω eqs, c.Holds φ) :
    Ω.holant = 0 := by
  classical
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hnot : ¬ ∀ c ∈ globalProductEqs Ω eqs, c.Holds σ := fun h => hunsat ⟨σ, h⟩
  push Not at hnot
  obtain ⟨c, hc, hnc⟩ := hnot
  simp only [globalProductEqs, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_map] at hc
  obtain ⟨v, c', hc', rfl⟩ := hc
  refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
  rw [hpt v]
  simp only [prodTypeEval]
  have hfail : ¬ ∀ d ∈ eqs v, d.Holds (fun i => σ (Ω.incident v i)) :=
    fun hall => hnc (hall c' hc')
  exact ite_eq_right_of_eq_false _ _ (eq_false hfail)

open scoped Classical in
/-- **Tractable component-factorized evaluation of consistent product-type Holant grids**: when
every vertex signature of `Ω` is of product type and the combined signed-equality constraints have
a consistent assignment `φ : E → Bool`, the exponential `2 ^ |E|` Holant partition function
factorizes into a product over connected components of two-term sums. -/
theorem SignatureGrid.holant_productType_consistent {K V E : Type*} [CommSemiring K]
    [Fintype V] [Fintype E] [DecidableEq E]
    (Ω : SignatureGrid Bool K V E)
    (scale : V → K) (u : (v : V) → Fin (Ω.arity v) → Bool → K)
    (eqs : (v : V) → List (SignedEqConstraint (Fin (Ω.arity v))))
    (hpt : ∀ v x, Ω.sig v x = prodTypeEval (scale v) (u v) (eqs v) x)
    (φ : E → Bool) (hφ : ∀ c ∈ globalProductEqs Ω eqs, c.Holds φ) :
    Ω.holant =
      (∏ v : V, scale v) *
        ∏ C : ConstraintComp (globalProductEqs Ω eqs),
          ((∏ e ∈ Finset.univ.filter (fun e : E => Quot.mk _ e = C),
              ∏ p ∈ Finset.univ.filter
                (fun p : Σ v : V, Fin (Ω.arity v) => Ω.incident p.1 p.2 = e),
                u p.1 p.2 (φ e)) +
           (∏ e ∈ Finset.univ.filter (fun e : E => Quot.mk _ e = C),
              ∏ p ∈ Finset.univ.filter
                (fun p : Σ v : V, Fin (Ω.arity v) => Ω.incident p.1 p.2 = e),
                u p.1 p.2 (!(φ e)))) := by
  classical
  let U : E → Bool → K := fun e b =>
    ∏ p ∈ Finset.univ.filter (fun p : Σ v : V, Fin (Ω.arity v) => Ω.incident p.1 p.2 = e),
      u p.1 p.2 b
  have hweight : ∀ σ : E → Bool,
      Ω.assignmentWeight σ =
        (∏ v : V, scale v) *
          if ∀ c ∈ globalProductEqs Ω eqs, c.Holds σ then ∏ e : E, U e (σ e) else 0 := by
    intro σ
    by_cases hsat : ∀ c ∈ globalProductEqs Ω eqs, c.Holds σ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsat)]
      simp only [assignmentWeight, hpt, prodTypeEval]
      have hvsat : ∀ v : V, ∀ d ∈ eqs v, d.Holds (fun i => σ (Ω.incident v i)) := by
        intro v d hd
        exact hsat (d.map (Ω.incident v)) (by
          simp only [globalProductEqs, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
            true_and, List.mem_map]
          exact ⟨v, d, hd, rfl⟩)
      have hprod :
          (∏ v : V, if ∀ c ∈ eqs v, c.Holds (fun i => σ (Ω.incident v i)) then
              scale v * ∏ i : Fin (Ω.arity v), u v i (σ (Ω.incident v i)) else 0) =
            (∏ v : V, scale v) *
              ∏ v : V, ∏ i : Fin (Ω.arity v), u v i (σ (Ω.incident v i)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        exact ite_eq_left_of_eq_true _ _ (eq_true (hvsat v))
      rw [hprod]
      congr 1
      rw [← Fintype.prod_sigma']
      rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset E))
        (g := fun p : Σ v : V, Fin (Ω.arity v) => Ω.incident p.1 p.2)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsat), mul_zero]
      push Not at hsat
      obtain ⟨c, hc, hnc⟩ := hsat
      simp only [globalProductEqs, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
        true_and, List.mem_map] at hc
      obtain ⟨v, c', hc', rfl⟩ := hc
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [hpt v]
      simp only [prodTypeEval]
      exact ite_eq_right_of_eq_false _ _ (eq_false fun hall => hnc (hall c' hc'))
  simp only [holant, hweight, ← Finset.mul_sum]
  congr 1
  exact sum_prodTypeEval_consistent U (globalProductEqs Ω eqs) φ hφ

end Cslib.Complexity.Holant

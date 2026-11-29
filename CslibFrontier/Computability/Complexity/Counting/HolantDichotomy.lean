/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Counting.Holant.SignatureGrid
public import CslibFrontier.Computability.Complexity.Counting.Holant.Tractable
public import CslibFrontier.Computability.Complexity.Counting.Holant.Affine
public import CslibFrontier.Computability.Complexity.Counting.Holant.Matchgate
public import CslibFrontier.Computability.Complexity.Counting.Holant.Interpolation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Holant signature grids, holographic transformations, and tractable counting families

This module unifies the Holant counting framework across its five core components:

1. **Signature grids and Valiant's Holant Theorem** (`Holant.SignatureGrid`): general, multigraph,
   and bipartite Holant signature grids; tensor-power holographic basis actions `M^{⊗ k}` and
   `N^{⊗ d}`; exact partition-function invariance under invertible holographic transformations
   (`BipartiteSignatureGrid.holant_holographicTransform`, `holant_holographicTransform_field`);
   orthogonal invariance on multigraphs (`HalfEdgeGrid.holant_orthogonalTransform`); the Hadamard
   equality-to-parity reduction (`BipartiteSignatureGrid.holant_hadamard_eq_to_evenParity`); and
   exact agreement with weighted CSP partition functions (`SignatureGrid.holant_ofCSP`).
2. **Degenerate (`𝒟`) and product-type (`𝒫`) tractable families** (`Holant.Tractable`): closed-form
   edge factorization for degenerate grids (`SignatureGrid.holant_degenerate`,
   `BipartiteSignatureGrid.holant_degenerate`), determinant characterization of binary degenerate
   signatures (`isDegenerate_binary_iff_det_eq_zero`), and connected-component two-term
   factorization for product-type grids (`SignatureGrid.holant_productType_inconsistent`,
   `SignatureGrid.holant_productType_consistent`).
3. **Affine (`𝒜`) tractable family and quadratic Gauss sums** (`Holant.Affine`): Boolean signatures
   with `𝔽₂`-affine support and `ZMod 4` quadratic phases, exact computable Gauss-sum evaluation
   (`evalAffineSum`, `evalAffineSum_eq`, `evalAffineSum_eq_zero_or_pow`), and tractable evaluation
   of arbitrary affine Holant grids (`SignatureGrid.holant_affine_eq_evalAffineSum`).
4. **Matchgate (`ℳ`) and holographic matchgate families** (`Holant.Matchgate`): the Matchgate
   Identities (`SatisfiesMGI`), parity and low-arity characterizations
   (`SatisfiesMGI.hasParity`, `satisfiesMGI_iff_hasParity_of_le_three`,
   `satisfiesMGI_symmetric_arity4_iff`), Pfaffian signatures (`pfaffian`, `pfaffianSig`,
   `matchgatePfaffianSig`), the Matchgate Realizability Theorem (`pfaffianSig_satisfiesMGI`,
   `matchgatePfaffianSig_satisfiesMGI`), and Hadamard matchgate realizability of equalities
   (`isHolographicMatchgate_hadamard_eqSig`).
5. **Gadgets and polynomial-interpolation reductions** (`Holant.Interpolation`): open `k`-port
   gadgets, the Gadget Replacement Theorem (`SignatureGrid.holant_replaceWithGadget`), series,
   parallel, and binary chain gadgets, unary weight interpolation
   (`SignatureGrid.holant_withUnaryParam_eq_lagrange`), and diagonalizable binary eigenvalue-chain
   interpolation (`SignatureGrid.holant_chain_interpolate`).

In addition to re-exporting all five submodules, this module provides:

* `Cslib.Complexity.Holant.IsTractableSig`: the unified predicate capturing the four canonical
  tractable Boolean Holant signature families (`𝒟`, `𝒫`, `𝒜`, and invertible holographic
  matchgates `M · ℳ`).
* **Holographic tractability transfer theorems** combining Valiant's Holant Theorem with the
  degenerate, affine, and Hadamard-matchgate solvers
  (`BipartiteSignatureGrid.holant_holographic_degenerate`,
  `BipartiteSignatureGrid.holant_holographic_affine`,
  `BipartiteSignatureGrid.holant_holographic_hadamard_matchgate`).
* **Strict separation theorems** proving that the four tractable classes `𝒟`, `𝒫`, `𝒜`, `ℳ` are
  genuinely distinct (`𝒟 ⊊ 𝒫`, `𝒟 ⊄ 𝒜`, `𝒜 ∩ ℳ ⊄ 𝒫`, `ℳ ⊄ 𝒜 ∪ 𝒫`, `𝒟 ∩ 𝒫 ∩ 𝒜 ⊄ ℳ`), and that the
  Matchgate Identities strictly refine the parity condition at arity `4`.
* **Worked non-vacuous examples**: counting perfect matchings on the 4-cycle `C₄`, an explicit
  Hadamard holographic matchgate reduction on bipartite `C₄`, and an explicit affine signature grid
  evaluated via the quadratic Gauss-sum algorithm over `ℂ`.
-/

@[expose] public section

namespace Cslib.Complexity.Holant

open Matrix Finset

/-! ### Unified tractable Holant signature class -/

/-- A Boolean signature belongs to the union of the four canonical tractable Holant signature
classes over a commutative ring `K` equipped with an imaginary unit `i : K` (`i ^ 2 = -1`):
degenerate (`𝒟`), product-type (`𝒫`), affine (`𝒜`), or holographic matchgate (`M · ℳ`) under an
invertible `2 × 2` basis matrix `M`. -/
def IsTractableSig {K : Type*} [CommRing K] (i : K) {k : ℕ}
    (f : Signature Bool K k) : Prop :=
  IsDegenerate f ∨ IsProductType f ∨ IsAffineSig i f ∨
    ∃ M : Matrix Bool Bool K, IsUnit M.det ∧ IsHolographicMatchgate M f

/-- Every matchgate signature (`SatisfiesMGI`) is tractable (taking the identity basis matrix). -/
theorem IsMatchgateSig.isTractableSig {K : Type*} [CommRing K] (i : K) {k : ℕ}
    {f : Signature Bool K k} (hf : IsMatchgateSig f) : IsTractableSig i f := by
  refine Or.inr (Or.inr (Or.inr ⟨1, ?_, ?_⟩))
  · simp
  · unfold IsHolographicMatchgate
    rwa [tensorAct_one]

/-- Every Pfaffian signature is tractable. -/
theorem isTractableSig_pfaffianSig {K : Type*} [CommRing K] (i : K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : IsTractableSig i (pfaffianSig A) :=
  IsMatchgateSig.isTractableSig i (pfaffianSig_satisfiesMGI A)

/-! ### Holographic tractability transfer theorems -/

namespace BipartiteSignatureGrid

/-- **Holographic transfer to degenerate grids**: over any field `K`, if an invertible matrix `M`
maps every left signature of `Ω` covariantly and every right signature contravariantly to
degenerate signatures, then `Ω.holant` equals the exact closed-form edge product. -/
theorem holant_holographic_degenerate {D K U W E : Type*} [Field K] [DecidableEq D]
    [Fintype U] [Fintype W] [Fintype E] [DecidableEq E] [Fintype D]
    (Ω : BipartiteSignatureGrid D K U W E) (M : Matrix D D K) (hM : M.det ≠ 0)
    (cL : U → K) (a : (u : U) → Fin (Ω.leftArity u) → D → K)
    (cR : W → K) (b : (w : W) → Fin (Ω.rightArity w) → D → K)
    (hL : ∀ u x, tensorAct M (Ω.leftSig u) x = cL u * tensorProd (a u) x)
    (hR : ∀ w x, tensorActRow (Ω.rightSig w) M⁻¹ x = cR w * tensorProd (b w) x) :
    Ω.holant =
      (∏ u : U, cL u) * (∏ w : W, cR w) *
        ∏ e : E, ∑ d : D,
          a (Ω.leftHalfEdge.symm e).1 (Ω.leftHalfEdge.symm e).2 d *
            b (Ω.rightHalfEdge.symm e).1 (Ω.rightHalfEdge.symm e).2 d := by
  rw [← Ω.holant_holographicTransform_field M hM]
  exact (Ω.holographicTransform M M⁻¹).holant_degenerate cL a cR b hL hR

/-- **Holographic transfer to affine grids**: over any field `K` with `i ^ 2 = -1`, if an
invertible basis matrix `M` transforms every left signature covariantly and every right signature
contravariantly into affine signatures, then `Ω.holant` reduces directly to the computable
quadratic Gauss-sum evaluator `evalAffineSum`. -/
theorem holant_holographic_affine {K U W E : Type*} [Field K] {i : K} (hi : i ^ 2 = -1)
    [Fintype U] [Fintype W] [Fintype E] [DecidableEq E] {m : ℕ}
    (eIdx : E ≃ Fin m) (Ω : BipartiteSignatureGrid Bool K U W E)
    (M : Matrix Bool Bool K) (hM : M.det ≠ 0)
    (scaleL : U → K) (eqsL : (u : U) → List (AffineConstraint (Ω.leftArity u)))
    (QL : (u : U) → QuadPhase (Ω.leftArity u))
    (scaleR : W → K) (eqsR : (w : W) → List (AffineConstraint (Ω.rightArity w)))
    (QR : (w : W) → QuadPhase (Ω.rightArity w))
    (hL : ∀ u x, tensorAct M (Ω.leftSig u) x = affineEval i (scaleL u) (eqsL u) (QL u) x)
    (hR : ∀ w x, tensorActRow (Ω.rightSig w) M⁻¹ x = affineEval i (scaleR w) (eqsR w) (QR w) x) :
    let Ω' := (Ω.holographicTransform M M⁻¹).toSignatureGrid
    let eqs : (v : U ⊕ W) → List (AffineConstraint (Ω'.arity v)) := Sum.rec eqsL eqsR
    let Q : (v : U ⊕ W) → QuadPhase (Ω'.arity v) := Sum.rec QL QR
    let vList : List (U ⊕ W) := Finset.univ.toList
    let globalEqs : List (AffineConstraint m) :=
      vList.flatMap fun v => (eqs v).map (AffineConstraint.pullback (eIdx ∘ Ω'.incident v))
    let globalQ : QuadPhase m :=
      vList.foldl (fun acc v => acc.add ((Q v).pullback (eIdx ∘ Ω'.incident v))) (QuadPhase.zero m)
    Ω.holant = (∏ u : U, scaleL u) * (∏ w : W, scaleR w) * evalAffineSum i m globalEqs globalQ := by
  intro Ω' eqs Q vList globalEqs globalQ
  have htr : Ω.holant = Ω'.holant := by
    rw [← Ω.holant_holographicTransform_field M hM, BipartiteSignatureGrid.holant_toSignatureGrid]
  rw [htr]
  have haff : ∀ (v : U ⊕ W) (x : Fin (Ω'.arity v) → Bool),
      Ω'.sig v x = affineEval i (Sum.elim scaleL scaleR v) (eqs v) (Q v) x := by
    intro v x
    cases v with
    | inl u => exact hL u x
    | inr w => exact hR w x
  have heval := SignatureGrid.holant_affine_eq_evalAffineSum hi eIdx Ω'
    (Sum.elim scaleL scaleR) eqs Q haff
  rw [heval, Fintype.prod_sum_type]
  rfl

/-- **Hadamard holographic reduction to matchgate grids**: over any field `K` of characteristic not
`2`, if a bipartite grid `Ω` has left signatures equal to `=_k` (`k ≥ 1`) and every right signature
maps into `ℳ` (`SatisfiesMGI`) under `(2⁻¹ • H)^{⊗ d}`, then the Hadamard holographic transform
preserves `Ω.holant` and places every left and right signature into `ℳ`. -/
theorem holant_holographic_hadamard_matchgate {K U W E : Type*} [Field K]
    [Fintype U] [Fintype W] [Fintype E] [DecidableEq E] (h2 : (2 : K) ≠ 0)
    (Ω : BipartiteSignatureGrid Bool K U W E)
    (harity : ∀ u : U, 1 ≤ Ω.leftArity u)
    (hleft : ∀ u : U, Ω.leftSig u = eqSig (Ω.leftArity u))
    (hright : ∀ w : W, SatisfiesMGI (tensorActRow (Ω.rightSig w) ((2⁻¹ : K) • hadamardMatrix))) :
    let Ω' := Ω.holographicTransform hadamardMatrix ((2⁻¹ : K) • hadamardMatrix)
    Ω'.holant = Ω.holant ∧
      (∀ u : U, SatisfiesMGI (Ω'.leftSig u)) ∧
      (∀ w : W, SatisfiesMGI (Ω'.rightSig w)) := by
  intro Ω'
  refine ⟨Ω.holant_holographicTransform (hadamardMatrix_mul_inv_smul h2), ?_, hright⟩
  intro u
  change SatisfiesMGI (tensorAct hadamardMatrix (Ω.leftSig u))
  rw [hleft u, tensorAct_hadamard_eqSig (harity u)]
  exact (satisfiesMGI_evenParitySig (K := K) (Ω.leftArity u)).smul 2

end BipartiteSignatureGrid

/-! ### Strict containments and pairwise separations of `𝒟`, `𝒫`, `𝒜`, `ℳ` -/

/-- Binary equality `=_2` is not degenerate over any field (witnessing `𝒟 ⊊ 𝒫`, since
`isProductType_eqSig 2` places `=_2` in `𝒫`). -/
theorem not_isDegenerate_eqSig_two {K : Type*} [Field K] :
    ¬ IsDegenerate (eqSig (D := Bool) (K := K) 2) := by
  rw [isDegenerate_binary_iff_det_eq_zero, det_bool]
  have h00 : toMatrix (eqSig (D := Bool) (K := K) 2) false false = 1 := by
    simp only [toMatrix, Matrix.of_apply, eqSig]
    exact ite_eq_left_of_eq_true _ _ (eq_true fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  have h11 : toMatrix (eqSig (D := Bool) (K := K) 2) true true = 1 := by
    simp only [toMatrix, Matrix.of_apply, eqSig]
    exact ite_eq_left_of_eq_true _ _ (eq_true fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  have h01 : toMatrix (eqSig (D := Bool) (K := K) 2) false true = 0 := by
    simp only [toMatrix, Matrix.of_apply, eqSig]
    refine ite_eq_right_of_eq_false _ _ (eq_false fun h => ?_)
    have h' := h 0 1
    simp at h'
  have h10 : toMatrix (eqSig (D := Bool) (K := K) 2) true false = 0 := by
    simp only [toMatrix, Matrix.of_apply, eqSig]
    refine ite_eq_right_of_eq_false _ _ (eq_false fun h => ?_)
    have h' := h 0 1
    simp at h'
  rw [h00, h11, h01, h10]
  simp

/-- The unary signature `[1, 2]` over `ℂ` is degenerate (hence product-type) yet not affine,
witnessing `𝒟 ⊄ 𝒜` and `𝒫 ⊄ 𝒜`. -/
theorem isProductType_not_isAffineSig_complex :
    IsDegenerate (unarySig (1 : ℂ) 2) ∧
      IsProductType (unarySig (1 : ℂ) 2) ∧
      ¬ IsAffineSig Complex.I (unarySig (1 : ℂ) 2) := by
  refine ⟨isDegenerate_unary _, (isDegenerate_unary _).isProductType, fun haff => ?_⟩
  have hnorm := isAffineSig_complex_norm_eq haff
    (x := fun _ => false) (y := fun _ => true)
    (by simp [unarySig]) (by simp [unarySig])
  simp only [unarySig, Bool.false_eq_true, ↓reduceIte] at hnorm
  have h1 : ‖(1 : ℂ)‖ = 1 := by simp [Complex.norm_def]
  rw [h1] at hnorm
  norm_num at hnorm

/-- Over any nontrivial commutative semiring, the ternary even-parity signature `EVEN₃` is not of
product type (`𝒜 ∩ ℳ ⊄ 𝒫`). -/
theorem not_isProductType_evenParitySig_three {K : Type*} [CommSemiring K] [Nontrivial K] :
    ¬ IsProductType (evenParitySig (K := K) 3) := by
  rintro ⟨scale, u, eqs, heq⟩
  let x0 : Fin 3 → Bool := ![false, false, false]
  let x1 : Fin 3 → Bool := ![false, true, true]
  let x2 : Fin 3 → Bool := ![true, false, true]
  let x3 : Fin 3 → Bool := ![true, true, false]
  have holds_of_even : ∀ x : Fin 3 → Bool, Even (hammingWeight x) → ∀ c ∈ eqs, c.Holds x := by
    intro x hx
    have hfx : evenParitySig (K := K) 3 x = 1 := by simp [evenParitySig, hx]
    rw [heq x] at hfx
    by_contra hnot
    simp only [prodTypeEval, ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hfx
    exact one_ne_zero hfx.symm
  have h0 : ∀ c ∈ eqs, c.Holds x0 := holds_of_even x0 (by decide)
  have h1 : ∀ c ∈ eqs, c.Holds x1 := holds_of_even x1 (by decide)
  have h2 : ∀ c ∈ eqs, c.Holds x2 := holds_of_even x2 (by decide)
  have h3 : ∀ c ∈ eqs, c.Holds x3 := holds_of_even x3 (by decide)
  -- No nontrivial signed-equality constraint holds on all four points of `EVEN₃`.
  have hall : ∀ c ∈ eqs, ∀ x : Fin 3 → Bool, c.Holds x := by
    intro c hc x
    have hc0 := h0 c hc
    have hc1 := h1 c hc
    have hc2 := h2 c hc
    have hc3 := h3 c hc
    rcases c with ⟨lhs, rhs, par⟩
    simp only [SignedEqConstraint.Holds] at hc0 hc1 hc2 hc3 ⊢
    fin_cases lhs <;> fin_cases rhs <;> cases par
    · exact Bool.xor_self _
    · simp [x0] at hc0
    · simp [x1] at hc1
    · simp [x0] at hc0
    · simp [x1] at hc1
    · simp [x0] at hc0
    · simp [x1] at hc1
    · simp [x0] at hc0
    · exact Bool.xor_self _
    · simp [x0] at hc0
    · simp [x2] at hc2
    · simp [x0] at hc0
    · simp [x1] at hc1
    · simp [x0] at hc0
    · simp [x2] at hc2
    · simp [x0] at hc0
    · exact Bool.xor_self _
    · simp [x0] at hc0
  have hprod : ∀ x : Fin 3 → Bool,
      evenParitySig (K := K) 3 x = scale * ∏ i : Fin 3, u i (x i) := fun x => by
    rw [heq x]
    simp only [prodTypeEval, ite_eq_left_of_eq_true _ _ (eq_true fun c hc => hall c hc x)]
  have hf000 : evenParitySig (K := K) 3 ![false, false, false] = 1 := by
    have : Even (hammingWeight ![false, false, false]) := by decide
    simp [evenParitySig, this]
  have hf110 : evenParitySig (K := K) 3 ![true, true, false] = 1 := by
    have : Even (hammingWeight ![true, true, false]) := by decide
    simp [evenParitySig, this]
  have hf010 : evenParitySig (K := K) 3 ![false, true, false] = 0 := by
    have : ¬ Even (hammingWeight ![false, true, false]) := by decide
    simp [evenParitySig, this]
  have hf100 : evenParitySig (K := K) 3 ![true, false, false] = 0 := by
    have : ¬ Even (hammingWeight ![true, false, false]) := by decide
    simp [evenParitySig, this]
  have hcontra : (1 : K) = 0 := by
    calc (1 : K)
        = evenParitySig (K := K) 3 ![false, false, false] *
            evenParitySig (K := K) 3 ![true, true, false] := by rw [hf000, hf110, mul_one]
      _ = (scale * ∏ i : Fin 3, u i (![false, false, false] i)) *
            (scale * ∏ i : Fin 3, u i (![true, true, false] i)) := by rw [hprod, hprod]
      _ = (scale * ∏ i : Fin 3, u i (![false, true, false] i)) *
            (scale * ∏ i : Fin 3, u i (![true, false, false] i)) := by
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          ring
      _ = evenParitySig (K := K) 3 ![false, true, false] *
            evenParitySig (K := K) 3 ![true, false, false] := by rw [← hprod, ← hprod]
      _ = 0 := by rw [hf010, hf100, mul_zero]
  exact one_ne_zero hcontra

/-- The ternary even-parity signature `EVEN₃` belongs to `𝒜 ∩ ℳ` while lying outside `𝒫`. -/
theorem evenParitySig_three_in_A_M_not_P :
    IsAffineSig Complex.I (evenParitySig (K := ℂ) 3) ∧
      IsMatchgateSig (evenParitySig (K := ℂ) 3) ∧
      ¬ IsProductType (evenParitySig (K := ℂ) 3) :=
  ⟨isAffineSig_evenParitySig Complex.I 3,
   satisfiesMGI_evenParitySig 3,
   not_isProductType_evenParitySig_three⟩

/-- The 4-ary Pfaffian signature of the constant matrix `2` over `ℂ` (`[1, 0, 2, 0, 4]`) is a
matchgate signature that is neither affine nor of product type, witnessing `ℳ ⊄ 𝒜 ∪ 𝒫`. -/
theorem pfaffianSig_const_two_separates_matchgate_complex :
    let f : Signature Bool ℂ 4 := pfaffianSig (Matrix.of fun _ _ : Fin 4 => (2 : ℂ))
    IsMatchgateSig f ∧ ¬ IsAffineSig Complex.I f ∧ ¬ IsProductType f := by
  intro f
  have hfeq : f = symmetricSig 4 ![(1 : ℂ), 0, 2, 0, 4] := by
    have h := pfaffianSig_const_fin4 (2 : ℂ)
    have h4 : (2 : ℂ) ^ 2 = 4 := by norm_num
    simpa only [f, h4] using h
  refine ⟨pfaffianSig_satisfiesMGI _, ?_, ?_⟩
  · intro haff
    rw [hfeq] at haff
    have hnorm := isAffineSig_complex_norm_eq haff
      (x := ![false, false, false, false]) (y := ![true, true, false, false])
      (by
        have hw : hammingWeight ![false, false, false, false] = 0 := by decide
        simp [symmetricSig, hw])
      (by
        have hw : hammingWeight ![true, true, false, false] = 2 := by decide
        simp [symmetricSig, hw])
    have hw0 : hammingWeight ![false, false, false, false] = 0 := by decide
    have hw2 : hammingWeight ![true, true, false, false] = 2 := by decide
    simp only [symmetricSig, hw0, hw2] at hnorm
    change ‖(1 : ℂ)‖ = ‖(2 : ℂ)‖ at hnorm
    have h1 : ‖(1 : ℂ)‖ = 1 := by simp [Complex.norm_def]
    rw [h1] at hnorm
    norm_num at hnorm
  · rw [hfeq]
    rintro ⟨scale, u, eqs, heq⟩
    let s : Signature Bool ℂ 4 := symmetricSig 4 ![(1 : ℂ), 0, 2, 0, 4]
    have holds_of_ne : ∀ x : Fin 4 → Bool, s x ≠ 0 → ∀ c ∈ eqs, c.Holds x := by
      intro x hx
      dsimp only [s] at hx
      rw [heq x] at hx
      by_contra hnot
      simp only [prodTypeEval, ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hx
      exact hx rfl
    let x0 : Fin 4 → Bool := ![false, false, false, false]
    let x1 : Fin 4 → Bool := ![true, true, false, false]
    let x2 : Fin 4 → Bool := ![true, false, true, false]
    have h0 : ∀ c ∈ eqs, c.Holds x0 := holds_of_ne x0 (by
      have hw : hammingWeight x0 = 0 := by decide
      simp [s, symmetricSig, hw])
    have h1 : ∀ c ∈ eqs, c.Holds x1 := holds_of_ne x1 (by
      have hw : hammingWeight x1 = 2 := by decide
      simp [s, symmetricSig, hw])
    have h2 : ∀ c ∈ eqs, c.Holds x2 := holds_of_ne x2 (by
      have hw : hammingWeight x2 = 2 := by decide
      simp [s, symmetricSig, hw])
    have hall : ∀ c ∈ eqs, ∀ x : Fin 4 → Bool, c.Holds x := by
      intro c hc x
      have hc0 := h0 c hc; have hc1 := h1 c hc; have hc2 := h2 c hc
      rcases c with ⟨lhs, rhs, par⟩
      simp only [SignedEqConstraint.Holds] at hc0 hc1 hc2 ⊢
      fin_cases lhs <;> fin_cases rhs <;> cases par
      all_goals first
        | exact Bool.xor_self _
        | exact absurd hc0 (by decide)
        | exact absurd hc1 (by decide)
        | exact absurd hc2 (by decide)
    have hprod : ∀ x : Fin 4 → Bool, s x = scale * ∏ i : Fin 4, u i (x i) := fun x => by
      dsimp only [s]
      rw [heq x]
      simp only [prodTypeEval, ite_eq_left_of_eq_true _ _ (eq_true fun c hc => hall c hc x)]
    have hs0000 : s ![false, false, false, false] = 1 := by
      have hw : hammingWeight ![false, false, false, false] = 0 := by decide
      simp [s, symmetricSig, hw]
    have hs1100 : s ![true, true, false, false] = 2 := by
      have hw : hammingWeight ![true, true, false, false] = 2 := by decide
      simp [s, symmetricSig, hw]
    have hs1000 : s ![true, false, false, false] = 0 := by
      have hw : hammingWeight ![true, false, false, false] = 1 := by decide
      simp [s, symmetricSig, hw]
    have hs0100 : s ![false, true, false, false] = 0 := by
      have hw : hammingWeight ![false, true, false, false] = 1 := by decide
      simp [s, symmetricSig, hw]
    have hcontra : (2 : ℂ) = 0 := by
      calc (2 : ℂ)
          = s ![false, false, false, false] * s ![true, true, false, false] := by
            rw [hs0000, hs1100, one_mul]
        _ = (scale * ∏ i : Fin 4, u i (![false, false, false, false] i)) *
              (scale * ∏ i : Fin 4, u i (![true, true, false, false] i)) := by rw [hprod, hprod]
        _ = (scale * ∏ i : Fin 4, u i (![true, false, false, false] i)) *
              (scale * ∏ i : Fin 4, u i (![false, true, false, false] i)) := by
            simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            ring
        _ = s ![true, false, false, false] * s ![false, true, false, false] := by
            rw [← hprod, ← hprod]
        _ = 0 := by rw [hs1000, hs0100, mul_zero]
    norm_num at hcontra

/-- Over any integral domain, the constant unary signature `[1, 1]` violates the Matchgate
Identities (via the parity condition). -/
theorem not_satisfiesMGI_unarySig_one_one {K : Type*} [CommRing K] [IsDomain K] :
    ¬ SatisfiesMGI (unarySig (1 : K) 1) := by
  intro hmgi
  have hpar := hmgi.hasParity (x := fun _ => false) (y := fun _ => true)
    (by simp [unarySig]) (by simp [unarySig])
  have hw0 : Even (hammingWeight (fun _ : Fin 1 => false)) := by decide
  have hw1 : ¬ Even (hammingWeight (fun _ : Fin 1 => true)) := by decide
  exact hw1 (hpar.mp hw0)

/-- The unary signature `[1, 1]` over `ℂ` belongs to `𝒟 ∩ 𝒫 ∩ 𝒜` while lying outside `ℳ`. -/
theorem unarySig_one_one_in_D_P_A_not_M :
    IsDegenerate (unarySig (1 : ℂ) 1) ∧
      IsProductType (unarySig (1 : ℂ) 1) ∧
      IsAffineSig Complex.I (unarySig (1 : ℂ) 1) ∧
      ¬ IsMatchgateSig (unarySig (1 : ℂ) 1) := by
  refine ⟨isDegenerate_unary _, (isDegenerate_unary _).isProductType, ?_,
    not_satisfiesMGI_unarySig_one_one⟩
  simpa using isAffineSig_unary_powI Complex.I (1 : ℂ) 0

/-- At arity `4` over any nontrivial commutative ring, the Matchgate Identities are strictly
stronger than the parity condition: `[1, 0, 1, 0, 2]` satisfies `HasParity` but fails
`SatisfiesMGI`. -/
theorem hasParity_not_satisfiesMGI_arity4 {K : Type*} [CommRing K] [Nontrivial K] :
    HasParity (symmetricSig 4 ![(1 : K), 0, 1, 0, 2]) ∧
      ¬ SatisfiesMGI (symmetricSig 4 ![(1 : K), 0, 1, 0, 2]) := by
  constructor
  · intro x y hx hy
    have hev_of_ne : ∀ z : Fin 4 → Bool,
        symmetricSig 4 ![(1 : K), 0, 1, 0, 2] z ≠ 0 → Even (hammingWeight z) := by
      intro z hz
      have hle := hammingWeight_le z
      have hcases : hammingWeight z = 0 ∨ hammingWeight z = 1 ∨ hammingWeight z = 2 ∨
          hammingWeight z = 3 ∨ hammingWeight z = 4 := by omega
      rcases hcases with h | h | h | h | h
      · rw [h]; decide
      · exfalso; apply hz; simp [symmetricSig, h]
      · rw [h]; decide
      · exfalso; apply hz; simp [symmetricSig, h]
      · rw [h]; decide
    exact ⟨fun _ => hev_of_ne y hy, fun _ => hev_of_ne x hx⟩
  · rw [satisfiesMGI_symmetric_arity4_iff]
    intro heq
    have h10 : (1 : K) = 0 := by
      have : (1 : K) * 2 - 1 ^ 2 = 0 := sub_eq_zero.mpr heq
      calc (1 : K) = 1 * 2 - 1 ^ 2 := by ring
        _ = 0 := this
    exact one_ne_zero h10

/-! ### Worked non-vacuous counting examples -/

/-- The 4-cycle `C₄` equipped with `exactOneSig 2` at every vertex, whose Holant partition function
counts the perfect matchings of `C₄`. -/
def c4PerfectMatchingGrid : SignatureGrid Bool ℚ (Fin 4) (Fin 4) where
  arity _ := 2
  incident v i := if i = 0 then v else v + 1
  sig _ := exactOneSig 2

/-- The 4-cycle `C₄` has exactly `2` perfect matchings. -/
theorem holant_c4PerfectMatchingGrid : c4PerfectMatchingGrid.holant = 2 := by
  let σA : Fin 4 → Bool := ![true, false, true, false]
  let σB : Fin 4 → Bool := ![false, true, false, true]
  have hwt : ∀ σ : Fin 4 → Bool,
      c4PerfectMatchingGrid.assignmentWeight σ = if σ = σA ∨ σ = σB then 1 else 0 := by
    intro σ
    have hσ : σ = ![σ 0, σ 1, σ 2, σ 3] := by funext i; fin_cases i <;> rfl
    have hA_iff : (σ = σA) ↔ (σ 0 = true ∧ σ 1 = false ∧ σ 2 = true ∧ σ 3 = false) := by
      constructor
      · intro h; subst h; decide
      · rintro ⟨h0, h1, h2, h3⟩; funext i; fin_cases i <;> assumption
    have hB_iff : (σ = σB) ↔ (σ 0 = false ∧ σ 1 = true ∧ σ 2 = false ∧ σ 3 = true) := by
      constructor
      · intro h; subst h; decide
      · rintro ⟨h0, h1, h2, h3⟩; funext i; fin_cases i <;> assumption
    simp only [hA_iff, hB_iff, SignatureGrid.assignmentWeight, c4PerfectMatchingGrid,
      Fin.prod_univ_four]
    have hval : ∀ a b : Bool,
        exactOneSig (K := ℚ) 2 (fun i : Fin 2 => if i = 0 then a else b) =
          if a != b then 1 else 0 := by
      intro a b; cases a <;> cases b <;> decide
    change (exactOneSig (K := ℚ) 2 (fun i : Fin 2 => if i = 0 then σ 0 else σ 1)) *
        (exactOneSig (K := ℚ) 2 (fun i : Fin 2 => if i = 0 then σ 1 else σ 2)) *
        (exactOneSig (K := ℚ) 2 (fun i : Fin 2 => if i = 0 then σ 2 else σ 3)) *
        (exactOneSig (K := ℚ) 2 (fun i : Fin 2 => if i = 0 then σ 3 else σ 0)) = _
    rw [hval, hval, hval, hval]
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;> norm_num
  have hne : σA ≠ σB := by decide
  simp only [SignatureGrid.holant, hwt]
  rw [Finset.sum_eq_add σA σB hne
    (fun σ _ ⟨hA, hB⟩ => by simp [hA, hB])
    (fun h => (h (Finset.mem_univ _)).elim)
    (fun h => (h (Finset.mem_univ _)).elim)]
  norm_num

/-- Concrete bipartite 4-cycle over `ℚ` with left equality signatures `=_2` and right
exactly-one (`≠_2`) signatures. -/
def c4BipartiteGrid : BipartiteSignatureGrid Bool ℚ (Fin 2) (Fin 2) (Fin 4) where
  leftArity _ := 2
  rightArity _ := 2
  leftHalfEdge :=
    { toFun p := match p.1, p.2 with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => 2
        | 1, 1 => 3
      invFun e := match e with
        | 0 => ⟨0, 0⟩
        | 1 => ⟨0, 1⟩
        | 2 => ⟨1, 0⟩
        | 3 => ⟨1, 1⟩
      left_inv := fun ⟨u, i⟩ => by fin_cases u <;> fin_cases i <;> rfl
      right_inv := fun e => by fin_cases e <;> rfl }
  rightHalfEdge :=
    { toFun p := match p.1, p.2 with
        | 0, 0 => 1
        | 0, 1 => 2
        | 1, 0 => 3
        | 1, 1 => 0
      invFun e := match e with
        | 0 => ⟨1, 1⟩
        | 1 => ⟨0, 0⟩
        | 2 => ⟨0, 1⟩
        | 3 => ⟨1, 0⟩
      left_inv := fun ⟨w, j⟩ => by fin_cases w <;> fin_cases j <;> rfl
      right_inv := fun e => by fin_cases e <;> rfl }
  leftSig _ := eqSig 2
  rightSig _ := exactOneSig 2

/-- End-to-end non-vacuous demonstration of Valiant's Hadamard holographic matchgate reduction:
`c4BipartiteGrid` has `Holant = 2` and transforms under `(H, 2⁻¹ • H)` into a bipartite grid whose
left and right signatures all satisfy the Matchgate Identities with the exact same partition
function `2`. -/
theorem holant_c4BipartiteGrid_hadamard_matchgate :
    let Ω' := c4BipartiteGrid.holographicTransform hadamardMatrix ((2⁻¹ : ℚ) • hadamardMatrix)
    c4BipartiteGrid.holant = 2 ∧
      Ω'.holant = 2 ∧
      (∀ u : Fin 2, SatisfiesMGI (Ω'.leftSig u)) ∧
      (∀ w : Fin 2, SatisfiesMGI (Ω'.rightSig w)) := by
  intro Ω'
  have hrightMGI : ∀ w : Fin 2,
      SatisfiesMGI (tensorActRow (c4BipartiteGrid.rightSig w) ((2⁻¹ : ℚ) • hadamardMatrix)) := by
    intro w
    change SatisfiesMGI (tensorActRow (exactOneSig (K := ℚ) 2) ((2⁻¹ : ℚ) • hadamardMatrix))
    rw [satisfiesMGI_iff_hasParity_of_le_three (show 2 ≤ 3 by decide)]
    have hdiag : ∀ x : Fin 2 → Bool,
        tensorActRow (exactOneSig (K := ℚ) 2) ((2⁻¹ : ℚ) • hadamardMatrix) x =
          match x 0, x 1 with
          | false, false => (1 / 2 : ℚ)
          | false, true => 0
          | true, false => 0
          | true, true => -(1 / 2 : ℚ) := by
      intro x
      simp only [tensorActRow]
      let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun y := (y 0, y 1)
          invFun p := ![p.1, p.2]
          left_inv y := by funext i; fin_cases i <;> rfl
          right_inv _ := rfl }
      rw [Fintype.sum_equiv e2 _ (fun p =>
          exactOneSig (K := ℚ) 2 ![p.1, p.2] *
            (((2⁻¹ : ℚ) • hadamardMatrix) p.1 (x 0) * ((2⁻¹ : ℚ) • hadamardMatrix) p.2 (x 1)))
        (fun y => by
          have hy : ![y 0, y 1] = y := by funext i; fin_cases i <;> rfl
          rw [Fin.prod_univ_two]
          change exactOneSig (K := ℚ) 2 y *
              (((2⁻¹ : ℚ) • hadamardMatrix) (y 0) (x 0) *
                ((2⁻¹ : ℚ) • hadamardMatrix) (y 1) (x 1)) =
            exactOneSig (K := ℚ) 2 ![y 0, y 1] *
              (((2⁻¹ : ℚ) • hadamardMatrix) (y 0) (x 0) *
                ((2⁻¹ : ℚ) • hadamardMatrix) (y 1) (x 1))
          rw [hy])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      have h00 : exactOneSig (K := ℚ) 2 ![false, false] = 0 := by decide
      have h01 : exactOneSig (K := ℚ) 2 ![false, true] = 1 := by decide
      have h10 : exactOneSig (K := ℚ) 2 ![true, false] = 1 := by decide
      have h11 : exactOneSig (K := ℚ) 2 ![true, true] = 0 := by decide
      rw [h00, h01, h10, h11]
      cases x 0 <;> cases x 1 <;> norm_num [hadamardMatrix]
    intro x y hx hy
    change tensorActRow (exactOneSig (K := ℚ) 2) ((2⁻¹ : ℚ) • hadamardMatrix) x ≠ 0 at hx
    change tensorActRow (exactOneSig (K := ℚ) 2) ((2⁻¹ : ℚ) • hadamardMatrix) y ≠ 0 at hy
    rw [hdiag x] at hx
    rw [hdiag y] at hy
    have hev : ∀ z : Fin 2 → Bool,
        (match z 0, z 1 with
          | false, false => (1 / 2 : ℚ)
          | false, true => 0
          | true, false => 0
          | true, true => -(1 / 2 : ℚ)) ≠ 0 → Even (hammingWeight z) := by
      intro z hz
      have hzeq : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
      rw [hzeq]
      cases h0 : z 0 <;> cases h1 : z 1
      · decide
      · simp [h0, h1] at hz
      · simp [h0, h1] at hz
      · decide
    exact ⟨fun _ => hev y hy, fun _ => hev x hx⟩
  have htr := BipartiteSignatureGrid.holant_holographic_hadamard_matchgate
    (by norm_num : (2 : ℚ) ≠ 0) c4BipartiteGrid (fun _ => show 1 ≤ 2 by decide) (fun _ => rfl)
    hrightMGI
  have hval : c4BipartiteGrid.holant = 2 := by
    let σA : Fin 4 → Bool := ![false, false, true, true]
    let σB : Fin 4 → Bool := ![true, true, false, false]
    have hterm : ∀ σ : Fin 4 → Bool,
        (∏ u : Fin 2, c4BipartiteGrid.leftSig u
            (fun i => σ (c4BipartiteGrid.leftHalfEdge ⟨u, i⟩))) *
          (∏ w : Fin 2, c4BipartiteGrid.rightSig w
            (fun j => σ (c4BipartiteGrid.rightHalfEdge ⟨w, j⟩))) =
        if σ = σA ∨ σ = σB then 1 else 0 := by
      intro σ
      have hA_iff : (σ = σA) ↔ (σ 0 = false ∧ σ 1 = false ∧ σ 2 = true ∧ σ 3 = true) := by
        constructor
        · intro h; subst h; decide
        · rintro ⟨h0, h1, h2, h3⟩; funext i; fin_cases i <;> assumption
      have hB_iff : (σ = σB) ↔ (σ 0 = true ∧ σ 1 = true ∧ σ 2 = false ∧ σ 3 = false) := by
        constructor
        · intro h; subst h; decide
        · rintro ⟨h0, h1, h2, h3⟩; funext i; fin_cases i <;> assumption
      simp only [hA_iff, hB_iff, Fin.prod_univ_two, c4BipartiteGrid]
      have heq_fn : ∀ a b : Bool,
          eqSig (D := Bool) (K := ℚ) 2 ![a, b] = if a = b then 1 else 0 := by
        intro a b; cases a <;> cases b <;> decide
      have hex_fn : ∀ a b : Bool,
          exactOneSig (K := ℚ) 2 ![a, b] = if a != b then 1 else 0 := by
        intro a b; cases a <;> cases b <;> decide
      have hf1 : (fun i : Fin 2 => σ (match (0 : Fin 2), i with
          | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 3)) = ![σ 0, σ 1] := by
        funext i; fin_cases i <;> rfl
      have hf2 : (fun i : Fin 2 => σ (match (1 : Fin 2), i with
          | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 3)) = ![σ 2, σ 3] := by
        funext i; fin_cases i <;> rfl
      have hf3 : (fun j : Fin 2 => σ (match (0 : Fin 2), j with
          | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 0)) = ![σ 1, σ 2] := by
        funext j; fin_cases j <;> rfl
      have hf4 : (fun j : Fin 2 => σ (match (1 : Fin 2), j with
          | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 0)) = ![σ 3, σ 0] := by
        funext j; fin_cases j <;> rfl
      change (eqSig (D := Bool) (K := ℚ) 2 (fun i : Fin 2 => σ (match (0 : Fin 2), i with
            | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 3)) *
          eqSig (D := Bool) (K := ℚ) 2 (fun i : Fin 2 => σ (match (1 : Fin 2), i with
            | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 3))) *
          (exactOneSig (K := ℚ) 2 (fun j : Fin 2 => σ (match (0 : Fin 2), j with
            | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 0)) *
          exactOneSig (K := ℚ) 2 (fun j : Fin 2 => σ (match (1 : Fin 2), j with
            | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 0))) = _
      rw [hf1, hf2, hf3, hf4, heq_fn, heq_fn, hex_fn, hex_fn]
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;> norm_num
    have hne : σA ≠ σB := by decide
    simp only [BipartiteSignatureGrid.holant, hterm]
    rw [Finset.sum_eq_add σA σB hne
      (fun σ _ ⟨hA, hB⟩ => by simp [hA, hB])
      (fun h => (h (Finset.mem_univ _)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)]
    norm_num
  exact ⟨hval, htr.1.trans hval, htr.2.1, htr.2.2⟩

/-- A concrete 2-edge, 3-vertex complex affine signature grid combining `EVEN₂`, `[1, i]`, and
`[1, 1]`. -/
def concreteAffineGrid : SignatureGrid Bool ℂ (Fin 3) (Fin 2) where
  arity
    | 0 => 2
    | 1 => 1
    | 2 => 1
  incident
    | 0 => fun i => i
    | 1 => fun _ => 0
    | 2 => fun _ => 1
  sig
    | 0 => evenParitySig 2
    | 1 => unarySig 1 Complex.I
    | 2 => unarySig 1 1

/-- End-to-end non-vacuous evaluation of `concreteAffineGrid` via the quadratic Gauss-sum solver
`evalAffineSum`: both the partition function and the computable Gauss-sum formula evaluate to
`1 + Complex.I`. -/
theorem holant_concreteAffineGrid :
    concreteAffineGrid.holant = 1 + Complex.I ∧
      evalAffineSum Complex.I 2 [⟨fun _ => true, false⟩]
        ⟨0, ![1, 0], fun _ _ => false⟩ = 1 + Complex.I := by
  have hev : evalAffineSum Complex.I 2 [⟨fun _ => true, false⟩]
      ⟨0, ![1, 0], fun _ _ => false⟩ = 1 + Complex.I := by
    rw [evalAffineSum_eq Complex.I_sq]
    unfold affineSum
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun y := (y 0, y 1)
        invFun p := ![p.1, p.2]
        left_inv y := by funext i; fin_cases i <;> rfl
        right_inv _ := rfl }
    rw [Fintype.sum_equiv e2 _ (fun p =>
        if ∀ c ∈ ([⟨fun _ => true, false⟩] : List (AffineConstraint 2)), c.Holds ![p.1, p.2] then
          powI Complex.I ((⟨0, ![1, 0], fun _ _ => false⟩ : QuadPhase 2).eval ![p.1, p.2]) else 0)
      (fun y => by
        have hy : ![y 0, y 1] = y := by funext i; fin_cases i <;> rfl
        change (if ∀ e ∈ ([⟨fun _ => true, false⟩] : List (AffineConstraint 2)), e.Holds y then
            powI Complex.I ((⟨0, ![1, 0], fun _ _ => false⟩ : QuadPhase 2).eval y) else 0) =
          if ∀ c ∈ ([⟨fun _ => true, false⟩] : List (AffineConstraint 2)), c.Holds ![y 0, y 1] then
            powI Complex.I ((⟨0, ![1, 0], fun _ _ => false⟩ : QuadPhase 2).eval ![y 0, y 1]) else 0
        rw [hy])]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hFF : (⟨fun _ => true, false⟩ : AffineConstraint 2).Holds ![false, false] := by decide
    have hFT : ¬ (⟨fun _ => true, false⟩ : AffineConstraint 2).Holds ![false, true] := by decide
    have hTF : ¬ (⟨fun _ => true, false⟩ : AffineConstraint 2).Holds ![true, false] := by decide
    have hTT : (⟨fun _ => true, false⟩ : AffineConstraint 2).Holds ![true, true] := by decide
    have hqFF : (⟨0, ![1, 0], fun _ _ => false⟩ : QuadPhase 2).eval ![false, false] = 0 := by decide
    have hqTT : (⟨0, ![1, 0], fun _ _ => false⟩ : QuadPhase 2).eval ![true, true] = 1 := by decide
    simp [hFF, hFT, hTF, hTT, hqFF, hqTT]
    ring
  have hhol : concreteAffineGrid.holant = 1 + Complex.I := by
    simp only [SignatureGrid.holant, SignatureGrid.assignmentWeight, concreteAffineGrid,
      Fin.prod_univ_three]
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun y := (y 0, y 1)
        invFun p := ![p.1, p.2]
        left_inv y := by funext i; fin_cases i <;> rfl
        right_inv _ := rfl }
    rw [Fintype.sum_equiv e2 _ (fun p =>
        evenParitySig (K := ℂ) 2 ![p.1, p.2] *
          unarySig (1 : ℂ) Complex.I (fun _ => p.1) *
          unarySig (1 : ℂ) 1 (fun _ => p.2))
      (fun σ => by
        have hσ : ![σ 0, σ 1] = σ := by funext i; fin_cases i <;> rfl
        change evenParitySig (K := ℂ) 2 σ *
            unarySig (1 : ℂ) Complex.I (fun _ => σ 0) *
            unarySig (1 : ℂ) 1 (fun _ => σ 1) =
          evenParitySig (K := ℂ) 2 ![σ 0, σ 1] *
            unarySig (1 : ℂ) Complex.I (fun _ => σ 0) *
            unarySig (1 : ℂ) 1 (fun _ => σ 1)
        rw [hσ])]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have h00 : evenParitySig (K := ℂ) 2 ![false, false] = 1 := by
      have : Even (hammingWeight ![false, false]) := by decide
      simp [evenParitySig, this]
    have h01 : evenParitySig (K := ℂ) 2 ![false, true] = 0 := by
      have : ¬ Even (hammingWeight ![false, true]) := by decide
      simp [evenParitySig, this]
    have h10 : evenParitySig (K := ℂ) 2 ![true, false] = 0 := by
      have : ¬ Even (hammingWeight ![true, false]) := by decide
      simp [evenParitySig, this]
    have h11 : evenParitySig (K := ℂ) 2 ![true, true] = 1 := by
      have : Even (hammingWeight ![true, true]) := by decide
      simp [evenParitySig, this]
    simp [h00, h01, h10, h11, unarySig]
    ring
  exact ⟨hhol, hev⟩

end Cslib.Complexity.Holant

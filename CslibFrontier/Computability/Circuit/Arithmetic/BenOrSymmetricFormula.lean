module

public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearGadget
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth-3 Multilinear Arithmetic Formulas for Symmetric Polynomials

This module formalizes depth-3 (`productDepth ≤ 1`), quadratic-size (`≤ 4 * (n + 1)^2` nodes)
multilinear sum-product arithmetic formulas computing arbitrary weighted sums of elementary
symmetric polynomials over any coordinate subset `S ⊆ Fin n` over a characteristic-zero field, via
Lagrange interpolation of univariate generating products `∏_{k ∈ S} (1 + j * X_k)`. It also
provides basic composition (`bind`) bounds for size, node count, product depth, and computed
polynomials of `SPFormula`.

## Main definitions

* `subsetEsymm`: elementary symmetric polynomial of degree `r` on a coordinate subset `S ⊆ Fin n`.
* `benOrWeight`: Lagrange-interpolation coefficients extracting degree-`r` symmetric sums.
* `benOrSymFormula`: product-depth-1 `SPFormula` computing `∑ r, C (a r) * subsetEsymm S r`.

## Main results

* `spFormula_size_le_nodeCount`, `spFormula_nodeCount_bind_le`, `spFormula_productDepth_bind_le`,
  `spFormula_polynomial_bind`: composition bounds for `SPFormula.bind`.
* `benOrSymFormula_productDepth_le`: `benOrSymFormula` has product depth at most `1`.
* `benOrSymFormula_nodeCount_le`: `benOrSymFormula` has at most `4 * (n + 1)^2` nodes.
* `benOrSymFormula_polynomial`: over a characteristic-zero field, `benOrSymFormula` computes
  `∑ r : Fin (n + 1), C (a r) * subsetEsymm S r.1`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ## Composition Bounds for `SPFormula` -/

/-- The gate count `size` of an `SPFormula` is at most its total `nodeCount`. -/
theorem spFormula_size_le_nodeCount {K : Type*} {n : ℕ} :
    ∀ (F : SPFormula K n), F.size ≤ F.nodeCount
  | .input _ => by simp [Formula.size_input, Formula.nodeCount_input]
  | .gate op args => by
    rw [Formula.size_gate, Formula.nodeCount_gate]
    exact Nat.add_le_add_right
      (Finset.sum_le_sum fun j _ => spFormula_size_le_nodeCount (args j)) 1

/-- Substituting formulas of node count at most `c ≥ 1` scales node count by at most `c`. -/
theorem spFormula_nodeCount_bind_le {K : Type*} {n m c : ℕ}
    (s : Fin n → SPFormula K m) (hs : ∀ i, (s i).nodeCount ≤ c) (hc : 1 ≤ c) :
    ∀ (F : SPFormula K n), (F.bind s).nodeCount ≤ F.nodeCount * c
  | .input i => by
    rw [Formula.input_bind, Formula.nodeCount_input, one_mul]
    exact hs i
  | .gate op args => by
    rw [Formula.gate_bind, Formula.nodeCount_gate, Formula.nodeCount_gate, add_mul, one_mul,
      Finset.sum_mul]
    exact Nat.add_le_add
      (Finset.sum_le_sum fun j _ => spFormula_nodeCount_bind_le s hs hc (args j)) hc

/-- Substituting formulas of product depth at most `c` increases product depth by at most `c`. -/
theorem spFormula_productDepth_bind_le {K : Type*} {n m c : ℕ}
    (s : Fin n → SPFormula K m) (hs : ∀ i, (s i).productDepth ≤ c)
    (F : SPFormula K n) : SPFormula.productDepth (F.bind s) ≤ F.productDepth + c := by
  induction F with
  | input i =>
    rw [Formula.input_bind, SPFormula.productDepth_input, zero_add]
    exact hs i
  | gate op args ih =>
    rw [Formula.gate_bind]
    cases op with
    | add r w =>
      change (SPFormula.add w fun j => (args j).bind s).productDepth ≤
        (SPFormula.add w args).productDepth + c
      rw [SPFormula.productDepth_add, SPFormula.productDepth_add]
      refine Finset.sup_le fun j _ => ?_
      exact (ih j).trans
        (Nat.add_le_add_right (Finset.le_sup (f := fun j => SPFormula.productDepth (args j))
          (Finset.mem_univ j)) c)
    | mul r =>
      change (SPFormula.mul fun j => (args j).bind s).productDepth ≤
        (SPFormula.mul args).productDepth + c
      rw [SPFormula.productDepth_mul, SPFormula.productDepth_mul]
      have hsup : Finset.univ.sup (fun j => SPFormula.productDepth ((args j).bind s)) ≤
          Finset.univ.sup (fun j => SPFormula.productDepth (args j)) + c := by
        refine Finset.sup_le fun j _ => ?_
        exact (ih j).trans
          (Nat.add_le_add_right (Finset.le_sup (f := fun j => SPFormula.productDepth (args j))
            (Finset.mem_univ j)) c)
      omega
    | const a =>
      change (SPFormula.const (n := m) a).productDepth ≤
        (SPFormula.const (n := n) a).productDepth + c
      simp [SPFormula.productDepth_const]

/-- Polynomial semantics of formula substitution `SPFormula.bind`. -/
theorem spFormula_polynomial_bind {K : Type*} [CommSemiring K] {n m : ℕ}
    (s : Fin n → SPFormula K m) (F : SPFormula K n) :
    SPFormula.polynomial (F.bind s) = aeval (fun i => (s i).polynomial) F.polynomial := by
  induction F with
  | input i =>
    rw [Formula.input_bind, SPFormula.polynomial_input, aeval_X]
  | gate op args ih =>
    rw [Formula.gate_bind]
    cases op with
    | add r w =>
      change (SPFormula.add w fun j => (args j).bind s).polynomial =
        aeval (fun i => (s i).polynomial) (SPFormula.add w args).polynomial
      rw [SPFormula.polynomial_add, SPFormula.polynomial_add, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, aeval_C, algebraMap_eq, ih j]
    | mul r =>
      change (SPFormula.mul fun j => (args j).bind s).polynomial =
        aeval (fun i => (s i).polynomial) (SPFormula.mul args).polynomial
      rw [SPFormula.polynomial_mul, SPFormula.polynomial_mul, map_prod]
      refine Finset.prod_congr rfl fun j _ => ih j
    | const a =>
      change (SPFormula.const a).polynomial =
        aeval (fun i => (s i).polynomial) (SPFormula.const a).polynomial
      rw [SPFormula.polynomial_const, SPFormula.polynomial_const, aeval_C, algebraMap_eq]

/-! ## Depth-3 Multilinear Formula for Symmetric Polynomials -/

/-- Elementary symmetric polynomial of degree `r` restricted to a coordinate subset `S ⊆ Fin n`. -/
@[expose] noncomputable def subsetEsymm {n : ℕ} {K : Type*} [CommSemiring K]
    (S : Finset (Fin n)) (r : ℕ) : MvPolynomial (Fin n) K :=
  ∑ T ∈ S.powersetCard r, ∏ k ∈ T, X k

/-- On `Finset.univ`, `subsetEsymm` coincides with `MvPolynomial.esymm`. -/
theorem subsetEsymm_univ {n : ℕ} {K : Type*} [CommSemiring K] (r : ℕ) :
    subsetEsymm (K := K) (Finset.univ : Finset (Fin n)) r = esymm (Fin n) K r := by
  classical
  unfold subsetEsymm
  rw [MvPolynomial.esymm_eq_sum_subtype]
  refine (Finset.sum_coe_sort (Finset.powersetCard r (Finset.univ : Finset (Fin n)))
    (fun T => ∏ k ∈ T, (X k : MvPolynomial (Fin n) K))).symm.trans ?_
  refine Fintype.sum_equiv
    { toFun := fun T => ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩
      invFun := fun T => ⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    _ _ fun _ => rfl

/-- Lagrange-interpolation weights extracting `∑_{r=0}^n a_r * subsetEsymm S r` from
`∏_{k ∈ S} (1 + j * X_k)`. -/
@[expose] noncomputable def benOrWeight {F : Type*} [Field F] (n : ℕ)
    (a : Fin (n + 1) → F) (j : Fin (n + 1)) : F :=
  ∑ r : Fin (n + 1), a r *
    (Lagrange.basis (Finset.univ : Finset (Fin (n + 1))) (fun t : Fin (n + 1) => (t.1 : F)) j).coeff
      r.1

/-- Product-depth-1, quadratic-size multilinear `SPFormula` computing
`∑_{r=0}^n a_r * subsetEsymm S r` over any characteristic-zero field `F`. -/
@[expose] noncomputable def benOrSymFormula {F : Type*} [Field F] (n : ℕ)
    (S : Finset (Fin n)) (a : Fin (n + 1) → F) : SPFormula F n :=
  SPFormula.sumOn Finset.univ (benOrWeight n a) fun j =>
    SPFormula.prodOn S fun k =>
      SPFormula.add ![1, (j.1 : F)] ![SPFormula.const 1, .input k]

/-- `benOrSymFormula` has product depth at most `1`. -/
theorem benOrSymFormula_productDepth_le {F : Type*} [Field F] (n : ℕ)
    (S : Finset (Fin n)) (a : Fin (n + 1) → F) :
    (benOrSymFormula n S a).productDepth ≤ 1 := by
  unfold benOrSymFormula
  apply SPFormula.productDepth_sumOn_le
  intro j _
  apply SPFormula.productDepth_prodOn_le (p := 0)
  intro k _
  rw [SPFormula.productDepth_add]
  refine Finset.sup_le fun t _ => ?_
  fin_cases t <;> simp [SPFormula.productDepth_const, SPFormula.productDepth_input]

/-- `benOrSymFormula` has at most `4 * (n + 1)^2` nodes. -/
theorem benOrSymFormula_nodeCount_le {F : Type*} [Field F] (n : ℕ)
    (S : Finset (Fin n)) (a : Fin (n + 1) → F) :
    (benOrSymFormula n S a).nodeCount ≤ 4 * (n + 1) ^ 2 := by
  unfold benOrSymFormula
  rw [SPFormula.nodeCount_sumOn]
  have hlin : ∀ (j : Fin (n + 1)) (k : Fin n),
      (SPFormula.add ![1, (j.1 : F)] ![SPFormula.const 1, .input k] : SPFormula F n).nodeCount =
        3 := fun j k => by
    rw [Formula.nodeCount_gate, Fin.sum_univ_two]
    simp [Formula.nodeCount_input]
  have hprod : ∀ j : Fin (n + 1),
      (SPFormula.prodOn S fun k =>
        SPFormula.add ![1, (j.1 : F)] ![SPFormula.const 1, .input k]).nodeCount ≤ 3 * n + 1 :=
    fun j => by
      rw [SPFormula.nodeCount_prodOn]
      have hsum : (∑ k ∈ S,
          (SPFormula.add ![1, (j.1 : F)] ![SPFormula.const 1, .input k] : SPFormula F n).nodeCount)
          = S.card * 3 := by
        simp [hlin]
      rw [hsum]
      have hScard : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
      omega
  have htot : (∑ j : Fin (n + 1),
      (SPFormula.prodOn S fun k =>
        SPFormula.add ![1, (j.1 : F)] ![SPFormula.const 1, .input k]).nodeCount) + 1 ≤
      (n + 1) * (3 * n + 1) + 1 := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hprod j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  nlinarith

/-- Over any characteristic-zero field `F`, `benOrSymFormula n S a` computes
`∑ r : Fin (n + 1), C (a r) * subsetEsymm S r.1`. -/
theorem benOrSymFormula_polynomial {F : Type*} [Field F] [CharZero F] (n : ℕ)
    (S : Finset (Fin n)) (a : Fin (n + 1) → F) :
    (benOrSymFormula n S a).polynomial =
      ∑ r : Fin (n + 1), C (a r) * subsetEsymm S r.1 := by
  classical
  unfold benOrSymFormula
  rw [SPFormula.polynomial_sumOn]
  have hprod_eq : ∀ j : Fin (n + 1),
      (SPFormula.prodOn S fun k =>
        SPFormula.add ![1, (j.1 : F)] ![SPFormula.const 1, .input k]).polynomial =
      ∑ T ∈ S.powerset, C ((j.1 : F) ^ T.card) * ∏ k ∈ T, X k := by
    intro j
    rw [SPFormula.polynomial_prodOn]
    have hfac : ∀ k : Fin n,
        (SPFormula.add ![1, (j.1 : F)] ![SPFormula.const 1, .input k] : SPFormula F n).polynomial =
        1 + C (j.1 : F) * X k := fun k => by
      rw [SPFormula.polynomial_add, Fin.sum_univ_two]
      simp [SPFormula.polynomial_const, SPFormula.polynomial_input]
    simp_rw [hfac, add_comm (1 : MvPolynomial (Fin n) F), Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, map_pow]
  simp_rw [hprod_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hlag : ∀ t : ℕ, (ht : t ≤ n) →
      ∑ j : Fin (n + 1), benOrWeight n a j * (j.1 : F) ^ t = a ⟨t, Nat.lt_succ_of_le ht⟩ := by
    intro t ht
    let v : Fin (n + 1) → F := fun j => (j.1 : F)
    have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (n + 1))) := fun x _ y _ h =>
      Fin.ext (Nat.cast_injective h)
    have hdeg : ((Polynomial.X : Polynomial F) ^ t).degree <
        ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le ht
    have hinterp := Lagrange.eq_interpolate hv_inj hdeg
    have hcoeff : ∀ r : Fin (n + 1),
        ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ v j).coeff r.1 * (j.1 : F) ^ t =
          if r.1 = t then 1 else 0 := by
      intro r
      have hc := congrArg (fun P : Polynomial F => P.coeff r.1) hinterp
      rw [Polynomial.coeff_X_pow, Lagrange.interpolate_apply] at hc
      have hsc : (∑ j ∈ (Finset.univ : Finset (Fin (n + 1))),
          Polynomial.C (Polynomial.eval (v j) ((Polynomial.X : Polynomial F) ^ t)) *
            Lagrange.basis Finset.univ v j).coeff r.1 =
          ∑ j : Fin (n + 1),
            (Polynomial.C (Polynomial.eval (v j) ((Polynomial.X : Polynomial F) ^ t)) *
              Lagrange.basis Finset.univ v j).coeff r.1 :=
        map_sum (Polynomial.lcoeff F r.1) _ Finset.univ
      rw [hsc] at hc
      simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_C_mul] at hc
      rw [hc]
      refine Finset.sum_congr rfl fun j _ => by ring
    unfold benOrWeight
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin (n + 1),
        (∑ j : Fin (n + 1), a r * (Lagrange.basis Finset.univ v j).coeff r.1 * (j.1 : F) ^ t) =
          if r.1 = t then a r else 0 := by
      intro r
      have hfact : (∑ j : Fin (n + 1),
            a r * (Lagrange.basis Finset.univ v j).coeff r.1 * (j.1 : F) ^ t) =
          a r * ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ v j).coeff r.1 * (j.1 : F) ^ t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfact, hcoeff r]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun r _ => hinner r,
      Finset.sum_eq_single ⟨t, Nat.lt_succ_of_le ht⟩]
    · simp
    · intro r _ hne
      have hne' : r.1 ≠ t := fun h => hne (Fin.ext h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm : ∀ T, (hT : T ∈ S.powerset) →
      (∑ j : Fin (n + 1), C (benOrWeight n a j) * (C ((j.1 : F) ^ T.card) * ∏ k ∈ T, X k)) =
        C (a ⟨T.card, Nat.lt_succ_of_le ((Finset.card_le_card (Finset.mem_powerset.mp hT)).trans
          ((Finset.card_le_univ S).trans (by simp)))⟩) * ∏ k ∈ T, X k := by
    intro T hT
    have hTle : T.card ≤ n :=
      (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans
        ((Finset.card_le_univ S).trans (by simp))
    have h1 : (∑ j : Fin (n + 1),
          C (benOrWeight n a j) * (C ((j.1 : F) ^ T.card) * ∏ k ∈ T, X k)) =
        C (∑ j : Fin (n + 1), benOrWeight n a j * (j.1 : F) ^ T.card) * ∏ k ∈ T, X k := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
    rw [h1, hlag T.card hTle]
  have hbiu : S.powerset =
      (Finset.univ : Finset (Fin (n + 1))).biUnion (fun r => S.powersetCard r.1) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    constructor
    · intro hT
      have hle : T.card ≤ n :=
        (Finset.card_le_card hT).trans ((Finset.card_le_univ S).trans (by simp))
      exact ⟨⟨T.card, Nat.lt_succ_of_le hle⟩, hT, rfl⟩
    · rintro ⟨_, hT, _⟩; exact hT
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1))))
      (fun r : Fin (n + 1) => S.powersetCard r.1) := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T h1 h2
    exact hne (Fin.ext ((Finset.mem_powersetCard.mp h1).2.symm.trans
      (Finset.mem_powersetCard.mp h2).2))
  conv_lhs => rw [hbiu, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold subsetEsymm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTpow : T ∈ S.powerset := Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
  rw [hterm T hTpow]
  have hcard : T.card = r.1 := (Finset.mem_powersetCard.mp hT).2
  rw [show (⟨T.card, Nat.lt_succ_of_le ((Finset.card_le_card
    (Finset.mem_powerset.mp hTpow)).trans ((Finset.card_le_univ S).trans (by simp)))⟩ :
    Fin (n + 1)) = r from Fin.ext hcard]

end CslibFrontier.Computability.Circuit.Arithmetic

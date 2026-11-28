module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.BalancedBuilder
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Balanced Product Builders, Degree Bounds, and $\Sigma\Pi$ Binarization

Provides balanced fan-in-`≤ 5` product-gate constructors (`buildProdLe4`, `buildProdFivePair`,
`buildProdFiveB2`), individual polynomial degree upper bounds (`degreeOf_gatePoly_le`,
`degreeOf_gateQuotient_le`) with low-weight characterizations (`eq_C_of_varWeight_zero`,
`eq_linear_of_varWeight_one`), and `binarizeSP` converting unbounded fan-in `SPCircuit`s to binary
arithmetic circuits.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Multilinear

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Balanced product-gate builders of fan-in at most 5 -/

/-- Return bundle for a balanced product-gate construction computing `poly` with
`spVarVec ≤ targetV`. -/
structure ProdResult {K : Type*} [CommSemiring K] {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (poly : MvPolynomial (Fin n) K) (targetV : Fin n → ℕ)
    (maxGates maxEdges : ℕ) where
  /-- Resulting gate count. -/
  size' : ℕ
  /-- Resulting extended balanced state. -/
  st' : BalancedState K n V B size'
  /-- Program extension proof. -/
  ext : ProgExtends st.prog st'.prog
  /-- Output wire of the product. -/
  wire : Wire n size'
  /-- Computed polynomial equals `poly`. -/
  poly_eq : spPoly st'.prog wire = poly
  /-- Syntactic degree vector is coordinatewise at most `targetV`. -/
  var_le : spVarVec st'.prog wire ≤ targetV
  /-- Gate count increase bound. -/
  size_le : size' ≤ g + maxGates
  /-- Edge count increase bound. -/
  edge_le : edgeCountProgram st'.prog ≤ edgeCountProgram st.prog + maxEdges

/-- Build a balanced product of `r ≤ 4` wires whose degree vectors sum to `≤ targetV` and each
has weight `≤ |targetV| / 2`, padding with at most one `buildZeroPad` gate to fan-in `≤ 5`. -/
noncomputable def buildProdLe4 {K : Type*} [CommSemiring K] {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (S : Finset (Fin n)) (M : ℕ) (st : BalancedState K n V B g)
    (wireOne : Wire n g) (hOne : spPoly st.prog wireOne = 1 ∧ spVarVec st.prog wireOne = 0)
    (unitPad : Fin n → Wire n g)
    (hunit : ∀ i ∈ S, spPoly st.prog (unitPad i) = 1 ∧
      spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0)
    (targetV : Fin n → ℕ) (hTV : targetV ≤ V)
    (hTsupp : ∀ i, 0 < targetV i → i ∈ S) (hTbound : ∀ i, targetV i ≤ 2 ^ M)
    (r : ℕ) (hr : r ≤ 4) (ws : Fin r → Wire n g)
    (hsumLe : (fun i ↦ ∑ j : Fin r, spVarVec st.prog (ws j) i) ≤ targetV)
    (hchildHalf : ∀ j : Fin r, 2 * varWeight (spVarVec st.prog (ws j)) ≤ varWeight targetV) :
    ProdResult st (∏ j : Fin r, spPoly st.prog (ws j)) targetV
      ((M + 2) * (S.card + 1) + 1) (3 * ((M + 2) * (S.card + 1)) + 5) := by
  classical
  let sumVec : Fin n → ℕ := fun i ↦ ∑ j : Fin r, spVarVec st.prog (ws j) i
  let sumWt : ℕ := ∑ j : Fin r, varWeight (spVarVec st.prog (ws j))
  have hsumWt : varWeight sumVec = sumWt := varWeight_sum _
  by_cases hr0 : r = 0
  · subst hr0
    exact
      { size' := g
        st' := st
        ext := ProgExtends.refl st.prog
        wire := wireOne
        poly_eq := by simp [hOne.1]
        var_le := by rw [hOne.2]; intro i; exact Nat.zero_le _
        size_le := Nat.le_add_right _ _
        edge_le := Nat.le_add_right _ _ }
  · by_cases hbal : ∀ j : Fin r, 2 * varWeight (spVarVec st.prog (ws j)) ≤ sumWt
    · let st₁ := st.pushMul r (by omega) ws (le_trans hsumLe hTV) hbal
      exact
        { size' := g + 1
          st' := st₁
          ext := st.pushMul_extends r (by omega) ws _ hbal
          wire := .gate (Fin.last g)
          poly_eq := BalancedState.spPoly_pushMul_last st r _ ws _ hbal
          var_le := by rw [BalancedState.spVarVec_pushMul_last]; exact hsumLe
          size_le := by omega
          edge_le := by rw [BalancedState.edgeCount_pushMul]; omega }
    · let maxWt : ℕ := Finset.univ.sup fun j : Fin r ↦ varWeight (spVarVec st.prog (ws j))
      have hmaxHalf : 2 * maxWt ≤ varWeight targetV := by
        rcases Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr0))
          with ⟨j₀, -⟩
        obtain ⟨jmax, -, hjmax⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j₀, Finset.mem_univ j₀⟩
          (fun j : Fin r ↦ varWeight (spVarVec st.prog (ws j)))
        dsimp only [maxWt]
        rw [hjmax]
        exact hchildHalf jmax
      have hgt : sumWt < 2 * maxWt := by
        push Not at hbal
        rcases hbal with ⟨j, hj⟩
        have hle : varWeight (spVarVec st.prog (ws j)) ≤ maxWt :=
          Finset.le_sup (f := fun j : Fin r ↦ varWeight (spVarVec st.prog (ws j)))
            (Finset.mem_univ j)
        omega
      let Δ : Fin n → ℕ := fun i ↦ targetV i - sumVec i
      have hΔwt : varWeight Δ = varWeight targetV - sumWt := by
        have hadd : ∀ i, Δ i + sumVec i = targetV i := fun i ↦ Nat.sub_add_cancel (hsumLe i)
        have hsum : varWeight Δ + varWeight sumVec = varWeight targetV := by
          simp only [varWeight_eq_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ hadd i
        omega
      let d : ℕ := 2 * maxWt - sumWt
      have hdLe : d ≤ varWeight Δ := by omega
      have hsub := exists_subvec_of_weight_le Δ hdLe
      let δ : Fin n → ℕ := Classical.choose hsub
      have hδspec : δ ≤ Δ ∧ varWeight δ = d := Classical.choose_spec hsub
      have hδPos : 0 < varWeight δ := by omega
      have hδLeT : δ ≤ targetV := fun i ↦ le_trans (hδspec.1 i) (Nat.sub_le _ _)
      have hδSupp : ∀ i, 0 < δ i → i ∈ S := fun i hi ↦
        hTsupp i (lt_of_lt_of_le hi (hδLeT i))
      have hδBound : ∀ i, δ i ≤ 2 ^ M := fun i ↦ le_trans (hδLeT i) (hTbound i)
      let resP := buildZeroPad S M st unitPad hunit δ hδPos hδSupp (le_trans hδLeT hTV) hδBound
      let ws' : Fin (r + 1) → Wire n resP.size' :=
        Fin.snoc (fun j : Fin r ↦ liftWire resP.ext.le (ws j)) resP.wire
      have hvarSum' : (fun i ↦ ∑ j : Fin (r + 1), spVarVec resP.st'.prog (ws' j) i) =
          fun i ↦ sumVec i + δ i := by
        funext i
        rw [Fin.sum_univ_castSucc]
        simp only [ws', Fin.snoc_castSucc, Fin.snoc_last, resP.ext.spVarVec_liftWire,
          resP.var_eq, sumVec]
      have hvLe' : (fun i ↦ ∑ j : Fin (r + 1), spVarVec resP.st'.prog (ws' j) i) ≤ targetV := by
        rw [hvarSum']
        intro i
        dsimp only
        have h1 : δ i ≤ targetV i - sumVec i := hδspec.1 i
        have h2 : sumVec i ≤ targetV i := hsumLe i
        omega
      have hbal' : ∀ a : Fin (r + 1), 2 * varWeight (spVarVec resP.st'.prog (ws' a)) ≤
          ∑ j : Fin (r + 1), varWeight (spVarVec resP.st'.prog (ws' j)) := by
        have htot : ∑ j : Fin (r + 1), varWeight (spVarVec resP.st'.prog (ws' j)) = 2 * maxWt := by
          rw [← varWeight_sum, hvarSum']
          change varWeight (sumVec + δ) = _
          rw [varWeight_add, hsumWt, hδspec.2]
          omega
        rw [htot]
        intro a
        refine Fin.lastCases ?_ (fun j ↦ ?_) a
        · simp only [ws', Fin.snoc_last, resP.var_eq, hδspec.2, d]
          have hmaxLeS : maxWt ≤ sumWt := by
            rcases Finset.univ_nonempty_iff.mpr
              (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr0)) with ⟨j₀, -⟩
            obtain ⟨jmax, -, hjmax⟩ := Finset.exists_mem_eq_sup Finset.univ
              ⟨j₀, Finset.mem_univ j₀⟩ (fun j : Fin r ↦ varWeight (spVarVec st.prog (ws j)))
            dsimp only [maxWt, sumWt]
            rw [hjmax]
            exact Finset.single_le_sum
              (f := fun j : Fin r ↦ varWeight (spVarVec st.prog (ws j)))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ jmax)
          omega
        · simp only [ws', Fin.snoc_castSucc, resP.ext.spVarVec_liftWire]
          have hle : varWeight (spVarVec st.prog (ws j)) ≤ maxWt :=
            Finset.le_sup (f := fun j : Fin r ↦ varWeight (spVarVec st.prog (ws j)))
              (Finset.mem_univ j)
          omega
      let st₂ := resP.st'.pushMul (r + 1) (by omega) ws' (le_trans hvLe' hTV) hbal'
      exact
        { size' := resP.size' + 1
          st' := st₂
          ext := resP.ext.trans (resP.st'.pushMul_extends (r + 1) _ ws' _ hbal')
          wire := .gate (Fin.last resP.size')
          poly_eq := by
            rw [BalancedState.spPoly_pushMul_last, Fin.prod_univ_castSucc]
            simp only [ws', Fin.snoc_castSucc, Fin.snoc_last, resP.ext.spPoly_liftWire,
              resP.poly_eq, mul_one]
          var_le := by rw [BalancedState.spVarVec_pushMul_last]; exact hvLe'
          size_le := by have := resP.size_le; omega
          edge_le := by have := resP.edge_le; rw [BalancedState.edgeCount_pushMul]; omega }

/-- Build a balanced product of 5 wires when either already balanced, or two distinct wires
`p ≠ q` satisfy `|d_p| ≤ |d_q|`, `2 * |d_q| ≤ |targetV| / 2`, and
`|d_q| - |d_p| ≤ |targetV| - ∑_j |d_j|` (Subcase B1). -/
noncomputable def buildProdFivePair {K : Type*} [CommSemiring K] {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (S : Finset (Fin n)) (M : ℕ) (st : BalancedState K n V B g)
    (wireOne : Wire n g) (hOne : spPoly st.prog wireOne = 1 ∧ spVarVec st.prog wireOne = 0)
    (unitPad : Fin n → Wire n g)
    (hunit : ∀ i ∈ S, spPoly st.prog (unitPad i) = 1 ∧
      spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0)
    (targetV : Fin n → ℕ) (hTV : targetV ≤ V)
    (hTsupp : ∀ i, 0 < targetV i → i ∈ S) (hTbound : ∀ i, targetV i ≤ 2 ^ M)
    (ws : Fin 5 → Wire n g)
    (hsumLe : (fun i ↦ ∑ j : Fin 5, spVarVec st.prog (ws j) i) ≤ targetV)
    (hchildHalf : ∀ j : Fin 5, 2 * varWeight (spVarVec st.prog (ws j)) ≤ varWeight targetV)
    (hpair : (∀ j : Fin 5, 2 * varWeight (spVarVec st.prog (ws j)) ≤
        ∑ j' : Fin 5, varWeight (spVarVec st.prog (ws j'))) ∨
      ∃ (p q : Fin 5), p ≠ q ∧
        varWeight (spVarVec st.prog (ws p)) ≤ varWeight (spVarVec st.prog (ws q)) ∧
        2 * varWeight (spVarVec st.prog (ws q)) ≤ varWeight targetV / 2 ∧
        varWeight (spVarVec st.prog (ws q)) - varWeight (spVarVec st.prog (ws p)) ≤
          varWeight targetV - ∑ j : Fin 5, varWeight (spVarVec st.prog (ws j))) :
    ProdResult st (∏ j : Fin 5, spPoly st.prog (ws j)) targetV
      (2 * ((M + 2) * (S.card + 1)) + 2) (6 * ((M + 2) * (S.card + 1)) + 8) := by
  classical
  by_cases hbal : ∀ j : Fin 5, 2 * varWeight (spVarVec st.prog (ws j)) ≤
      ∑ j' : Fin 5, varWeight (spVarVec st.prog (ws j'))
  · let st₁ := st.pushMul 5 le_rfl ws (le_trans hsumLe hTV) hbal
    exact
      { size' := g + 1
        st' := st₁
        ext := st.pushMul_extends 5 le_rfl ws _ hbal
        wire := .gate (Fin.last g)
        poly_eq := BalancedState.spPoly_pushMul_last st 5 le_rfl ws _ hbal
        var_le := by rw [BalancedState.spVarVec_pushMul_last]; exact hsumLe
        size_le := by omega
        edge_le := by rw [BalancedState.edgeCount_pushMul]; omega }
  · have hex : ∃ (p q : Fin 5), p ≠ q ∧
        varWeight (spVarVec st.prog (ws p)) ≤ varWeight (spVarVec st.prog (ws q)) ∧
        2 * varWeight (spVarVec st.prog (ws q)) ≤ varWeight targetV / 2 ∧
        varWeight (spVarVec st.prog (ws q)) - varWeight (spVarVec st.prog (ws p)) ≤
          varWeight targetV - ∑ j : Fin 5, varWeight (spVarVec st.prog (ws j)) :=
      hpair.resolve_left hbal
    let p : Fin 5 := Classical.choose hex
    have hp := Classical.choose_spec hex
    let q : Fin 5 := Classical.choose hp
    have hq : p ≠ q ∧ varWeight (spVarVec st.prog (ws p)) ≤ varWeight (spVarVec st.prog (ws q)) ∧
        2 * varWeight (spVarVec st.prog (ws q)) ≤ varWeight targetV / 2 ∧
        varWeight (spVarVec st.prog (ws q)) - varWeight (spVarVec st.prog (ws p)) ≤
          varWeight targetV - ∑ j : Fin 5, varWeight (spVarVec st.prog (ws j)) :=
      Classical.choose_spec hp
    let remSet : Finset (Fin 5) := Finset.univ.erase p |>.erase q
    have hremCard : remSet.card = 3 := by
      have hqmem : q ∈ (Finset.univ : Finset (Fin 5)).erase p :=
        Finset.mem_erase.mpr ⟨hq.1.symm, Finset.mem_univ q⟩
      rw [Finset.card_erase_of_mem hqmem, Finset.card_erase_of_mem (Finset.mem_univ p)]
      simp
    let eRem : Fin 3 ≃ remSet := (Fintype.equivFinOfCardEq (by simp [hremCard])).symm
    have hprodSplit : ∀ (f : Fin 5 → MvPolynomial (Fin n) K),
        (∏ j : Fin 5, f j) = (f p * f q) * ∏ j : Fin 3, f (eRem j).1 := by
      intro f
      have h1 : (∏ j : Fin 5, f j) = f p * ∏ j ∈ (Finset.univ : Finset (Fin 5)).erase p, f j :=
        (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ p)).symm
      have hqmem : q ∈ (Finset.univ : Finset (Fin 5)).erase p :=
        Finset.mem_erase.mpr ⟨hq.1.symm, Finset.mem_univ q⟩
      have h2 : (∏ j ∈ (Finset.univ : Finset (Fin 5)).erase p, f j) =
          f q * ∏ j ∈ remSet, f j :=
        (Finset.mul_prod_erase _ f hqmem).symm
      have h3 : (∏ j : Fin 3, f (eRem j).1) = ∏ j ∈ remSet, f j := by
        rw [← Finset.prod_coe_sort remSet f]
        exact Fintype.prod_equiv eRem (fun j ↦ f (eRem j).1) (fun x ↦ f x.1) (fun _ ↦ rfl)
      rw [h1, h2, h3, mul_assoc]
    have hsumSplit : ∀ (f : Fin 5 → ℕ),
        (∑ j : Fin 5, f j) = (f p + f q) + ∑ j : Fin 3, f (eRem j).1 := by
      intro f
      have h1 : (∑ j : Fin 5, f j) = f p + ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase p, f j :=
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ p)).symm
      have hqmem : q ∈ (Finset.univ : Finset (Fin 5)).erase p :=
        Finset.mem_erase.mpr ⟨hq.1.symm, Finset.mem_univ q⟩
      have h2 : (∑ j ∈ (Finset.univ : Finset (Fin 5)).erase p, f j) =
          f q + ∑ j ∈ remSet, f j :=
        (Finset.add_sum_erase _ f hqmem).symm
      have h3 : (∑ j : Fin 3, f (eRem j).1) = ∑ j ∈ remSet, f j := by
        rw [← Finset.sum_coe_sort remSet f]
        exact Fintype.sum_equiv eRem (fun j ↦ f (eRem j).1) (fun x ↦ f x.1) (fun _ ↦ rfl)
      rw [h1, h2, h3, add_assoc]
    let d₁ : ℕ := varWeight (spVarVec st.prog (ws q)) - varWeight (spVarVec st.prog (ws p))
    let sumVec : Fin n → ℕ := fun i ↦ ∑ j : Fin 5, spVarVec st.prog (ws j) i
    let Δ : Fin n → ℕ := fun i ↦ targetV i - sumVec i
    have hΔwt : varWeight Δ =
        varWeight targetV - ∑ j : Fin 5, varWeight (spVarVec st.prog (ws j)) := by
      have hadd : ∀ i, Δ i + sumVec i = targetV i := fun i ↦ Nat.sub_add_cancel (hsumLe i)
      have hsum : varWeight Δ + varWeight sumVec = varWeight targetV := by
        simp only [varWeight_eq_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hadd i
      rw [varWeight_sum] at hsum
      omega
    have hsub := exists_subvec_of_weight_le Δ (hΔwt ▸ hq.2.2.2)
    let δ₁ : Fin n → ℕ := Classical.choose hsub
    have hδ₁spec : δ₁ ≤ Δ ∧ varWeight δ₁ = d₁ := Classical.choose_spec hsub
    have hδ₁LeT : δ₁ ≤ targetV := fun i ↦ le_trans (hδ₁spec.1 i) (Nat.sub_le _ _)
    let pairRes : ProdResult st (spPoly st.prog (ws p) * spPoly st.prog (ws q))
        (fun i ↦ spVarVec st.prog (ws p) i + spVarVec st.prog (ws q) i + δ₁ i)
        ((M + 2) * (S.card + 1) + 1) (3 * ((M + 2) * (S.card + 1)) + 3) :=
      if hd₁0 : d₁ = 0 then
        let ws₂ : Fin 2 → Wire n g := ![ws p, ws q]
        have hv₂ : (fun i ↦ ∑ j : Fin 2, spVarVec st.prog (ws₂ j) i) ≤ V := fun i ↦ by
          dsimp only
          rw [Fin.sum_univ_two]
          have hsp := hsumSplit (fun j ↦ spVarVec st.prog (ws j) i)
          have hle : ∑ j : Fin 5, spVarVec st.prog (ws j) i ≤ V i := le_trans hsumLe hTV i
          change spVarVec st.prog (ws p) i + spVarVec st.prog (ws q) i ≤ V i
          omega
        have hbal₂ : ∀ j : Fin 2, 2 * varWeight (spVarVec st.prog (ws₂ j)) ≤
            ∑ j' : Fin 2, varWeight (spVarVec st.prog (ws₂ j')) := by
          intro j
          rw [Fin.sum_univ_two]
          have heq : varWeight (spVarVec st.prog (ws p)) = varWeight (spVarVec st.prog (ws q)) := by
            have := hq.2.1; omega
          fin_cases j
          · change 2 * varWeight (spVarVec st.prog (ws p)) ≤
              varWeight (spVarVec st.prog (ws p)) + varWeight (spVarVec st.prog (ws q)); omega
          · change 2 * varWeight (spVarVec st.prog (ws q)) ≤
              varWeight (spVarVec st.prog (ws p)) + varWeight (spVarVec st.prog (ws q)); omega
        let stP := st.pushMul 2 (by omega) ws₂ hv₂ hbal₂
        { size' := g + 1
          st' := stP
          ext := st.pushMul_extends 2 _ ws₂ hv₂ hbal₂
          wire := .gate (Fin.last g)
          poly_eq := by
            rw [BalancedState.spPoly_pushMul_last, Fin.prod_univ_two]; rfl
          var_le := by
            rw [BalancedState.spVarVec_pushMul_last]
            intro i
            dsimp only
            rw [Fin.sum_univ_two]
            exact Nat.le_add_right _ _
          size_le := by omega
          edge_le := by rw [BalancedState.edgeCount_pushMul]; omega }
      else
        have hδ₁Pos : 0 < varWeight δ₁ := by omega
        have hδ₁Supp : ∀ i, 0 < δ₁ i → i ∈ S := fun i hi ↦
          hTsupp i (lt_of_lt_of_le hi (hδ₁LeT i))
        have hδ₁Bound : ∀ i, δ₁ i ≤ 2 ^ M := fun i ↦ le_trans (hδ₁LeT i) (hTbound i)
        let resP := buildZeroPad S M st unitPad hunit δ₁ hδ₁Pos hδ₁Supp
          (le_trans hδ₁LeT hTV) hδ₁Bound
        let ws₃ : Fin 3 → Wire n resP.size' :=
          ![liftWire resP.ext.le (ws p), liftWire resP.ext.le (ws q), resP.wire]
        have hv₃ : (fun i ↦ ∑ j : Fin 3, spVarVec resP.st'.prog (ws₃ j) i) =
            fun i ↦ spVarVec st.prog (ws p) i + spVarVec st.prog (ws q) i + δ₁ i := by
          funext i
          rw [Fin.sum_univ_three]
          change spVarVec resP.st'.prog (liftWire resP.ext.le (ws p)) i +
            spVarVec resP.st'.prog (liftWire resP.ext.le (ws q)) i +
            spVarVec resP.st'.prog resP.wire i = _
          rw [resP.ext.spVarVec_liftWire, resP.ext.spVarVec_liftWire, resP.var_eq]
        have hv₃LeV : (fun i ↦ ∑ j : Fin 3, spVarVec resP.st'.prog (ws₃ j) i) ≤ V := by
          rw [hv₃]
          intro i
          dsimp only
          have h1 : δ₁ i ≤ targetV i - ∑ j : Fin 5, spVarVec st.prog (ws j) i := hδ₁spec.1 i
          have h2 : ∑ j : Fin 5, spVarVec st.prog (ws j) i ≤ targetV i := hsumLe i
          have hsp := hsumSplit (fun j ↦ spVarVec st.prog (ws j) i)
          have htv : targetV i ≤ V i := hTV i
          omega
        have hbal₃ : ∀ j : Fin 3, 2 * varWeight (spVarVec resP.st'.prog (ws₃ j)) ≤
            ∑ j' : Fin 3, varWeight (spVarVec resP.st'.prog (ws₃ j')) := by
          intro j
          rw [Fin.sum_univ_three]
          change _ ≤ varWeight (spVarVec resP.st'.prog (liftWire resP.ext.le (ws p))) +
            varWeight (spVarVec resP.st'.prog (liftWire resP.ext.le (ws q))) +
            varWeight (spVarVec resP.st'.prog resP.wire)
          rw [resP.ext.spVarVec_liftWire, resP.ext.spVarVec_liftWire, resP.var_eq, hδ₁spec.2]
          have hle := hq.2.1
          fin_cases j
          · change 2 * varWeight (spVarVec resP.st'.prog (liftWire resP.ext.le (ws p))) ≤ _
            rw [resP.ext.spVarVec_liftWire]; omega
          · change 2 * varWeight (spVarVec resP.st'.prog (liftWire resP.ext.le (ws q))) ≤ _
            rw [resP.ext.spVarVec_liftWire]; omega
          · change 2 * varWeight (spVarVec resP.st'.prog resP.wire) ≤ _
            rw [resP.var_eq, hδ₁spec.2]; omega
        let stP := resP.st'.pushMul 3 (by omega) ws₃ hv₃LeV hbal₃
        { size' := resP.size' + 1
          st' := stP
          ext := resP.ext.trans (resP.st'.pushMul_extends 3 _ ws₃ hv₃LeV hbal₃)
          wire := .gate (Fin.last resP.size')
          poly_eq := by
            rw [BalancedState.spPoly_pushMul_last, Fin.prod_univ_three]
            change spPoly resP.st'.prog (liftWire resP.ext.le (ws p)) *
              spPoly resP.st'.prog (liftWire resP.ext.le (ws q)) *
              spPoly resP.st'.prog resP.wire = _
            rw [resP.ext.spPoly_liftWire, resP.ext.spPoly_liftWire, resP.poly_eq, mul_one]
          var_le := by rw [BalancedState.spVarVec_pushMul_last, hv₃]
          size_le := by have := resP.size_le; omega
          edge_le := by have := resP.edge_le; rw [BalancedState.edgeCount_pushMul]; omega }
    let ws4 : Fin 4 → Wire n pairRes.size' :=
      Fin.cons pairRes.wire (fun j : Fin 3 ↦ liftWire pairRes.ext.le (ws (eRem j).1))
    have hsumLe4 : (fun i ↦ ∑ j : Fin 4, spVarVec pairRes.st'.prog (ws4 j) i) ≤ targetV := by
      intro i
      dsimp only
      rw [Fin.sum_univ_succ]
      simp only [ws4, Fin.cons_zero, Fin.cons_succ, pairRes.ext.spVarVec_liftWire]
      have h1 : spVarVec pairRes.st'.prog pairRes.wire i ≤
          spVarVec st.prog (ws p) i + spVarVec st.prog (ws q) i + δ₁ i := pairRes.var_le i
      have h2 : δ₁ i ≤ targetV i - ∑ j : Fin 5, spVarVec st.prog (ws j) i := hδ₁spec.1 i
      have h3 : ∑ j : Fin 5, spVarVec st.prog (ws j) i ≤ targetV i := hsumLe i
      have hsp := hsumSplit (fun j ↦ spVarVec st.prog (ws j) i)
      omega
    have hchildHalf4 : ∀ j : Fin 4,
        2 * varWeight (spVarVec pairRes.st'.prog (ws4 j)) ≤ varWeight targetV := by
      intro j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [ws4, Fin.cons_zero]
        have h1 : varWeight (spVarVec pairRes.st'.prog pairRes.wire) ≤
            varWeight (fun i ↦ spVarVec st.prog (ws p) i + spVarVec st.prog (ws q) i + δ₁ i) :=
          varWeight_mono pairRes.var_le
        have h2 : varWeight (fun i ↦ spVarVec st.prog (ws p) i +
            spVarVec st.prog (ws q) i + δ₁ i) = 2 * varWeight (spVarVec st.prog (ws q)) := by
          change varWeight (spVarVec st.prog (ws p) + spVarVec st.prog (ws q) + δ₁) = _
          rw [varWeight_add, varWeight_add, hδ₁spec.2]
          have := hq.2.1; omega
        have := hq.2.2.1
        omega
      · simp only [ws4, Fin.cons_succ, pairRes.ext.spVarVec_liftWire]
        exact hchildHalf (eRem j').1
    let wireOne₁ := liftWire pairRes.ext.le wireOne
    have hOne₁ : spPoly pairRes.st'.prog wireOne₁ = 1 ∧ spVarVec pairRes.st'.prog wireOne₁ = 0 :=
      ⟨by rw [pairRes.ext.spPoly_liftWire, hOne.1],
       by rw [pairRes.ext.spVarVec_liftWire, hOne.2]⟩
    let unitPad₁ := fun i ↦ liftWire pairRes.ext.le (unitPad i)
    have hunit₁ : ∀ i ∈ S, spPoly pairRes.st'.prog (unitPad₁ i) = 1 ∧
        spVarVec pairRes.st'.prog (unitPad₁ i) = fun j ↦ if i = j then 1 else 0 := fun i hi ↦
      ⟨by rw [pairRes.ext.spPoly_liftWire]; exact (hunit i hi).1,
       by rw [pairRes.ext.spVarVec_liftWire]; exact (hunit i hi).2⟩
    let finalRes := buildProdLe4 S M pairRes.st' wireOne₁ hOne₁ unitPad₁ hunit₁
      targetV hTV hTsupp hTbound 4 le_rfl ws4 hsumLe4 hchildHalf4
    exact
      { size' := finalRes.size'
        st' := finalRes.st'
        ext := pairRes.ext.trans finalRes.ext
        wire := finalRes.wire
        poly_eq := by
          rw [finalRes.poly_eq, Fin.prod_univ_succ]
          simp only [ws4, Fin.cons_zero, Fin.cons_succ, pairRes.poly_eq,
            pairRes.ext.spPoly_liftWire]
          exact (hprodSplit (fun j ↦ spPoly st.prog (ws j))).symm
        var_le := finalRes.var_le
        size_le := by have := pairRes.size_le; have := finalRes.size_le; omega
        edge_le := by have := pairRes.edge_le; have := finalRes.edge_le; omega }

/-- Build a balanced product of 5 wires in Subcase B2: `wU` has weight `U` (`2 * U ≤ |targetV|`),
the other 4 wires `ws4` have weights `≤ U / 2` summing to `R < U` with `2 * (U - R) ≤ U`. -/
noncomputable def buildProdFiveB2 {K : Type*} [CommSemiring K] {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (S : Finset (Fin n)) (M : ℕ) (st : BalancedState K n V B g)
    (unitPad : Fin n → Wire n g)
    (hunit : ∀ i ∈ S, spPoly st.prog (unitPad i) = 1 ∧
      spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0)
    (targetV : Fin n → ℕ) (hTV : targetV ≤ V)
    (hTsupp : ∀ i, 0 < targetV i → i ∈ S) (hTbound : ∀ i, targetV i ≤ 2 ^ M)
    (wU : Wire n g) (ws4 : Fin 4 → Wire n g)
    (hsumLe : (fun i ↦ spVarVec st.prog wU i + ∑ j : Fin 4, spVarVec st.prog (ws4 j) i) ≤ targetV)
    (hUHalf : 2 * varWeight (spVarVec st.prog wU) ≤ varWeight targetV)
    (hRlt : ∑ j : Fin 4, varWeight (spVarVec st.prog (ws4 j)) < varWeight (spVarVec st.prog wU))
    (h4Half : ∀ j : Fin 4, 2 * varWeight (spVarVec st.prog (ws4 j)) ≤
      varWeight (spVarVec st.prog wU))
    (hdHalf : 2 * (varWeight (spVarVec st.prog wU) -
      ∑ j : Fin 4, varWeight (spVarVec st.prog (ws4 j))) ≤ varWeight (spVarVec st.prog wU)) :
    ProdResult st (spPoly st.prog wU * ∏ j : Fin 4, spPoly st.prog (ws4 j)) targetV
      ((M + 2) * (S.card + 1) + 2) (3 * ((M + 2) * (S.card + 1)) + 7) := by
  classical
  let U := varWeight (spVarVec st.prog wU)
  let R := ∑ j : Fin 4, varWeight (spVarVec st.prog (ws4 j))
  let sumVec : Fin n → ℕ :=
    fun i ↦ spVarVec st.prog wU i + ∑ j : Fin 4, spVarVec st.prog (ws4 j) i
  have hsumWt : varWeight sumVec = U + R := by
    change varWeight (spVarVec st.prog wU + fun i ↦ ∑ j : Fin 4, spVarVec st.prog (ws4 j) i) = _
    rw [varWeight_add, varWeight_sum]
  let Δ : Fin n → ℕ := fun i ↦ targetV i - sumVec i
  have hΔwt : varWeight Δ = varWeight targetV - (U + R) := by
    have hadd : ∀ i, Δ i + sumVec i = targetV i := fun i ↦ Nat.sub_add_cancel (hsumLe i)
    have hsum : varWeight Δ + varWeight sumVec = varWeight targetV := by
      simp only [varWeight_eq_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hadd i
    omega
  let d := U - R
  have hdLe : d ≤ varWeight Δ := by omega
  have hsub := exists_subvec_of_weight_le Δ hdLe
  let δ : Fin n → ℕ := Classical.choose hsub
  have hδspec : δ ≤ Δ ∧ varWeight δ = d := Classical.choose_spec hsub
  have hδPos : 0 < varWeight δ := by omega
  have hδLeT : δ ≤ targetV := fun i ↦ le_trans (hδspec.1 i) (Nat.sub_le _ _)
  have hδSupp : ∀ i, 0 < δ i → i ∈ S := fun i hi ↦ hTsupp i (lt_of_lt_of_le hi (hδLeT i))
  have hδBound : ∀ i, δ i ≤ 2 ^ M := fun i ↦ le_trans (hδLeT i) (hTbound i)
  let resP := buildZeroPad S M st unitPad hunit δ hδPos hδSupp (le_trans hδLeT hTV) hδBound
  let ws5 : Fin 5 → Wire n resP.size' :=
    Fin.snoc (fun j : Fin 4 ↦ liftWire resP.ext.le (ws4 j)) resP.wire
  have hPvec : (fun i ↦ ∑ j : Fin 5, spVarVec resP.st'.prog (ws5 j) i) =
      fun i ↦ (∑ j : Fin 4, spVarVec st.prog (ws4 j) i) + δ i := by
    funext i
    rw [Fin.sum_univ_castSucc]
    simp only [ws5, Fin.snoc_castSucc, Fin.snoc_last, resP.ext.spVarVec_liftWire, resP.var_eq]
  have hPwt : ∑ j : Fin 5, varWeight (spVarVec resP.st'.prog (ws5 j)) = U := by
    rw [← varWeight_sum, hPvec]
    change varWeight ((fun i ↦ ∑ j : Fin 4, spVarVec st.prog (ws4 j) i) + δ) = _
    rw [varWeight_add, varWeight_sum, hδspec.2]
    omega
  have hPleV : (fun i ↦ ∑ j : Fin 5, spVarVec resP.st'.prog (ws5 j) i) ≤ V := by
    rw [hPvec]
    intro i
    dsimp only
    have h1 : δ i ≤ targetV i - (spVarVec st.prog wU i + ∑ j : Fin 4, spVarVec st.prog (ws4 j) i) :=
      hδspec.1 i
    have h2 : spVarVec st.prog wU i + ∑ j : Fin 4, spVarVec st.prog (ws4 j) i ≤ targetV i :=
      hsumLe i
    have h3 : targetV i ≤ V i := hTV i
    omega
  have hPbal : ∀ a : Fin 5, 2 * varWeight (spVarVec resP.st'.prog (ws5 a)) ≤
      ∑ j : Fin 5, varWeight (spVarVec resP.st'.prog (ws5 j)) := by
    rw [hPwt]
    intro a
    refine Fin.lastCases ?_ (fun j ↦ ?_) a
    · simp only [ws5, Fin.snoc_last, resP.var_eq, hδspec.2, d]
      exact hdHalf
    · simp only [ws5, Fin.snoc_castSucc, resP.ext.spVarVec_liftWire]
      exact h4Half j
  let st₁ := resP.st'.pushMul 5 le_rfl ws5 hPleV hPbal
  let ext₁ := resP.st'.pushMul_extends 5 le_rfl ws5 hPleV hPbal
  let wU₁ : Wire n (resP.size' + 1) := liftWire (resP.ext.trans ext₁).le wU
  let wP₁ : Wire n (resP.size' + 1) := .gate (Fin.last resP.size')
  have hwU₁var : spVarVec st₁.prog wU₁ = spVarVec st.prog wU :=
    (resP.ext.trans ext₁).spVarVec_liftWire wU
  have hwP₁var : spVarVec st₁.prog wP₁ =
      fun i ↦ (∑ j : Fin 4, spVarVec st.prog (ws4 j) i) + δ i := by
    rw [BalancedState.spVarVec_pushMul_last, hPvec]
  let wsTop : Fin 2 → Wire n (resP.size' + 1) := ![wU₁, wP₁]
  have hTopLe : (fun i ↦ ∑ j : Fin 2, spVarVec st₁.prog (wsTop j) i) ≤ targetV := by
    intro i
    dsimp only
    rw [Fin.sum_univ_two]
    change spVarVec st₁.prog wU₁ i + spVarVec st₁.prog wP₁ i ≤ targetV i
    rw [hwU₁var, hwP₁var]
    dsimp only
    have h1 : δ i ≤ targetV i - (spVarVec st.prog wU i + ∑ j : Fin 4, spVarVec st.prog (ws4 j) i) :=
      hδspec.1 i
    have h2 : spVarVec st.prog wU i + ∑ j : Fin 4, spVarVec st.prog (ws4 j) i ≤ targetV i :=
      hsumLe i
    omega
  have hTopBal : ∀ a : Fin 2, 2 * varWeight (spVarVec st₁.prog (wsTop a)) ≤
      ∑ j : Fin 2, varWeight (spVarVec st₁.prog (wsTop j)) := by
    have hwPwt : varWeight (spVarVec st₁.prog wP₁) = U := by
      rw [hwP₁var]
      change varWeight ((fun i ↦ ∑ j : Fin 4, spVarVec st.prog (ws4 j) i) + δ) = _
      rw [varWeight_add, varWeight_sum, hδspec.2]
      omega
    intro a
    rw [Fin.sum_univ_two]
    change _ ≤ varWeight (spVarVec st₁.prog wU₁) + varWeight (spVarVec st₁.prog wP₁)
    rw [hwU₁var, hwPwt]
    fin_cases a
    · change 2 * varWeight (spVarVec st₁.prog wU₁) ≤ _; rw [hwU₁var]; omega
    · change 2 * varWeight (spVarVec st₁.prog wP₁) ≤ _; rw [hwPwt]; omega
  let st₂ := st₁.pushMul 2 (by omega) wsTop (le_trans hTopLe hTV) hTopBal
  exact
    { size' := resP.size' + 1 + 1
      st' := st₂
      ext := (resP.ext.trans ext₁).trans (st₁.pushMul_extends 2 _ wsTop _ hTopBal)
      wire := .gate (Fin.last (resP.size' + 1))
      poly_eq := by
        rw [BalancedState.spPoly_pushMul_last, Fin.prod_univ_two]
        change spPoly st₁.prog wU₁ * spPoly st₁.prog wP₁ = _
        rw [(resP.ext.trans ext₁).spPoly_liftWire, BalancedState.spPoly_pushMul_last,
          Fin.prod_univ_castSucc]
        simp only [ws5, Fin.snoc_castSucc, Fin.snoc_last, resP.ext.spPoly_liftWire,
          resP.poly_eq, mul_one]
      var_le := by rw [BalancedState.spVarVec_pushMul_last]; exact hTopLe
      size_le := by have := resP.size_le; omega
      edge_le := by
        have := resP.edge_le
        rw [BalancedState.edgeCount_pushMul, BalancedState.edgeCount_pushMul]
        omega }

/-! ### Degree-vector bounds and low-weight polynomial characterizations -/

/-- Every proof-tree's polynomial has variable degree bounded by its `degVec`. -/
theorem degreeOf_proofTree_value_le {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} {u : Wire n g} (T : ProofTree p u) (i : Fin n) :
    MvPolynomial.degreeOf i T.value ≤ T.degVec i := by
  induction T with
  | input j =>
    rw [ProofTree.value_input, ProofTree.degVec_input, MvPolynomial.degreeOf_le_iff]
    intro m hm
    have hsub : m ∈ ({Finsupp.single j 1} : Finset (Fin n →₀ ℕ)) :=
      MvPolynomial.support_monomial_subset hm
    rw [Finset.mem_singleton.mp hsub, Finsupp.single_apply]
  | const k hc =>
    rcases hl : lineGate (p.lines k) with c | ⟨_, _⟩ | ⟨_, _⟩
    · rw [ProofTree.value_const hc hl, ProofTree.degVec_const, MvPolynomial.degreeOf_C]
      exact le_rfl
    · rw [hl, ArithGate.isConst_add] at hc; cases hc
    · rw [hl, ArithGate.isConst_mul] at hc; cases hc
  | addLeft _ _ _ _ _ ih =>
    rw [ProofTree.value_addLeft, ProofTree.degVec_addLeft]; exact ih
  | addRight _ _ _ _ _ ih =>
    rw [ProofTree.value_addRight, ProofTree.degVec_addRight]; exact ih
  | mul _ _ _ _ _ _ ihL ihR =>
    rw [ProofTree.value_mul, ProofTree.degVec_mul, Pi.add_apply]
    exact (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add ihL ihR)

/-- Every snipped proof-tree's polynomial has variable degree bounded by its `degVec`. -/
theorem degreeOf_snippedProofTree_value_le {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} {v u : Wire n g}
    (T : SnippedProofTree p v u) (i : Fin n) :
    MvPolynomial.degreeOf i T.value ≤ T.degVec i := by
  induction T with
  | snip =>
    rw [SnippedProofTree.value_snip, SnippedProofTree.degVec_snip, ← MvPolynomial.C_1,
      MvPolynomial.degreeOf_C]
    exact le_rfl
  | addLeft _ _ _ _ _ _ ih =>
    rw [SnippedProofTree.value_addLeft, SnippedProofTree.degVec_addLeft]; exact ih
  | addRight _ _ _ _ _ _ ih =>
    rw [SnippedProofTree.value_addRight, SnippedProofTree.degVec_addRight]; exact ih
  | mul _ _ _ _ _ left _ ihR =>
    rw [SnippedProofTree.value_mul, SnippedProofTree.degVec_mul, Pi.add_apply]
    exact (MvPolynomial.degreeOf_mul_le i _ _).trans
      (Nat.add_le_add (degreeOf_proofTree_value_le left i) ihR)

/-- Helper: `degreeOf i` of a finite sum is bounded by `d` if every summand has `degreeOf i ≤ d`.
-/
theorem degreeOf_sum_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (i : σ) (d : ℕ)
    (h : ∀ x ∈ s, MvPolynomial.degreeOf i (f x) ≤ d) :
    MvPolynomial.degreeOf i (∑ x ∈ s, f x) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_add_le i _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)))

/-- The degree of `[u]` in variable `i` is at most `arithVarVec p u i`. -/
theorem degreeOf_gatePoly_le {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) (i : Fin n) :
    MvPolynomial.degreeOf i (gatePoly p u) ≤ arithVarVec p u i := by
  rw [gatePoly_eq_sum_proofTree, ← proofTreeVarVec_eq_arithVarVec, proofTreeVarVec_apply]
  refine degreeOf_sum_le Finset.univ _ i _ fun T _ ↦ ?_
  exact (degreeOf_proofTree_value_le T i).trans
    (Finset.le_sup (f := fun T : ProofTree p u ↦ T.degVec i) (Finset.mem_univ T))

/-- The degree of `[u : v]` in variable `i` is at most `snippedVarVec p u v i`. -/
theorem degreeOf_gateQuotient_le {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) (i : Fin n) :
    MvPolynomial.degreeOf i (gateQuotient p u v) ≤ snippedVarVec p u v i := by
  rw [gateQuotient_eq_sum_snippedProofTree, snippedVarVec_apply]
  refine degreeOf_sum_le Finset.univ _ i _ fun T _ ↦ ?_
  exact (degreeOf_snippedProofTree_value_le T i).trans
    (Finset.le_sup (f := fun T : SnippedProofTree p v u ↦ T.degVec i) (Finset.mem_univ T))

/-- A polynomial whose degree vector has `varWeight = 0` is a constant polynomial `C (P.coeff 0)`.
-/
theorem eq_C_of_varWeight_zero {K : Type*} [CommSemiring K] {n : ℕ}
    {P : MvPolynomial (Fin n) K} {d : Fin n → ℕ}
    (hdeg : ∀ i, MvPolynomial.degreeOf i P ≤ d i) (hwt : varWeight d = 0) :
    P = C (P.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C]
    simp only [Ne.symm hm, ↓reduceIte]
    by_contra hne
    have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    have hzero : ∀ i, m i = 0 := fun i ↦ by
      have h1 : m i ≤ MvPolynomial.degreeOf i P := MvPolynomial.monomial_le_degreeOf i hmem
      have h2 := hdeg i
      have h3 : d i ≤ varWeight d := by
        rw [varWeight_eq_sum]
        exact Finset.single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact hm (Finsupp.ext hzero)

/-- A polynomial whose degree vector has `varWeight = 1` is affine in the unique variable `i₀`
with `d i₀ = 1`. -/
theorem eq_linear_of_varWeight_one {K : Type*} [CommSemiring K] {n : ℕ}
    {P : MvPolynomial (Fin n) K} {d : Fin n → ℕ}
    (hdeg : ∀ i, MvPolynomial.degreeOf i P ≤ d i) (hwt : varWeight d = 1) :
    ∃ i₀ : Fin n, d = (fun j ↦ if i₀ = j then 1 else 0) ∧
      P = C (P.coeff (Finsupp.single i₀ 1)) * X i₀ + C (P.coeff 0) := by
  have hex : ∃ i₀ : Fin n, 0 < d i₀ := by
    by_contra hall
    push Not at hall
    have h0 : varWeight d = 0 := by
      rw [varWeight_eq_sum]
      exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hd_eq : d = fun j ↦ if i₀ = j then 1 else 0 := by
    have hsum : d i₀ + ∑ j ∈ Finset.univ.erase i₀, d j = 1 := by
      have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i₀)
      rw [← varWeight_eq_sum] at this
      omega
    funext j
    by_cases hji : i₀ = j
    · subst hji; simp only [↓reduceIte]; omega
    · simp only [hji, ↓reduceIte]
      have hjmem : j ∈ (Finset.univ : Finset (Fin n)).erase i₀ :=
        Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ j⟩
      have hjle : d j ≤ ∑ k ∈ Finset.univ.erase i₀, d k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hjmem
      omega
  refine ⟨i₀, hd_eq, ?_⟩
  ext m
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · by_cases hm1 : m = Finsupp.single i₀ 1
    · subst hm1
      have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i₀ 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp [hne]
    · have hrhs : (C (P.coeff (Finsupp.single i₀ 1)) * X i₀ + C (P.coeff 0)).coeff m = 0 := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X, MvPolynomial.coeff_C]
        split_ifs <;> simp_all
      rw [hrhs]
      by_contra hne
      have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hmle : ∀ j, m j ≤ if i₀ = j then 1 else 0 := fun j ↦ by
        have h1 := MvPolynomial.monomial_le_degreeOf j hmem
        have h2 := hdeg j
        rw [hd_eq] at h2
        exact le_trans h1 h2
      have hmi0 : m i₀ ≤ 1 := by simpa using hmle i₀
      have hother : ∀ j ≠ i₀, m j = 0 := fun j hj ↦ by
        have := hmle j; simp only [Ne.symm hj, ↓reduceIte] at this; omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmi0 with h0 | h1
      · exact hm0 (Finsupp.ext fun j ↦ by
          by_cases hji : j = i₀
          · subst hji; exact h0
          · exact hother j hji)
      · exact hm1 (Finsupp.ext fun j ↦ by
          by_cases hji : j = i₀
          · subst hji; simp [h1]
          · simp [hother j hji, Ne.symm hji])

/-! ### Binarization of unbounded fan-in $\Sigma\Pi$ circuits -/

private theorem fin_sup_castSucc_last {m : ℕ} (f : Fin (m + 1) → ℕ) :
    Finset.univ.sup f = max (Finset.univ.sup fun j : Fin m ↦ f j.castSucc) (f (Fin.last m)) := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ ↦ ?_
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · exact le_max_right _ _
    · exact le_max_of_le_left
        (Finset.le_sup (f := fun j : Fin m ↦ f j.castSucc) (Finset.mem_univ j'))
  · refine max_le (Finset.sup_le fun j' _ ↦ ?_) ?_
    · exact Finset.le_sup (f := f) (Finset.mem_univ j'.castSucc)
    · exact Finset.le_sup (f := f) (Finset.mem_univ (Fin.last m))

private theorem wire_lastCases_last {n g : ℕ} {α : Type*} (a : α) (f : Wire n g → α) :
    Wire.lastCases a f (.gate (Fin.last g)) = a := by
  simp [Wire.lastCases]

private theorem wire_lastCases_castSucc {n g : ℕ} {α : Type*} (a : α) (f : Wire n g → α)
    (w : Wire n g) : Wire.lastCases a f w.castSucc = f w := by
  cases w <;> simp [Wire.lastCases]

/-- Return bundle of a binary arithmetic program fold. -/
private structure BinFoldResult {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (poly : MvPolynomial (Fin n) K) (varV : Fin n → ℕ)
    (maxEdges : ℕ) where
  size' : ℕ
  prog' : Program (arithSignature K) n size'
  ext : ProgExtends p prog'
  wire : Wire n size'
  poly_eq : gatePoly prog' wire = poly
  var_eq : arithVarVec prog' wire = varV
  edge_le : edgeCountProgram prog' ≤ edgeCountProgram p + maxEdges

/-- Fold a nonempty finite family of wires using binary `.mul`, computing their product and sum of
`arithVarVec` in `2 * m` edges. -/
private noncomputable def binFoldMul {K : Type*} [CommSemiring K] {n : ℕ} :
    (m : ℕ) → {g : ℕ} → (p : Program (arithSignature K) n g) →
    (ws : Fin (m + 1) → Wire n g) →
    BinFoldResult p (∏ j : Fin (m + 1), gatePoly p (ws j))
      (fun i ↦ ∑ j : Fin (m + 1), arithVarVec p (ws j) i) (2 * m)
  | 0, g, p, ws =>
    { size' := g
      prog' := p
      ext := ProgExtends.refl p
      wire := ws 0
      poly_eq := by simp
      var_eq := by funext i; simp
      edge_le := le_rfl }
  | m + 1, g, p, ws =>
    let rp := binFoldMul m p (fun j : Fin (m + 1) ↦ ws j.castSucc)
    let wlast := liftWire rp.ext.le (ws (Fin.last (m + 1)))
    let line : Line (arithSignature K) n rp.size' := ⟨.mul, ![rp.wire, wlast]⟩
    let prog₂ := rp.prog'.gate line
    let ext₂ := ProgExtends.gate rp.prog' line
    { size' := rp.size' + 1
      prog' := prog₂
      ext := rp.ext.trans ext₂
      wire := .gate (Fin.last rp.size')
      poly_eq := by
        rw [gatePoly_eq_trace, Program.trace_gate_last]
        simp only [line, arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← gatePoly_eq_trace]
        rw [rp.poly_eq, gatePoly_eq_trace, rp.ext.trace_liftWire, ← gatePoly_eq_trace]
        exact (Fin.prod_univ_castSucc fun j ↦ gatePoly p (ws j)).symm
      var_eq := by
        funext i
        rw [show prog₂ = rp.prog'.gate line from rfl, arithVarVec_gate_last, varOpArith_mul]
        change arithVarVec rp.prog' rp.wire i + arithVarVec rp.prog' wlast i = _
        rw [rp.var_eq, arithVarVec_eq_trace, rp.ext.trace_liftWire, ← arithVarVec_eq_trace,
          Fin.sum_univ_castSucc]
      edge_le := by
        have := rp.edge_le
        simp only [prog₂, edgeCountProgram_gate, line, arithSignature, ArithOp.arity]
        omega }

/-- Fold a nonempty finite family of wires using binary `.add` with scalar edge weights `c`,
computing `∑ j, C (c j) * [ws j]` and coordinatewise `sup` of `arithVarVec` in `≤ 4 * (m + 1)`
edges. -/
private noncomputable def binFoldAdd {K : Type*} [CommSemiring K] {n : ℕ} :
    (m : ℕ) → {g : ℕ} → (p : Program (arithSignature K) n g) →
    (c : Fin (m + 1) → K) → (ws : Fin (m + 1) → Wire n g) →
    BinFoldResult p (∑ j : Fin (m + 1), C (c j) * gatePoly p (ws j))
      (fun i ↦ Finset.univ.sup fun j : Fin (m + 1) ↦ arithVarVec p (ws j) i) (4 * (m + 1))
  | 0, g, p, c, ws =>
    let lC : Line (arithSignature K) n g := ⟨.const (c 0), Fin.elim0⟩
    let prog₁ := p.gate lC
    let ext₁ := ProgExtends.gate p lC
    let wC : Wire n (g + 1) := .gate (Fin.last g)
    let w0 : Wire n (g + 1) := liftWire ext₁.le (ws 0)
    let lM : Line (arithSignature K) n (g + 1) := ⟨.mul, ![wC, w0]⟩
    let prog₂ := prog₁.gate lM
    let ext₂ := ProgExtends.gate prog₁ lM
    { size' := g + 1 + 1
      prog' := prog₂
      ext := ext₁.trans ext₂
      wire := .gate (Fin.last (g + 1))
      poly_eq := by
        rw [gatePoly_eq_trace, Program.trace_gate_last]
        simp only [lM, arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← gatePoly_eq_trace]
        have hC : gatePoly prog₁ wC = C (c 0) := by
          rw [gatePoly_eq_trace, Program.trace_gate_last]; rfl
        rw [hC, gatePoly_eq_trace, ext₁.trace_liftWire, ← gatePoly_eq_trace, Fin.sum_univ_one]
      var_eq := by
        funext i
        rw [show prog₂ = prog₁.gate lM from rfl, arithVarVec_gate_last, varOpArith_mul]
        change arithVarVec prog₁ wC i + arithVarVec prog₁ w0 i = _
        have hC : arithVarVec prog₁ wC i = 0 := by
          rw [show prog₁ = p.gate lC from rfl, arithVarVec_gate_last, varOpArith_const]; rfl
        rw [hC, zero_add, arithVarVec_eq_trace, ext₁.trace_liftWire, ← arithVarVec_eq_trace]
        have hu : (Finset.univ : Finset (Fin (0 + 1))) = {0} := by
          ext j; fin_cases j; simp
        rw [hu, Finset.sup_singleton]
      edge_le := by
        simp only [prog₂, prog₁, edgeCountProgram_gate, lC, lM, arithSignature, ArithOp.arity]
        omega }
  | m + 1, g, p, c, ws =>
    let rp := binFoldAdd m p (fun j : Fin (m + 1) ↦ c j.castSucc)
      (fun j : Fin (m + 1) ↦ ws j.castSucc)
    let lC : Line (arithSignature K) n rp.size' := ⟨.const (c (Fin.last (m + 1))), Fin.elim0⟩
    let prog₂ := rp.prog'.gate lC
    let ext₂ := ProgExtends.gate rp.prog' lC
    let wC : Wire n (rp.size' + 1) := .gate (Fin.last rp.size')
    let wlast : Wire n (rp.size' + 1) := liftWire (rp.ext.trans ext₂).le (ws (Fin.last (m + 1)))
    let lM : Line (arithSignature K) n (rp.size' + 1) := ⟨.mul, ![wC, wlast]⟩
    let prog₃ := prog₂.gate lM
    let ext₃ := ProgExtends.gate prog₂ lM
    let wterm : Wire n (rp.size' + 1 + 1) := .gate (Fin.last (rp.size' + 1))
    let wprev₃ : Wire n (rp.size' + 1 + 1) := liftWire (ext₂.trans ext₃).le rp.wire
    let lA : Line (arithSignature K) n (rp.size' + 1 + 1) := ⟨.add, ![wprev₃, wterm]⟩
    let prog₄ := prog₃.gate lA
    let ext₄ := ProgExtends.gate prog₃ lA
    { size' := rp.size' + 1 + 1 + 1
      prog' := prog₄
      ext := ((rp.ext.trans ext₂).trans ext₃).trans ext₄
      wire := .gate (Fin.last (rp.size' + 1 + 1))
      poly_eq := by
        rw [gatePoly_eq_trace, Program.trace_gate_last]
        simp only [lA, arithInterpretationWith_add, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← gatePoly_eq_trace]
        have hM : gatePoly prog₃ wterm = gatePoly prog₂ wC * gatePoly prog₂ wlast := by
          rw [gatePoly_eq_trace, Program.trace_gate_last]
          simp only [lM, arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
            ← gatePoly_eq_trace]
        have hC : gatePoly prog₂ wC = C (c (Fin.last (m + 1))) := by
          rw [gatePoly_eq_trace, Program.trace_gate_last]; rfl
        rw [gatePoly_eq_trace, (ext₂.trans ext₃).trace_liftWire, ← gatePoly_eq_trace, rp.poly_eq,
          hM, hC, gatePoly_eq_trace, (rp.ext.trans ext₂).trace_liftWire, ← gatePoly_eq_trace]
        exact (Fin.sum_univ_castSucc fun j ↦ C (c j) * gatePoly p (ws j)).symm
      var_eq := by
        funext i
        rw [show prog₄ = prog₃.gate lA from rfl, arithVarVec_gate_last, varOpArith_add]
        change max (arithVarVec prog₃ wprev₃ i) (arithVarVec prog₃ wterm i) = _
        have hM : arithVarVec prog₃ wterm i =
            arithVarVec prog₂ wC i + arithVarVec prog₂ wlast i := by
          rw [show prog₃ = prog₂.gate lM from rfl, arithVarVec_gate_last, varOpArith_mul]; rfl
        have hC : arithVarVec prog₂ wC i = 0 := by
          rw [show prog₂ = rp.prog'.gate lC from rfl, arithVarVec_gate_last, varOpArith_const]; rfl
        rw [arithVarVec_eq_trace, (ext₂.trans ext₃).trace_liftWire, ← arithVarVec_eq_trace,
          rp.var_eq, hM, hC, zero_add, arithVarVec_eq_trace, (rp.ext.trans ext₂).trace_liftWire,
          ← arithVarVec_eq_trace]
        exact (fin_sup_castSucc_last (fun j ↦ arithVarVec p (ws j) i)).symm
      edge_le := by
        have := rp.edge_le
        simp only [prog₄, prog₃, prog₂, edgeCountProgram_gate, lC, lM, lA, arithSignature,
          ArithOp.arity]
        omega }

/-- Return bundle of `binarizeProgram`. -/
private structure BinarizeResult {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) where
  size' : ℕ
  prog' : Program (arithSignature K) n size'
  mapW : Wire n g → Wire n size'
  poly_eq : ∀ w, gatePoly prog' (mapW w) = spPoly p w
  var_eq : ∀ w, arithVarVec prog' (mapW w) = spVarVec p w
  edge_le : edgeCountProgram prog' ≤ 4 * edgeCountProgram p

/-- Binarize any `Program (sigmaPiSignature K) n g` into an equivalent binary arithmetic program
preserving both formal polynomials and syntactic `Var` vectors on every wire, with edge count at
most `4 * edgeCountProgram p`. -/
private noncomputable def binarizeProgram {K : Type*} [CommSemiring K] {n : ℕ} :
    ∀ {g : ℕ} (p : Program (sigmaPiSignature K) n g), BinarizeResult p
  | 0, .empty =>
    { size' := 0
      prog' := .empty
      mapW := id
      poly_eq := fun w ↦ by cases w with | input i => simp | gate k => exact k.elim0
      var_eq := fun w ↦ by cases w with | input i => simp | gate k => exact k.elim0
      edge_le := by simp }
  | _ + 1, .gate q line =>
    let rq := binarizeProgram q
    match line with
    | ⟨.const a, _⟩ =>
      let l : Line (arithSignature K) n rq.size' := ⟨.const a, Fin.elim0⟩
      let prog' := rq.prog'.gate l
      let ext := ProgExtends.gate rq.prog' l
      { size' := rq.size' + 1
        prog' := prog'
        mapW := Wire.lastCases (.gate (Fin.last rq.size')) (fun w' ↦ liftWire ext.le (rq.mapW w'))
        poly_eq := fun w ↦ by
          induction w using Wire.lastCases with
          | last =>
            rw [wire_lastCases_last, spPoly_gate_last, sigmaPiInterpretationWith_const,
              gatePoly_eq_trace, Program.trace_gate_last]; rfl
          | castSucc w' =>
            rw [wire_lastCases_castSucc, spPoly_gate_castSucc, gatePoly_eq_trace,
              ext.trace_liftWire, ← gatePoly_eq_trace]
            exact rq.poly_eq w'
        var_eq := fun w ↦ by
          induction w using Wire.lastCases with
          | last =>
            rw [wire_lastCases_last, spVarVec_gate_last, varOpSP_const,
              show prog' = rq.prog'.gate l from rfl, arithVarVec_gate_last, varOpArith_const]
          | castSucc w' =>
            rw [wire_lastCases_castSucc, spVarVec_gate_castSucc, arithVarVec_eq_trace,
              ext.trace_liftWire, ← arithVarVec_eq_trace]
            exact rq.var_eq w'
        edge_le := by
          have := rq.edge_le
          simp only [prog', edgeCountProgram_gate, l, arithSignature, ArithOp.arity,
            sigmaPiSignature, SigmaPiOp.arity]
          omega }
    | ⟨.mul 0, _⟩ =>
      let l : Line (arithSignature K) n rq.size' := ⟨.const 1, Fin.elim0⟩
      let prog' := rq.prog'.gate l
      let ext := ProgExtends.gate rq.prog' l
      { size' := rq.size' + 1
        prog' := prog'
        mapW := Wire.lastCases (.gate (Fin.last rq.size')) (fun w' ↦ liftWire ext.le (rq.mapW w'))
        poly_eq := fun w ↦ by
          induction w using Wire.lastCases with
          | last =>
            rw [wire_lastCases_last, spPoly_gate_last, sigmaPiInterpretationWith_mul,
              gatePoly_eq_trace, Program.trace_gate_last]
            simp [l]
          | castSucc w' =>
            rw [wire_lastCases_castSucc, spPoly_gate_castSucc, gatePoly_eq_trace,
              ext.trace_liftWire, ← gatePoly_eq_trace]
            exact rq.poly_eq w'
        var_eq := fun w ↦ by
          induction w using Wire.lastCases with
          | last =>
            rw [wire_lastCases_last, spVarVec_gate_last, show prog' = rq.prog'.gate l from rfl,
              arithVarVec_gate_last, varOpArith_const]
            funext i; rw [varOpSP_mul]; simp
          | castSucc w' =>
            rw [wire_lastCases_castSucc, spVarVec_gate_castSucc, arithVarVec_eq_trace,
              ext.trace_liftWire, ← arithVarVec_eq_trace]
            exact rq.var_eq w'
        edge_le := by
          have := rq.edge_le
          simp only [prog', edgeCountProgram_gate, l, arithSignature, ArithOp.arity,
            sigmaPiSignature, SigmaPiOp.arity]
          omega }
    | ⟨.mul (m + 1), wires⟩ =>
      let rf := binFoldMul m rq.prog' (fun a ↦ rq.mapW (wires a))
      { size' := rf.size'
        prog' := rf.prog'
        mapW := Wire.lastCases rf.wire (fun w' ↦ liftWire rf.ext.le (rq.mapW w'))
        poly_eq := fun w ↦ by
          induction w using Wire.lastCases with
          | last =>
            rw [wire_lastCases_last, spPoly_gate_last, sigmaPiInterpretationWith_mul, rf.poly_eq]
            exact Finset.prod_congr rfl fun a _ ↦ rq.poly_eq (wires a)
          | castSucc w' =>
            rw [wire_lastCases_castSucc, spPoly_gate_castSucc, gatePoly_eq_trace,
              rf.ext.trace_liftWire, ← gatePoly_eq_trace]
            exact rq.poly_eq w'
        var_eq := fun w ↦ by
          induction w using Wire.lastCases with
          | last =>
            rw [wire_lastCases_last, spVarVec_gate_last, rf.var_eq]
            funext i
            rw [varOpSP_mul]
            exact Finset.sum_congr rfl fun a _ ↦ congrFun (rq.var_eq (wires a)) i
          | castSucc w' =>
            rw [wire_lastCases_castSucc, spVarVec_gate_castSucc, arithVarVec_eq_trace,
              rf.ext.trace_liftWire, ← arithVarVec_eq_trace]
            exact rq.var_eq w'
        edge_le := by
          have := rq.edge_le
          have := rf.edge_le
          simp only [edgeCountProgram_gate, sigmaPiSignature, SigmaPiOp.arity]
          omega }
    | ⟨.add 0 _, _⟩ =>
      let l : Line (arithSignature K) n rq.size' := ⟨.const 0, Fin.elim0⟩
      let prog' := rq.prog'.gate l
      let ext := ProgExtends.gate rq.prog' l
      { size' := rq.size' + 1
        prog' := prog'
        mapW := Wire.lastCases (.gate (Fin.last rq.size')) (fun w' ↦ liftWire ext.le (rq.mapW w'))
        poly_eq := fun w ↦ by
          induction w using Wire.lastCases with
          | last =>
            rw [wire_lastCases_last, spPoly_gate_last, sigmaPiInterpretationWith_add,
              gatePoly_eq_trace, Program.trace_gate_last]
            simp [l]
          | castSucc w' =>
            rw [wire_lastCases_castSucc, spPoly_gate_castSucc, gatePoly_eq_trace,
              ext.trace_liftWire, ← gatePoly_eq_trace]
            exact rq.poly_eq w'
        var_eq := fun w ↦ by
          induction w using Wire.lastCases with
          | last =>
            rw [wire_lastCases_last, spVarVec_gate_last, show prog' = rq.prog'.gate l from rfl,
              arithVarVec_gate_last, varOpArith_const]
            funext i; rw [varOpSP_add]; simp
          | castSucc w' =>
            rw [wire_lastCases_castSucc, spVarVec_gate_castSucc, arithVarVec_eq_trace,
              ext.trace_liftWire, ← arithVarVec_eq_trace]
            exact rq.var_eq w'
        edge_le := by
          have := rq.edge_le
          simp only [prog', edgeCountProgram_gate, l, arithSignature, ArithOp.arity,
            sigmaPiSignature, SigmaPiOp.arity]
          omega }
    | ⟨.add (m + 1) c, wires⟩ =>
      let rf := binFoldAdd m rq.prog' c (fun a ↦ rq.mapW (wires a))
      { size' := rf.size'
        prog' := rf.prog'
        mapW := Wire.lastCases rf.wire (fun w' ↦ liftWire rf.ext.le (rq.mapW w'))
        poly_eq := fun w ↦ by
          induction w using Wire.lastCases with
          | last =>
            rw [wire_lastCases_last, spPoly_gate_last, sigmaPiInterpretationWith_add, rf.poly_eq]
            exact Finset.sum_congr rfl fun a _ ↦ congrArg (C (c a) * ·) (rq.poly_eq (wires a))
          | castSucc w' =>
            rw [wire_lastCases_castSucc, spPoly_gate_castSucc, gatePoly_eq_trace,
              rf.ext.trace_liftWire, ← gatePoly_eq_trace]
            exact rq.poly_eq w'
        var_eq := fun w ↦ by
          induction w using Wire.lastCases with
          | last =>
            rw [wire_lastCases_last, spVarVec_gate_last, rf.var_eq]
            funext i
            rw [varOpSP_add]
            exact Finset.sup_congr rfl fun a _ ↦ congrFun (rq.var_eq (wires a)) i
          | castSucc w' =>
            rw [wire_lastCases_castSucc, spVarVec_gate_castSucc, arithVarVec_eq_trace,
              rf.ext.trace_liftWire, ← arithVarVec_eq_trace]
            exact rq.var_eq w'
        edge_le := by
          have := rq.edge_le
          have := rf.edge_le
          simp only [edgeCountProgram_gate, sigmaPiSignature, SigmaPiOp.arity]
          omega }

/-- Binarize an `SPCircuit K n` into an equivalent binary arithmetic circuit with edge count at
most `4 * edgeCount C` and identical syntactic `Var` vector at the output wire. -/
noncomputable def binarizeSP {K : Type*} [CommSemiring K] {n : ℕ} (C : SPCircuit K n) :
    Circuit (arithSignature K) n 1 :=
  let r := binarizeProgram C.program
  { size := r.size'
    program := r.prog'
    outputs := fun _ ↦ r.mapW (C.outputs 0) }

/-- `binarizeSP C` computes the same formal polynomial as `C`. -/
theorem polynomial_binarizeSP {K : Type*} [CommSemiring K] {n : ℕ} (C : SPCircuit K n) :
    (binarizeSP C).polynomial 0 = C.polynomial := by
  rw [arithCircuit_polynomial_eq_gatePoly, spCircuit_polynomial_eq_spPoly]
  exact (binarizeProgram C.program).poly_eq (C.outputs 0)

/-- `binarizeSP C` has the same output `Var` vector as `C`. -/
theorem arithVarVec_binarizeSP_out {K : Type*} [CommSemiring K] {n : ℕ} (C : SPCircuit K n) :
    arithVarVec (binarizeSP C).program ((binarizeSP C).outputs 0) =
      spVarVec C.program (C.outputs 0) :=
  (binarizeProgram C.program).var_eq (C.outputs 0)

/-- `binarizeSP C` has edge count at most `4 * edgeCount C`. -/
theorem edgeCount_binarizeSP_le {K : Type*} [CommSemiring K] {n : ℕ} (C : SPCircuit K n) :
    edgeCount (binarizeSP C) ≤ 4 * edgeCount C := by
  rw [edgeCount_eq, edgeCount_eq]
  exact (binarizeProgram C.program).edge_le

end CslibFrontier.Circuits.Arithmetic.Multilinear

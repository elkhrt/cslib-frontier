/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABPHittingSet.Nisan
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABPHittingSet.RankPreserving
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABPHittingSet.RankCondenser
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Read-once oblivious algebraic branching programs, Nisan's theorem, and condenser hitting sets

This module unifies three foundational components of the algebraic theory of read-once oblivious
algebraic branching programs (`ROABP`) over arbitrary fields `F`:

1. **Layered `ROABP`s and Nisan's width-rank characterization** (re-exported from
   `CslibFrontier.Computability.Circuit.Arithmetic.ROABPHittingSet.Nisan`): layered matrix
   products `∏ M_k(X_{π k})` with variable cut widths, exact equivalence between minimal width at
   cut `k` and the rank of the prefix-suffix coefficient matrix `cutMatrix π k δ f` (`cutRank`),
   minimal max-width and size theorems, and exact characterization of `MvPolynomial.SplitRankLE`
   and `IsAnyOrderROABP`.
2. **Rank-preserving variable-reduction maps and Lagrange–Vandermonde rank condensers**
   (re-exported from `CslibFrontier.Computability.Circuit.Arithmetic.ROABPHittingSet.RankPreserving`
   and `CslibFrontier.Computability.Circuit.Arithmetic.ROABPHittingSet.RankCondenser`): general
   coefficient-span invariance, disjoint-block product closure, the Kronecker substitution, and the
   Lagrange–Vandermonde rank condenser over any field `F` of arbitrary characteristic.
3. **Iterated binary-tree variable reduction and hitting sets for `ROABP`s** (defined and proved
   below): composing `L = ⌈log₂ n⌉` levels of the two-to-one Lagrange–Vandermonde condenser yields
   an explicit variable-reduction map `roabpVarReduction α π d` sending `n` variables to
   `⌈log₂ n⌉ + 1` variables (`treeReductionMap`, `isRankPreserving_treeReductionMap`). Evaluating on
   a grid `S ^ (⌈log₂ n⌉ + 1)` gives an explicit hitting set `roabpCondenserHittingSet α π d S`
   of size at most `|S| ^ (⌈log₂ n⌉ + 1)` over any sufficiently large field `F` of any
   characteristic (`isHittingSet_roabpCondenserHittingSet`,
   `isHittingSet_roabpCondenserHittingSet_of_cutRank`), together with concrete non-vacuity examples.

## Main definitions

* `Cslib.Circuits.Arithmetic.treeReductionDegBound`: recursive degree bound for `treeReductionMap`.
* `Cslib.Circuits.Arithmetic.treeReductionMap`: binary-tree variable reduction `2 ^ L → L + 1`.
* `Cslib.Circuits.Arithmetic.roabpVarReduction`: general-`n`, general-order variable reduction
  `n → ⌈log₂ n⌉ + 1`.
* `Cslib.Circuits.Arithmetic.roabpCondenserHittingSet`: explicit hitting set from evaluating
  `roabpVarReduction` on a grid `S ^ (⌈log₂ n⌉ + 1)`.

## Main results

* `Cslib.Circuits.Arithmetic.isRankPreserving_treeReductionMap`: `treeReductionMap` preserves the
  exact coefficient-matrix span of every width-`w` layered matrix product with `w ^ 2 ≤ R`.
* `Cslib.Circuits.Arithmetic.roabpVarReduction_ne_zero_iff`: `roabpVarReduction` preserves
  nonzeroness of every `ROABP` polynomial in order `π` of width `w` (`w ^ 2 ≤ R`) and degree `≤ d`.
* `Cslib.Circuits.Arithmetic.isHittingSet_roabpCondenserHittingSet`,
  `Cslib.Circuits.Arithmetic.isHittingSet_roabpCondenserHittingSet_of_cutRank`,
  `Cslib.Circuits.Arithmetic.card_roabpCondenserHittingSet_le`: explicit hitting sets over any
  sufficiently large field of arbitrary characteristic, for both `ROABP`s and bounded-`cutRank`
  polynomials.
-/

public section

open scoped Polynomial

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

universe u

/-! ### Binary-tree rank-preserving variable reduction -/

section TreeReduction

/-- Recursive total-degree bound for each coordinate of the `L`-level binary-tree variable
reduction map using `R` interpolation nodes and initial individual degree `d`. -/
@[expose] def treeReductionDegBound (R : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | d, L + 1 => R * treeReductionDegBound R (2 * d * R) L + R * (d + 1)

/-- Closed-form polynomial-in-`d`, quasipolynomial-in-`2 ^ L` upper bound on
`treeReductionDegBound`. -/
theorem treeReductionDegBound_le (R : ℕ) :
    ∀ (d L : ℕ), treeReductionDegBound R d L ≤ (d + 1) * (2 * R + 1) ^ (2 * L)
  | d, 0 => by simp [treeReductionDegBound]
  | d, L + 1 => by
    rw [treeReductionDegBound]
    have ih := treeReductionDegBound_le R (2 * d * R) L
    have h1 : R * treeReductionDegBound R (2 * d * R) L ≤
        R * ((2 * d * R + 1) * (2 * R + 1) ^ (2 * L)) :=
      Nat.mul_le_mul_left R ih
    have h2 : R * (d + 1) ≤ R * (d + 1) * (2 * R + 1) ^ (2 * L) :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by positivity))
    have hpow : (2 * R + 1) ^ (2 * (L + 1)) = (2 * R + 1) ^ 2 * (2 * R + 1) ^ (2 * L) := by
      rw [← pow_add]; congr 1; omega
    have hcoef : R * (2 * d * R + 1) + R * (d + 1) ≤ (d + 1) * (2 * R + 1) ^ 2 := by
      nlinarith
    calc R * treeReductionDegBound R (2 * d * R) L + R * (d + 1)
        ≤ R * ((2 * d * R + 1) * (2 * R + 1) ^ (2 * L)) +
            R * (d + 1) * (2 * R + 1) ^ (2 * L) := Nat.add_le_add h1 h2
      _ = (R * (2 * d * R + 1) + R * (d + 1)) * (2 * R + 1) ^ (2 * L) := by ring
      _ ≤ ((d + 1) * (2 * R + 1) ^ 2) * (2 * R + 1) ^ (2 * L) :=
          Nat.mul_le_mul_right _ hcoef
      _ = (d + 1) * (2 * R + 1) ^ (2 * (L + 1)) := by rw [hpow]; ring

/-- Binary-tree rank-preserving variable-reduction map reducing `2 ^ L` variables (of individual
degree at most `d`) to `L + 1` variables using `R` distinct interpolation nodes `α : Fin R ↪ F`. -/
@[expose] noncomputable def treeReductionMap {F : Type u} [Field F] {R : ℕ} (α : Fin R ↪ F) :
    (d L : ℕ) → Fin (2 ^ L) → MvPolynomial (Fin (L + 1)) F
  | _, 0, _ => X 0
  | d, L + 1, i =>
    let p : Fin (2 ^ L) := ⟨i.val / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using i.isLt)⟩
    let g : MvPolynomial (Fin (L + 2)) F :=
      rename Fin.castSucc (treeReductionMap α (2 * d * R) L p)
    let exp : ℕ := if i.val % 2 = 0 then 1 else d + 1
    ∑ b : Fin R,
      Polynomial.aeval g (Lagrange.basis Finset.univ α b) *
        X (Fin.last (L + 1)) ^ ((b.val + 1) * exp)

private theorem totalDegree_polynomial_aeval_le {F : Type*} [Field F] {σ : Type*}
    (g : MvPolynomial σ F) (p : F[X]) :
    (Polynomial.aeval g p).totalDegree ≤ p.natDegree * g.totalDegree := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun e he => ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_pow g e).trans
    (Nat.mul_le_mul_right _ (Polynomial.le_natDegree_of_mem_supp e he))

/-- Every coordinate of `treeReductionMap α d L` has total degree at most
`treeReductionDegBound R d L`. -/
theorem totalDegree_treeReductionMap_le {F : Type u} [Field F] {R : ℕ} (α : Fin R ↪ F) :
    ∀ (d L : ℕ) (i : Fin (2 ^ L)),
      (treeReductionMap α d L i).totalDegree ≤ treeReductionDegBound R d L
  | _, 0, _ => by
    simp [treeReductionMap, treeReductionDegBound]
  | d, L + 1, i => by
    rw [treeReductionMap, treeReductionDegBound]
    refine totalDegree_finsetSum_le fun b _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    let g : MvPolynomial (Fin (L + 2)) F :=
      rename Fin.castSucc
        (treeReductionMap α (2 * d * R) L
          ⟨i.val / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using i.isLt)⟩)
    have hg : g.totalDegree ≤ treeReductionDegBound R (2 * d * R) L :=
      (totalDegree_rename_le _ _).trans (totalDegree_treeReductionMap_le α (2 * d * R) L _)
    have h1 : (Polynomial.aeval g (Lagrange.basis Finset.univ α b)).totalDegree ≤
        R * treeReductionDegBound R (2 * d * R) L :=
      (totalDegree_polynomial_aeval_le g _).trans
        (Nat.mul_le_mul (natDegree_lagrange_basis_le α b) hg)
    have h2 : (X (Fin.last (L + 1)) ^ ((b.val + 1) *
        (if i.val % 2 = 0 then 1 else d + 1)) : MvPolynomial (Fin (L + 2)) F).totalDegree ≤
        R * (d + 1) := by
      refine (totalDegree_pow _ _).trans ?_
      rw [totalDegree_X, mul_one]
      have hb : b.val + 1 ≤ R := b.isLt
      have hexp : (if i.val % 2 = 0 then 1 else d + 1) ≤ d + 1 := by
        split_ifs <;> omega
      exact Nat.mul_le_mul hb hexp
    exact Nat.add_le_add h1 h2

/-- Mapping coefficients of `treeReductionMap` along a field embedding commutes with the
construction. -/
private theorem map_treeReductionMap {F K : Type u} [Field F] [Field K] [Algebra F K] {R : ℕ}
    (α : Fin R ↪ F) :
    ∀ (d L : ℕ) (i : Fin (2 ^ L)),
      MvPolynomial.map (algebraMap F K) (treeReductionMap α d L i) =
        treeReductionMap (α.trans ⟨algebraMap F K, (algebraMap F K).injective⟩) d L i
  | _, 0, _ => by simp [treeReductionMap]
  | d, L + 1, i => by
    rw [treeReductionMap, treeReductionMap, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_pow, MvPolynomial.map_X]
    congr 1
    have hcomm : ∀ (p : F[X]) (g : MvPolynomial (Fin (L + 2)) F),
        MvPolynomial.map (algebraMap F K) (Polynomial.aeval g p) =
          Polynomial.aeval (MvPolynomial.map (algebraMap F K) g)
            (p.map (algebraMap F K)) := by
      intro p g
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [Polynomial.map_add, map_add, hp₁, hp₂]
      | monomial e a =>
        simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
          algebraMap_eq, MvPolynomial.map_C]
    rw [hcomm, map_lagrange_basis]
    have hren : MvPolynomial.map (algebraMap F K)
        (rename Fin.castSucc (treeReductionMap α (2 * d * R) L
          ⟨i.val / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using i.isLt)⟩)) =
        rename Fin.castSucc (MvPolynomial.map (algebraMap F K)
          (treeReductionMap α (2 * d * R) L
            ⟨i.val / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using i.isLt)⟩)) :=
      MvPolynomial.map_rename (algebraMap F K) Fin.castSucc _
    rw [hren, map_treeReductionMap α (2 * d * R) L]
    rfl

private theorem map_mem_supported {F K : Type*} [CommSemiring F] [CommSemiring K]
    [Algebra F K] {σ : Type*} {S : Set σ} {p : MvPolynomial σ F}
    (hp : p ∈ supported F S) :
    MvPolynomial.map (algebraMap F K) p ∈ supported K S := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [MvPolynomial.map_X]
    exact Algebra.subset_adjoin ⟨i, hi, rfl⟩
  | algebraMap r =>
    rw [algebraMap_eq, MvPolynomial.map_C, ← algebraMap_eq]
    exact algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- An injective variable renaming preserves `coeffSpan` identically. -/
private theorem coeffSpan_rename_of_injective {F : Type*} [Field F] {σ τ : Type*} {r c : ℕ}
    {f : σ → τ} (hf : Function.Injective f) (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)) :
    coeffSpan (M.map (rename f)) = coeffSpan M := by
  classical
  refine le_antisymm ?_ ?_
  · have hEq : M.map (rename f) = substMatrix (fun i => X (f i)) M := by
      refine Matrix.ext fun i j => ?_
      simp only [substMatrix, Matrix.map_apply, rename_eq_aeval]
      rfl
    rw [hEq]
    exact coeffSpan_substMatrix_le _ _
  · rw [coeffSpan, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hEq : coeffMatrix (M.map (rename f)) (Finsupp.mapDomain f m) = coeffMatrix M m := by
      refine Matrix.ext fun i j => ?_
      simp only [coeffMatrix, Matrix.map_apply]
      exact coeff_rename_mapDomain f hf (M i j) m
    rw [← hEq]
    exact Submodule.subset_span ⟨Finsupp.mapDomain f m, rfl⟩

/-- Specializing the last variable of `Fin (L + 2)` to `RatFunc.X` does not enlarge the
base-changed coefficient span. -/
private theorem coeffSpan_map_specLast_le {F : Type u} [Field F] {L r c : ℕ}
    (P : Matrix (Fin r) (Fin c) (MvPolynomial (Fin (L + 2)) F)) :
    let specLast : MvPolynomial (Fin (L + 2)) F →ₐ[F] MvPolynomial (Fin (L + 1)) (RatFunc F) :=
      aeval (Fin.snoc (fun j : Fin (L + 1) => (X j : MvPolynomial (Fin (L + 1)) (RatFunc F)))
        (C RatFunc.X))
    coeffSpan (P.map specLast) ≤ baseChangeSpan (RatFunc F) (coeffSpan P) := by
  classical
  intro specLast
  let S : Finset (Fin (L + 2) →₀ ℕ) :=
    Finset.univ.biUnion fun ij : Fin r × Fin c => (P ij.1 ij.2).support
  have hP : ∀ i j, P i j = ∑ m ∈ S, monomial m ((P i j).coeff m) := fun i j => by
    conv_lhs => rw [(P i j).as_sum]
    refine Finset.sum_subset
      (fun m hm => Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hm⟩)
      fun m _ hm => by rw [notMem_support_iff.mp hm, monomial_zero]
  rw [coeffSpan, Submodule.span_le]
  rintro _ ⟨m', rfl⟩
  have hEq : coeffMatrix (P.map specLast) m' =
      ∑ m ∈ S, ((specLast (monomial m (1 : F))).coeff m') •
        (coeffMatrix P m).map (algebraMap F (RatFunc F)) := by
    refine Matrix.ext fun i j => ?_
    simp only [coeffMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [hP i j]
    rw [map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsmul : monomial m ((P i j).coeff m) = ((P i j).coeff m) • monomial m (1 : F) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, coeff_smul, Algebra.smul_def, mul_comm]
  rw [hEq]
  exact Submodule.sum_mem _ fun m _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨coeffMatrix P m,
      Submodule.subset_span ⟨m, rfl⟩, rfl⟩)

/-- **Rank preservation of the binary-tree variable-reduction map**: over any field `F` with `R`
distinct elements `α : Fin R ↪ F`, `treeReductionMap α d L` reduces `2 ^ L` variables to `L + 1`
variables while preserving the exact coefficient-matrix span of every width-`w` layered matrix
product `roabpProd M (List.finRange (2 ^ L))` with `w * w ≤ R` and layer degree at most `d`. -/
theorem isRankPreserving_treeReductionMap :
    ∀ (L : ℕ) {F : Type u} [Field F] {R w : ℕ} (α : Fin R ↪ F) (_hwR : w * w ≤ R) (d : ℕ)
      (M : Fin (2 ^ L) → Matrix (Fin w) (Fin w) F[X])
      (_hM : ∀ i a b, (M i a b).natDegree ≤ d),
      IsRankPreserving (treeReductionMap α d L) (roabpProd M (List.finRange (2 ^ L)))
  | 0, F, _, R, w, α, _, d, M, _ => by
    have hsub : substMatrix (treeReductionMap α d 0) (roabpProd M (List.finRange (2 ^ 0))) =
        roabpProd M (List.finRange (2 ^ 0)) := by
      refine Matrix.ext fun a b => ?_
      simp only [substMatrix, Matrix.map_apply]
      have hX : treeReductionMap α d 0 = (X : Fin (2 ^ 0) → MvPolynomial (Fin 1) F) := by
        funext i
        have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi
        rfl
      rw [hX, aeval_X_left_apply]
    rw [IsRankPreserving, hsub]
  | L + 1, F, _, R, w, α, hwR, d, M, hM => by
    let K := RatFunc F
    let αK : Fin R ↪ K := α.trans ⟨algebraMap F K, (algebraMap F K).injective⟩
    let i₀ : Fin (2 ^ L) → Fin (2 ^ (L + 1)) := fun p =>
      ⟨2 * p.val, by rw [pow_succ']; omega⟩
    let i₁ : Fin (2 ^ L) → Fin (2 ^ (L + 1)) := fun p =>
      ⟨2 * p.val + 1, by rw [pow_succ']; omega⟩
    let N : Fin (2 ^ L) → Matrix (Fin w) (Fin w) K[X] := fun p =>
      pairCondenser α d (M (i₀ p)) (M (i₁ p))
    have hNdeg : ∀ p a b, (N p a b).natDegree ≤ 2 * d * R := fun p a b =>
      natDegree_pairCondenser_le α d (hM (i₀ p)) (hM (i₁ p)) a b
    -- Step 1: Inductive hypothesis over `K = RatFunc F`
    have hIH : IsRankPreserving (treeReductionMap αK (2 * d * R) L)
        (roabpProd N (List.finRange (2 ^ L))) :=
      isRankPreserving_treeReductionMap L αK hwR (2 * d * R) N hNdeg
    -- Step 2: Pairwise product equivalence over `K`
    have hpair_prefix : ∀ (m : ℕ) (hm : m ≤ 2 ^ L),
        coeffSpan (roabpProd N ((List.finRange (2 ^ L)).take m)) =
          baseChangeSpan K
            (coeffSpan (roabpProd M ((List.finRange (2 ^ (L + 1))).take (2 * m)))) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [Nat.mul_zero]
        have hspan_one : ∀ {E : Type u} [Field E] {σ : Type} [DecidableEq σ],
            coeffSpan (1 : Matrix (Fin w) (Fin w) (MvPolynomial σ E)) =
              Submodule.span E {(1 : Matrix (Fin w) (Fin w) E)} := by
          intro E _ σ _
          refine le_antisymm ?_ ?_
          · rw [coeffSpan, Submodule.span_le]
            rintro _ ⟨m, rfl⟩
            by_cases hm : m = 0
            · subst hm
              have hEq : coeffMatrix (1 : Matrix (Fin w) (Fin w) (MvPolynomial σ E)) 0 = 1 := by
                refine Matrix.ext fun a b => ?_
                simp only [coeffMatrix, Matrix.map_apply, Matrix.one_apply]
                split_ifs <;> simp
              rw [hEq]
              exact Submodule.subset_span (Set.mem_singleton _)
            · have hEq : coeffMatrix (1 : Matrix (Fin w) (Fin w) (MvPolynomial σ E)) m = 0 := by
                refine Matrix.ext fun a b => ?_
                simp only [coeffMatrix, Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
                split_ifs
                · rw [← C_1, coeff_C]
                  simp [Ne.symm hm]
                · simp
              rw [hEq]
              exact Submodule.zero_mem _
          · rw [Submodule.span_singleton_le_iff_mem]
            have hEq : coeffMatrix (1 : Matrix (Fin w) (Fin w) (MvPolynomial σ E)) 0 = 1 := by
              refine Matrix.ext fun a b => ?_
              simp only [coeffMatrix, Matrix.map_apply, Matrix.one_apply]
              split_ifs <;> simp
            rw [← hEq]
            exact Submodule.subset_span ⟨0, rfl⟩
        have hN0 : roabpProd N ((List.finRange (2 ^ L)).take 0) = 1 := by simp [roabpProd]
        have hM0 : roabpProd M ((List.finRange (2 ^ (L + 1))).take 0) = 1 := by simp [roabpProd]
        rw [hN0, hM0, hspan_one (E := K) (σ := Fin (2 ^ L)),
          hspan_one (E := F) (σ := Fin (2 ^ (L + 1)))]
        refine le_antisymm ?_ ?_
        · rw [Submodule.span_singleton_le_iff_mem]
          refine Submodule.subset_span ⟨1, Submodule.subset_span (Set.mem_singleton _), ?_⟩
          refine Matrix.ext fun a b => ?_
          simp only [Matrix.map_apply, Matrix.one_apply]
          split_ifs <;> simp
        · rw [baseChangeSpan, Submodule.span_le]
          rintro _ ⟨A, hA, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hA
          obtain ⟨c, rfl⟩ := hA
          have hEq : (c • (1 : Matrix (Fin w) (Fin w) F)).map (algebraMap F K) =
              algebraMap F K c • (1 : Matrix (Fin w) (Fin w) K) := by
            refine Matrix.ext fun a b => ?_
            simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
            split_ifs <;> simp
          dsimp only
          rw [hEq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      | succ m ih =>
        intro hm
        have hm' : m < 2 ^ L := Nat.lt_of_succ_le hm
        let pm : Fin (2 ^ L) := ⟨m, hm'⟩
        have htakeN : (List.finRange (2 ^ L)).take (m + 1) =
            (List.finRange (2 ^ L)).take m ++ [pm] := by
          rw [List.take_succ_eq_append_getElem (by simp [hm']), List.getElem_finRange]
          rfl
        have htakeM : (List.finRange (2 ^ (L + 1))).take (2 * (m + 1)) =
            (List.finRange (2 ^ (L + 1))).take (2 * m) ++ [i₀ pm, i₁ pm] := by
          have h2m : 2 * m < 2 ^ (L + 1) := by rw [pow_succ']; omega
          have h2m1 : 2 * m + 1 < 2 ^ (L + 1) := by rw [pow_succ']; omega
          have hstep1 : (List.finRange (2 ^ (L + 1))).take (2 * m + 1) =
              (List.finRange (2 ^ (L + 1))).take (2 * m) ++ [i₀ pm] := by
            rw [List.take_succ_eq_append_getElem (by simp [h2m]), List.getElem_finRange]
            rfl
          have hstep2 : (List.finRange (2 ^ (L + 1))).take (2 * m + 2) =
              (List.finRange (2 ^ (L + 1))).take (2 * m + 1) ++ [i₁ pm] := by
            rw [List.take_succ_eq_append_getElem (by simp [h2m1]), List.getElem_finRange]
            rfl
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, hstep2, hstep1, List.append_assoc]
          rfl
        let LN := roabpProd N ((List.finRange (2 ^ L)).take m)
        let RN := (N pm).map (Polynomial.aeval (X pm : MvPolynomial (Fin (2 ^ L)) K))
        have hNsplit : roabpProd N ((List.finRange (2 ^ L)).take (m + 1)) = LN * RN := by
          rw [htakeN, roabpProd, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton]
          rfl
        let LM := roabpProd M ((List.finRange (2 ^ (L + 1))).take (2 * m))
        let RM :=
          (M (i₀ pm)).map (Polynomial.aeval (X (i₀ pm) : MvPolynomial (Fin (2 ^ (L + 1))) F)) *
          (M (i₁ pm)).map (Polynomial.aeval (X (i₁ pm) : MvPolynomial (Fin (2 ^ (L + 1))) F))
        have hMsplit :
            roabpProd M ((List.finRange (2 ^ (L + 1))).take (2 * (m + 1))) = LM * RM := by
          rw [htakeM, roabpProd, List.map_append, List.prod_append, List.map_cons,
            List.map_singleton, List.prod_cons, List.prod_singleton]
          rfl
        have hLM_supp :
            ∀ a b, LM a b ∈ supported F { i : Fin (2 ^ (L + 1)) | i.val < 2 * m } :=
          fun a b => roabpProd_mem_supported M _ (fun i hi => by
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hi
            rw [List.getElem_take, List.getElem_finRange]
            change idx < 2 * m
            have := List.length_take_le (2 * m) (List.finRange (2 ^ (L + 1)))
            omega) a b
        have hRM_supp : ∀ a b, RM a b ∈ supported F { i₀ pm, i₁ pm } := fun a b => by
          dsimp only [RM]
          rw [Matrix.mul_apply]
          refine sum_mem fun l _ => mul_mem ?_ ?_
          · have hX : (X (i₀ pm) : MvPolynomial (Fin (2 ^ (L + 1))) F) ∈
                supported F ({ i₀ pm, i₁ pm } : Set (Fin (2 ^ (L + 1)))) :=
              Algebra.subset_adjoin ⟨i₀ pm, by simp, rfl⟩
            rw [Matrix.map_apply, ← Subtype.coe_mk (X (i₀ pm)) hX,
              ← Polynomial.aeval_subalgebra_coe]
            exact Subtype.coe_prop _
          · have hX : (X (i₁ pm) : MvPolynomial (Fin (2 ^ (L + 1))) F) ∈
                supported F ({ i₀ pm, i₁ pm } : Set (Fin (2 ^ (L + 1)))) :=
              Algebra.subset_adjoin ⟨i₁ pm, by simp, rfl⟩
            rw [Matrix.map_apply, ← Subtype.coe_mk (X (i₁ pm)) hX,
              ← Polynomial.aeval_subalgebra_coe]
            exact Subtype.coe_prop _
        have hdisjM :
            Disjoint ({ i : Fin (2 ^ (L + 1)) | i.val < 2 * m }) ({ i₀ pm, i₁ pm }) := by
          rw [Set.disjoint_left]
          intro i hi hmem
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hmem
          rcases hmem with rfl | rfl <;> simp [i₀, i₁, pm] at hi
        have hLN_supp : ∀ a b, LN a b ∈ supported K { p : Fin (2 ^ L) | p.val < m } :=
          fun a b => roabpProd_mem_supported N _ (fun p hp => by
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
            rw [List.getElem_take, List.getElem_finRange]
            change idx < m
            have := List.length_take_le m (List.finRange (2 ^ L))
            omega) a b
        have hRN_supp : ∀ a b, RN a b ∈ supported K ({ pm } : Set (Fin (2 ^ L))) := fun a b => by
          have hX : (X pm : MvPolynomial (Fin (2 ^ L)) K) ∈
              supported K ({ pm } : Set (Fin (2 ^ L))) :=
            Algebra.subset_adjoin ⟨pm, Set.mem_singleton pm, rfl⟩
          dsimp only [RN]
          rw [Matrix.map_apply, ← Subtype.coe_mk (X pm) hX, ← Polynomial.aeval_subalgebra_coe]
          exact Subtype.coe_prop _
        have hdisjN : Disjoint ({ p : Fin (2 ^ L) | p.val < m }) ({ pm } : Set (Fin (2 ^ L))) := by
          rw [Set.disjoint_left]
          intro p hp hmem
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hp hmem
          subst hmem
          exact Nat.lt_irrefl m hp
        -- Lift `LM` and `RM` to `K` via `MvPolynomial.map (algebraMap F K)`
        let LMK := LM.map (MvPolynomial.map (algebraMap F K))
        let RMK := RM.map (MvPolynomial.map (algebraMap F K))
        have hLMK_supp :
            ∀ a b, LMK a b ∈ supported K { i : Fin (2 ^ (L + 1)) | i.val < 2 * m } :=
          fun a b => map_mem_supported (hLM_supp a b)
        have hRMK_supp :
            ∀ a b, RMK a b ∈ supported K ({ i₀ pm, i₁ pm } : Set (Fin (2 ^ (L + 1)))) :=
          fun a b => map_mem_supported (hRM_supp a b)
        have hprodK : (LM * RM).map (MvPolynomial.map (algebraMap F K)) = LMK * RMK := by
          refine Matrix.ext fun a b => ?_
          simp [LMK, RMK, Matrix.mul_apply, map_sum, map_mul]
        -- Show `coeffSpan RN = coeffSpan RMK` via `coeffSpan_pairCondenser_eq` and injective rename
        have hR_eq : coeffSpan RN = coeffSpan RMK := by
          let f1 : Fin 1 → Fin (2 ^ L) := fun _ => pm
          have hf1 : Function.Injective f1 := fun x y _ =>
            Fin.ext (by have := x.isLt; have := y.isLt; omega)
          let f2 : Fin 2 → Fin (2 ^ (L + 1)) := ![i₀ pm, i₁ pm]
          have hf2 : Function.Injective f2 := fun x y h => by
            fin_cases x <;> fin_cases y
            · rfl
            · exfalso
              have := congrArg Fin.val h
              simp [f2, i₀, i₁] at this
            · exfalso
              have := congrArg Fin.val h
              simp [f2, i₀, i₁] at this
            · rfl
          have hRN_ren : RN = ((N pm).map
              (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) K))).map (rename f1) := by
            refine Matrix.ext fun a b => ?_
            simp only [RN, Matrix.map_apply]
            have hcomp : (rename f1).comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) K)) =
                Polynomial.aeval (X pm : MvPolynomial (Fin (2 ^ L)) K) := by
              apply Polynomial.algHom_ext
              simp [f1]
            exact (AlgHom.congr_fun hcomp (N pm a b)).symm
          have hRM_ren : RM =
              ((M (i₀ pm)).map (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F)) *
                (M (i₁ pm)).map (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F))).map
                (rename f2) := by
            refine Matrix.ext fun a b => ?_
            simp only [RM, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hc0 : (rename f2).comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F)) =
                Polynomial.aeval (X (i₀ pm) : MvPolynomial (Fin (2 ^ (L + 1))) F) := by
              apply Polynomial.algHom_ext
              simp [f2]
            have hc1 : (rename f2).comp (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F)) =
                Polynomial.aeval (X (i₁ pm) : MvPolynomial (Fin (2 ^ (L + 1))) F) := by
              apply Polynomial.algHom_ext
              simp [f2]
            rw [← AlgHom.congr_fun hc0 (M (i₀ pm) a l), ← AlgHom.congr_fun hc1 (M (i₁ pm) l b)]
            rfl
          rw [hRN_ren, coeffSpan_rename_of_injective hf1,
            coeffSpan_pairCondenser_eq α d hwR (hM (i₀ pm)) (hM (i₁ pm)),
            ← coeffSpan_rename_of_injective hf2, ← hRM_ren, ← coeffSpan_map_algebraMap]
        rw [hNsplit, hMsplit, ← coeffSpan_map_algebraMap, hprodK,
          coeffSpan_mul_of_disjoint hdisjN hLN_supp hRN_supp,
          coeffSpan_mul_of_disjoint hdisjM hLMK_supp hRMK_supp,
          ih (Nat.le_of_succ_le hm), ← coeffSpan_map_algebraMap, hR_eq]
    have hpair_all : coeffSpan (roabpProd N (List.finRange (2 ^ L))) =
        baseChangeSpan K (coeffSpan (roabpProd M (List.finRange (2 ^ (L + 1))))) := by
      have h1 := hpair_prefix (2 ^ L) le_rfl
      have ht1 : (List.finRange (2 ^ L)).take (2 ^ L) = List.finRange (2 ^ L) :=
        List.take_of_length_le (by simp)
      have ht2 : (List.finRange (2 ^ (L + 1))).take (2 * 2 ^ L) = List.finRange (2 ^ (L + 1)) :=
        List.take_of_length_le (by simp [pow_succ'])
      rw [ht1, ht2] at h1
      exact h1
    -- Step 3: Specialize the last variable `X (Fin.last (L + 1)) ↦ C RatFunc.X`
    let specLast : MvPolynomial (Fin (L + 2)) F →ₐ[F] MvPolynomial (Fin (L + 1)) K :=
      aeval (Fin.snoc (fun j : Fin (L + 1) => (X j : MvPolynomial (Fin (L + 1)) K)) (C RatFunc.X))
    have hspec_ren : ∀ (g : MvPolynomial (Fin (L + 1)) F),
        specLast (rename Fin.castSucc g) = MvPolynomial.map (algebraMap F K) g := by
      intro g
      have hcomp : specLast.comp (rename Fin.castSucc) =
          MvPolynomial.mapAlgHom (Algebra.ofId F K) := by
        apply MvPolynomial.algHom_ext
        intro j
        simp [specLast]
      exact AlgHom.congr_fun hcomp g
    have hspec_poly : ∀ (q : F[X]) (g : MvPolynomial (Fin (L + 2)) F),
        specLast (Polynomial.aeval g q) =
          Polynomial.aeval (specLast g) (q.map (algebraMap F K)) := by
      intro q g
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => simp only [Polynomial.map_add, map_add, h₁, h₂]
      | monomial e a =>
        simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
          AlgHom.commutes]
        rw [IsScalarTower.algebraMap_apply F K (MvPolynomial (Fin (L + 1)) K)]
    have hspec_tree₀ : ∀ p : Fin (2 ^ L),
        specLast (treeReductionMap α d (L + 1) (i₀ p)) =
          Polynomial.aeval (treeReductionMap αK (2 * d * R) L p) (condenserPoly0 α) := by
      intro p
      rw [treeReductionMap, map_sum, condenserPoly0, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hdiv : (i₀ p).val / 2 = p.val := by simp [i₀]
      have hmod : (i₀ p).val % 2 = 0 := by simp [i₀]
      have hpeq : (⟨(i₀ p).val / 2,
          Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using (i₀ p).isLt)⟩ : Fin (2 ^ L)) = p :=
        Fin.ext hdiv
      simp only [hmod, ↓reduceIte, mul_one, map_mul, map_pow, hpeq, hspec_poly, hspec_ren,
        map_treeReductionMap, Polynomial.aeval_C]
      congr 1
      dsimp only [K]
      simp [specLast]
    have hspec_tree₁ : ∀ p : Fin (2 ^ L),
        specLast (treeReductionMap α d (L + 1) (i₁ p)) =
          Polynomial.aeval (treeReductionMap αK (2 * d * R) L p) (condenserPoly1 α d) := by
      intro p
      rw [treeReductionMap, map_sum, condenserPoly1, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hdiv : (i₁ p).val / 2 = p.val := by simp [i₁]; omega
      have hmod : (i₁ p).val % 2 ≠ 0 := by simp [i₁]
      have hpeq : (⟨(i₁ p).val / 2,
          Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using (i₁ p).isLt)⟩ : Fin (2 ^ L)) = p :=
        Fin.ext hdiv
      simp only [hmod, ↓reduceIte, map_mul, map_pow, hpeq, hspec_poly, hspec_ren,
        map_treeReductionMap, Polynomial.aeval_C]
      congr 1
      dsimp only [K]
      simp [specLast]
    have hspec_eq :
        (substMatrix (treeReductionMap α d (L + 1))
          (roabpProd M (List.finRange (2 ^ (L + 1))))).map specLast =
        substMatrix (treeReductionMap αK (2 * d * R) L) (roabpProd N (List.finRange (2 ^ L))) := by
      have hprefix : ∀ (m : ℕ) (hm : m ≤ 2 ^ L),
          (substMatrix (treeReductionMap α d (L + 1))
            (roabpProd M ((List.finRange (2 ^ (L + 1))).take (2 * m)))).map specLast =
          substMatrix (treeReductionMap αK (2 * d * R) L)
            (roabpProd N ((List.finRange (2 ^ L)).take m)) := by
        intro m
        induction m with
        | zero =>
          intro _
          refine Matrix.ext fun a b => ?_
          simp [roabpProd, substMatrix, Matrix.one_apply]
        | succ m ih =>
          intro hm
          have hm' : m < 2 ^ L := Nat.lt_of_succ_le hm
          let pm : Fin (2 ^ L) := ⟨m, hm'⟩
          have htakeN : (List.finRange (2 ^ L)).take (m + 1) =
              (List.finRange (2 ^ L)).take m ++ [pm] := by
            rw [List.take_succ_eq_append_getElem (by simp [hm']), List.getElem_finRange]
            rfl
          have htakeM : (List.finRange (2 ^ (L + 1))).take (2 * (m + 1)) =
              (List.finRange (2 ^ (L + 1))).take (2 * m) ++ [i₀ pm, i₁ pm] := by
            have h2m : 2 * m < 2 ^ (L + 1) := by rw [pow_succ']; omega
            have h2m1 : 2 * m + 1 < 2 ^ (L + 1) := by rw [pow_succ']; omega
            have hstep1 : (List.finRange (2 ^ (L + 1))).take (2 * m + 1) =
                (List.finRange (2 ^ (L + 1))).take (2 * m) ++ [i₀ pm] := by
              rw [List.take_succ_eq_append_getElem (by simp [h2m]), List.getElem_finRange]
              rfl
            have hstep2 : (List.finRange (2 ^ (L + 1))).take (2 * m + 2) =
                (List.finRange (2 ^ (L + 1))).take (2 * m + 1) ++ [i₁ pm] := by
              rw [List.take_succ_eq_append_getElem (by simp [h2m1]), List.getElem_finRange]
              rfl
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, hstep2, hstep1, List.append_assoc]
            rfl
          have hmap_mul : ∀ (A B : Matrix (Fin w) (Fin w) (MvPolynomial (Fin (L + 2)) F)),
              (A * B).map specLast = A.map specLast * B.map specLast := fun A B =>
            Matrix.ext fun a b => by simp [Matrix.mul_apply, map_sum, map_mul]
          have hMsplit : roabpProd M ((List.finRange (2 ^ (L + 1))).take (2 * (m + 1))) =
              roabpProd M ((List.finRange (2 ^ (L + 1))).take (2 * m)) *
                ((M (i₀ pm)).map
                    (Polynomial.aeval (X (i₀ pm) : MvPolynomial (Fin (2 ^ (L + 1))) F)) *
                  (M (i₁ pm)).map
                    (Polynomial.aeval (X (i₁ pm) : MvPolynomial (Fin (2 ^ (L + 1))) F))) := by
            rw [htakeM, roabpProd, List.map_append, List.prod_append, List.map_cons,
              List.map_singleton, List.prod_cons, List.prod_singleton]
            rfl
          have hNsplit : roabpProd N ((List.finRange (2 ^ L)).take (m + 1)) =
              roabpProd N ((List.finRange (2 ^ L)).take m) *
                (N pm).map (Polynomial.aeval (X pm : MvPolynomial (Fin (2 ^ L)) K)) := by
            rw [htakeN, roabpProd, List.map_append, List.prod_append, List.map_singleton,
              List.prod_singleton]
            rfl
          rw [hMsplit, hNsplit, substMatrix_mul, substMatrix_mul, substMatrix_mul, hmap_mul,
            hmap_mul, ih (Nat.le_of_succ_le hm)]
          congr 1
          refine Matrix.ext fun a b => ?_
          simp only [N, pairCondenser, substMatrix, Matrix.map_apply, Matrix.mul_apply, map_sum,
            map_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hstep : ∀ (p : F[X]) (idx : Fin (2 ^ (L + 1))) (q : K[X]),
              specLast (treeReductionMap α d (L + 1) idx) =
                Polynomial.aeval (treeReductionMap αK (2 * d * R) L pm) q →
              specLast (aeval (treeReductionMap α d (L + 1))
                  (Polynomial.aeval (X idx : MvPolynomial (Fin (2 ^ (L + 1))) F) p)) =
                aeval (treeReductionMap αK (2 * d * R) L)
                  (Polynomial.aeval (X pm : MvPolynomial (Fin (2 ^ L)) K)
                    ((p.map (algebraMap F K)).comp q)) := by
            intro p idx q hq
            induction p using Polynomial.induction_on' with
            | add p₁ p₂ hp₁ hp₂ =>
              simp only [Polynomial.map_add, Polynomial.add_comp, map_add, hp₁, hp₂]
            | monomial e a =>
              have hcomp_aeval : aeval (treeReductionMap αK (2 * d * R) L)
                  (Polynomial.aeval (X pm : MvPolynomial (Fin (2 ^ L)) K) q) =
                  Polynomial.aeval (treeReductionMap αK (2 * d * R) L pm) q := by
                rw [← AlgHom.comp_apply]
                have : (aeval (treeReductionMap αK (2 * d * R) L)).comp
                    (Polynomial.aeval (X pm : MvPolynomial (Fin (2 ^ L)) K)) =
                    Polynomial.aeval (treeReductionMap αK (2 * d * R) L pm) := by
                  apply Polynomial.algHom_ext
                  simp
                exact AlgHom.congr_fun this q
              simp only [Polynomial.map_monomial, Polynomial.monomial_comp,
                Polynomial.aeval_monomial, Polynomial.aeval_C, aeval_X, map_mul, map_pow,
                AlgHom.commutes, hq, hcomp_aeval]
              rw [IsScalarTower.algebraMap_apply F K (MvPolynomial (Fin (L + 1)) K)]
          rw [hstep (M (i₀ pm) a l) (i₀ pm) (condenserPoly0 α) (hspec_tree₀ pm),
            hstep (M (i₁ pm) l b) (i₁ pm) (condenserPoly1 α d) (hspec_tree₁ pm)]
      have h1 := hprefix (2 ^ L) le_rfl
      have ht1 : (List.finRange (2 ^ L)).take (2 ^ L) = List.finRange (2 ^ L) :=
        List.take_of_length_le (by simp)
      have ht2 : (List.finRange (2 ^ (L + 1))).take (2 * 2 ^ L) = List.finRange (2 ^ (L + 1)) :=
        List.take_of_length_le (by simp [pow_succ'])
      rw [ht1, ht2] at h1
      exact h1
    -- Step 4: Descend rank equality from `K = RatFunc F` back to `F`
    have hge : Module.finrank F (coeffSpan (roabpProd M (List.finRange (2 ^ (L + 1))))) ≤
        Module.finrank F (coeffSpan (substMatrix (treeReductionMap α d (L + 1))
          (roabpProd M (List.finRange (2 ^ (L + 1)))))) := by
      calc Module.finrank F (coeffSpan (roabpProd M (List.finRange (2 ^ (L + 1)))))
          = Module.finrank K
              (baseChangeSpan K (coeffSpan (roabpProd M (List.finRange (2 ^ (L + 1)))))) :=
            (finrank_baseChangeSpan K _).symm
        _ = Module.finrank K (coeffSpan (roabpProd N (List.finRange (2 ^ L)))) := by
            rw [hpair_all]
        _ = Module.finrank K (coeffSpan (substMatrix (treeReductionMap αK (2 * d * R) L)
              (roabpProd N (List.finRange (2 ^ L))))) := hIH.symm
        _ = Module.finrank K
              (coeffSpan ((substMatrix (treeReductionMap α d (L + 1))
                (roabpProd M (List.finRange (2 ^ (L + 1))))).map specLast)) := by
            rw [hspec_eq]
        _ ≤ Module.finrank K
              (baseChangeSpan K (coeffSpan (substMatrix (treeReductionMap α d (L + 1))
                (roabpProd M (List.finRange (2 ^ (L + 1))))))) :=
            Submodule.finrank_mono (coeffSpan_map_specLast_le _)
        _ = Module.finrank F
              (coeffSpan (substMatrix (treeReductionMap α d (L + 1))
                (roabpProd M (List.finRange (2 ^ (L + 1)))))) :=
            finrank_baseChangeSpan K _
    exact le_antisymm (finrank_coeffSpan_substMatrix_le _ _) hge

end TreeReduction

/-! ### General-`n` variable reduction and explicit hitting sets for ROABPs -/

section HittingSets

variable {F : Type u} [Field F]

/-- General-`n`, general-order rank-preserving variable-reduction map reducing `n` variables
(in variable order `π`) to `⌈log₂ n⌉ + 1` variables. -/
@[expose] noncomputable def roabpVarReduction {R n : ℕ} (α : Fin R ↪ F)
    (π : Equiv.Perm (Fin n)) (d : ℕ) (i : Fin n) :
    MvPolynomial (Fin (Nat.clog 2 n + 1)) F :=
  treeReductionMap α d (Nat.clog 2 n)
    ⟨(π.symm i).val, lt_of_lt_of_le (π.symm i).isLt (Nat.le_pow_clog Nat.one_lt_two n)⟩

theorem totalDegree_roabpVarReduction_le {R n : ℕ} (α : Fin R ↪ F) (π : Equiv.Perm (Fin n))
    (d : ℕ) (i : Fin n) :
    (roabpVarReduction α π d i).totalDegree ≤ treeReductionDegBound R d (Nat.clog 2 n) :=
  totalDegree_treeReductionMap_le α d (Nat.clog 2 n) _

/-- **Nonzero preservation of `roabpVarReduction` for ROABPs**: over any field `F` with `R`
distinct elements `α : Fin R ↪ F`, `roabpVarReduction α π d` preserves nonzeroness of every
polynomial computed by an `ROABP` in order `π` with `maxWidth ≤ w` (`w * w ≤ R`) and layer
degrees at most `d`. -/
theorem roabpVarReduction_ne_zero_iff {R n w : ℕ} (α : Fin R ↪ F) (hwR : w * w ≤ R) (d : ℕ)
    (P : ROABP F n) (hw : P.maxWidth ≤ w) (hd : ∀ k a b, (P.layer k a b).natDegree ≤ d) :
    aeval (roabpVarReduction α P.order d) P.polynomial ≠ 0 ↔ P.polynomial ≠ 0 := by
  let L := Nat.clog 2 n
  have hnL : n ≤ 2 ^ L := Nat.le_pow_clog Nat.one_lt_two n
  have hw0 : 0 < w := lt_of_lt_of_le Nat.zero_lt_one (P.one_le_maxWidth.trans hw)
  let s0 : Fin w := ⟨0, hw0⟩
  -- Pad the `n` square layers of `P` to `2 ^ L` layers with identity matrices of degree `0`.
  let Mpad : Fin (2 ^ L) → Matrix (Fin w) (Fin w) F[X] := fun j =>
    if hj : j.val < n then P.toSquareLayer w (P.order ⟨j.val, hj⟩) else 1
  have hMpad_deg : ∀ j a b, (Mpad j a b).natDegree ≤ d := fun j a b => by
    dsimp only [Mpad]
    split_ifs with hj
    · exact P.natDegree_toSquareLayer_le hd _ a b
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  have hrank :
      IsRankPreserving (treeReductionMap α d L) (roabpProd Mpad (List.finRange (2 ^ L))) :=
    isRankPreserving_treeReductionMap L α hwR d Mpad hMpad_deg
  -- Relate `roabpProd Mpad (List.finRange (2 ^ L))` to `P.polynomial`
  let embed : Fin n → Fin (2 ^ L) := fun i =>
    ⟨(P.order.symm i).val, lt_of_lt_of_le (P.order.symm i).isLt hnL⟩
  have hembed_inj : Function.Injective embed := fun i j h => by
    have hval : (embed i).val = (embed j).val := congrArg Fin.val h
    exact P.order.symm.injective (Fin.ext hval)
  have hpad_eq : roabpProd Mpad (List.finRange (2 ^ L)) =
      (roabpProd (P.toSquareLayer w) ((List.finRange n).map P.order)).map (rename embed) := by
    have hsplit : List.finRange (2 ^ L) =
        (List.finRange (2 ^ L)).take n ++ (List.finRange (2 ^ L)).drop n :=
      (List.take_append_drop n (List.finRange (2 ^ L))).symm
    have hdrop_one : roabpProd Mpad ((List.finRange (2 ^ L)).drop n) = 1 := by
      rw [roabpProd]
      refine List.prod_eq_one fun A hA => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hj
      have hj_ge : ¬((List.drop n (List.finRange (2 ^ L)))[idx].val < n) := by
        rw [List.getElem_drop, List.getElem_finRange]
        simp only [Fin.val_cast]
        omega
      refine Matrix.ext fun a b => ?_
      simp only [Mpad, hj_ge, ↓reduceDIte, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    have htake_eq : (List.finRange (2 ^ L)).take n =
        ((List.finRange n).map P.order).map embed := by
      refine List.ext_getElem (by simp [hnL]) fun idx h₁ h₂ => ?_
      simp only [List.getElem_take, List.getElem_finRange, List.getElem_map, embed,
        Equiv.symm_apply_apply]
      rfl
    have htake_prod : roabpProd Mpad ((List.finRange (2 ^ L)).take n) =
        (roabpProd (P.toSquareLayer w) ((List.finRange n).map P.order)).map (rename embed) := by
      rw [htake_eq, roabpProd, roabpProd]
      have hmap_prod : ∀ l : List (Fin n),
          ((l.map fun i => (P.toSquareLayer w i).map
              (Polynomial.aeval (X i : MvPolynomial (Fin n) F))).prod).map (rename embed) =
          ((l.map embed).map fun j => (Mpad j).map
              (Polynomial.aeval (X j : MvPolynomial (Fin (2 ^ L)) F))).prod := by
        intro l
        induction l with
        | nil =>
          refine Matrix.ext fun a b => ?_
          simp only [List.map_nil, List.prod_nil, Matrix.map_apply, Matrix.one_apply]
          split_ifs <;> simp
        | cons i l ih =>
          simp only [List.map_cons, List.prod_cons]
          have hmul : ∀ (A B : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F)),
              (A * B).map (rename embed) = A.map (rename embed) * B.map (rename embed) :=
            fun A B => Matrix.ext fun a b => by simp [Matrix.mul_apply, map_sum, map_mul]
          rw [hmul, ih]
          congr 1
          refine Matrix.ext fun a b => ?_
          have hembed_lt : (embed i).val < n := (P.order.symm i).isLt
          have hord_eq : P.order ⟨(embed i).val, hembed_lt⟩ = i := by
            change P.order ⟨(P.order.symm i).val, (P.order.symm i).isLt⟩ = i
            simp
          simp only [Matrix.map_apply, Mpad, hembed_lt, ↓reduceDIte, hord_eq]
          have hcomp : (rename embed).comp (Polynomial.aeval (X i : MvPolynomial (Fin n) F)) =
              Polynomial.aeval (X (embed i) : MvPolynomial (Fin (2 ^ L)) F) := by
            apply Polynomial.algHom_ext
            simp
          exact AlgHom.congr_fun hcomp (P.toSquareLayer w i a b)
      exact (hmap_prod ((List.finRange n).map P.order)).symm
    rw [hsplit, roabpProd, List.map_append, List.prod_append, ← roabpProd, ← roabpProd,
      hdrop_one, Matrix.mul_one, htake_prod]
  have hpoly_entry : roabpProd Mpad (List.finRange (2 ^ L)) s0 s0 = rename embed P.polynomial := by
    rw [hpad_eq, Matrix.map_apply, P.polynomial_eq_roabpProd hw]
  have haeval_eq :
      aeval (treeReductionMap α d L) (roabpProd Mpad (List.finRange (2 ^ L)) s0 s0) =
      aeval (roabpVarReduction α P.order d) P.polynomial := by
    rw [hpoly_entry, aeval_rename]
    rfl
  have hiff := hrank.aeval_entry_ne_zero_iff s0 s0
  rw [haeval_eq, hpoly_entry] at hiff
  refine hiff.trans ?_
  constructor
  · intro hne h0
    exact hne (by rw [h0, map_zero])
  · intro hne h0
    exact hne (rename_injective embed hembed_inj (h0.trans (map_zero _).symm))

/-- An `ROABP` with layer degrees at most `d` computes a polynomial of individual degree at most
`d` in every variable. -/
theorem ROABP.degreeOf_polynomial_le {n d : ℕ} (P : ROABP F n)
    (hd : ∀ k a b, (P.layer k a b).natDegree ≤ d) (i : Fin n) :
    P.polynomial.degreeOf i ≤ d := by
  let w := P.maxWidth
  have hw0 : 0 < w := P.one_le_maxWidth
  rw [P.polynomial_eq_roabpProd (le_refl w), degreeOf_le_iff]
  intro m hm
  by_contra hlt
  push Not at hlt
  have hmem : i ∈ (List.finRange n).map P.order :=
    List.mem_map.mpr ⟨P.order.symm i, List.mem_finRange _, P.order.apply_symm_apply i⟩
  have hzero : (roabpProd (P.toSquareLayer w) ((List.finRange n).map P.order)
      ⟨0, hw0⟩ ⟨0, hw0⟩).coeff m = 0 := by
    rw [coeff_roabpProd (P.toSquareLayer w) ((List.nodup_finRange n).map P.order.injective) m
      (fun j hj => absurd (List.mem_map.mpr ⟨P.order.symm j, List.mem_finRange _,
        P.order.apply_symm_apply j⟩) hj)]
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨i, hmem, ?_⟩)]
    · rfl
    · refine Matrix.ext fun a b => ?_
      simp only [layerCoeff, Matrix.map_apply, Matrix.zero_apply]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((P.natDegree_toSquareLayer_le hd i a b).trans_lt hlt)
  exact mem_support_iff.mp hm hzero

open scoped Classical in
/-- Explicit hitting set for `ROABP`s in variable order `π`: the image of the `(⌈log₂ n⌉ + 1)`-
dimensional grid `S ^ (⌈log₂ n⌉ + 1)` under `roabpVarReduction α π d`. -/
noncomputable def roabpCondenserHittingSet {R n : ℕ} (α : Fin R ↪ F)
    (π : Equiv.Perm (Fin n)) (d : ℕ) (S : Finset F) : Finset (Fin n → F) :=
  (Fintype.piFinset fun _ : Fin (Nat.clog 2 n + 1) => S).image
    fun y i => MvPolynomial.eval y (roabpVarReduction α π d i)

/-- Cardinality bound on `roabpCondenserHittingSet`: at most `|S| ^ (⌈log₂ n⌉ + 1)` points. -/
theorem card_roabpCondenserHittingSet_le {R n : ℕ} (α : Fin R ↪ F)
    (π : Equiv.Perm (Fin n)) (d : ℕ) (S : Finset F) :
    (roabpCondenserHittingSet α π d S).card ≤ S.card ^ (Nat.clog 2 n + 1) := by
  classical
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Explicit hitting set for `ROABP`s over any sufficiently large field of arbitrary
characteristic**: whenever `w * w ≤ R` and `n * d * treeReductionDegBound R d (Nat.clog 2 n) <
S.card`, `roabpCondenserHittingSet α π d S` hits every nonzero polynomial computed by an `ROABP`
in order `π` with `maxWidth ≤ w` and layer degree at most `d`. -/
theorem isHittingSet_roabpCondenserHittingSet {R n w d : ℕ} (α : Fin R ↪ F)
    (π : Equiv.Perm (Fin n)) (hwR : w * w ≤ R) {S : Finset F}
    (hS : n * d * treeReductionDegBound R d (Nat.clog 2 n) < S.card) :
    IsHittingSet (roabpCondenserHittingSet α π d S)
      { f | ∃ P : ROABP F n, P.order = π ∧ P.maxWidth ≤ w ∧
          (∀ k a b, (P.layer k a b).natDegree ≤ d) ∧ P.polynomial = f } := by
  classical
  rintro f ⟨P, rfl, hw, hd, rfl⟩ hf0
  have hne : aeval (roabpVarReduction α P.order d) P.polynomial ≠ 0 :=
    (roabpVarReduction_ne_zero_iff α hwR d P hw hd).mpr hf0
  have htot : P.polynomial.totalDegree ≤ n * d :=
    (totalDegree_le_card_mul_of_degreeOf_le (P.degreeOf_polynomial_le hd)).trans_eq
      (by rw [Fintype.card_fin])
  have hdeg : (aeval (roabpVarReduction α P.order d) P.polynomial).totalDegree < S.card :=
    ((totalDegree_aeval_le_mul (totalDegree_roabpVarReduction_le α P.order d) P.polynomial).trans
      (Nat.mul_le_mul_right _ htot)).trans_lt hS
  obtain ⟨y, hyS, hyne⟩ := exists_eval_ne_zero_of_totalDegree_lt_card hne hdeg
  refine ⟨fun i => eval y (roabpVarReduction α P.order d i),
    Finset.mem_image.mpr ⟨y, Fintype.mem_piFinset.mpr hyS, rfl⟩, ?_⟩
  have hev : eval y (aeval (roabpVarReduction α P.order d) P.polynomial) =
      eval (fun i => eval y (roabpVarReduction α P.order d i)) P.polynomial := by
    rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
    simp only [aeval_eq_eval]
  rwa [← hev]

/-- **Explicit hitting set for bounded-cut-rank polynomials via Nisan's theorem**: over any
sufficiently large field `F` of arbitrary characteristic, combining Nisan's exact width-rank
characterization with the iterated Lagrange–Vandermonde rank condenser yields an explicit hitting
set for all polynomials of individual degree at most `d` whose cut rank along `π` is at most
`w` at every cut. -/
theorem isHittingSet_roabpCondenserHittingSet_of_cutRank {R n w d : ℕ} (hn : 0 < n)
    (α : Fin R ↪ F) (π : Equiv.Perm (Fin n)) (hwR : w * w ≤ R) {S : Finset F}
    (hS : n * d * treeReductionDegBound R d (Nat.clog 2 n) < S.card) :
    IsHittingSet (roabpCondenserHittingSet α π d S)
      { f | (∀ i, f.degreeOf i ≤ d) ∧ ∀ k : Fin (n + 1), cutRank π k f ≤ w } := by
  rintro f ⟨hdeg, hcut⟩ hf0
  obtain ⟨P, hord, hpoly, hw, hlayer⟩ := ROABP.exists_width_eq_cutRank hn π hf0
  have hmax : P.maxWidth ≤ w := Finset.sup_le fun k _ => (hw k).symm ▸ hcut k
  have hld : ∀ k a b, (P.layer k a b).natDegree ≤ d := fun k a b =>
    (hlayer k a b).trans (hdeg (π k))
  exact isHittingSet_roabpCondenserHittingSet α π hwR hS f ⟨P, hord, hmax, hld, hpoly⟩ hf0

end HittingSets

/-! ### Concrete non-vacuity examples -/

section Examples

/-- The two-term inner-product polynomial `x₀ x₂ + x₁ x₃` over `ℚ`. -/
@[expose] noncomputable def innerProd2 : MvPolynomial (Fin 4) ℚ :=
  X 0 * X 2 + X 1 * X 3

/-- An explicit width-`2` layered `ROABP` in standard variable order computing `innerProd2`. -/
noncomputable def innerProd2ROABP : ROABP ℚ 4 where
  order := Equiv.refl (Fin 4)
  width := ![1, 2, 2, 2, 1]
  width_zero := rfl
  width_last := rfl
  layer
    | ⟨0, _⟩ => !![Polynomial.X, 1]
    | ⟨1, _⟩ => !![1, 0; 0, Polynomial.X]
    | ⟨2, _⟩ => !![Polynomial.X, 0; 0, 1]
    | ⟨3, _⟩ => !![1; Polynomial.X]

theorem innerProd2ROABP_polynomial : innerProd2ROABP.polynomial = innerProd2 := by
  have h0 : ∀ j : Fin (innerProd2ROABP.width 0),
      innerProd2ROABP.prefixProd 0 innerProd2ROABP.source j = 1 := by
    intro j
    rw [ROABP.prefixProd_zero, Matrix.one_apply]
    have hj : innerProd2ROABP.source = j := Fin.ext (by
      have hlt : j.val < 1 := j.isLt
      simp [ROABP.source]; omega)
    simp [hj]
  have h1 : ∀ j : Fin (innerProd2ROABP.width (0 : Fin 4).succ),
      innerProd2ROABP.prefixProd (0 : Fin 4).succ innerProd2ROABP.source j =
        ![X 0, 1] ⟨j.val, j.isLt⟩ := by
    intro j
    rw [ROABP.prefixProd_succ, Matrix.mul_apply]
    change ∑ r : Fin (innerProd2ROABP.width 0),
      innerProd2ROABP.prefixProd 0 innerProd2ROABP.source r *
      innerProd2ROABP.evalLayer 0 r j = _
    simp_rw [h0, one_mul]
    change ∑ r : Fin 1, innerProd2ROABP.evalLayer 0 r j = _
    rw [Fin.sum_univ_one]
    fin_cases j <;> simp [ROABP.evalLayer, innerProd2ROABP]
  have h2 : ∀ j : Fin (innerProd2ROABP.width (1 : Fin 4).succ),
      innerProd2ROABP.prefixProd (1 : Fin 4).succ innerProd2ROABP.source j =
        ![X 0, X 1] ⟨j.val, j.isLt⟩ := by
    intro j
    rw [ROABP.prefixProd_succ, Matrix.mul_apply]
    change ∑ r : Fin (innerProd2ROABP.width (0 : Fin 4).succ),
      innerProd2ROABP.prefixProd (0 : Fin 4).succ innerProd2ROABP.source r *
      innerProd2ROABP.evalLayer 1 r j = _
    simp_rw [h1]
    change ∑ r : Fin 2, ![X 0, 1] r * innerProd2ROABP.evalLayer 1 r j = _
    rw [Fin.sum_univ_two]
    fin_cases j <;> simp [ROABP.evalLayer, innerProd2ROABP]
  have h3 : ∀ j : Fin (innerProd2ROABP.width (2 : Fin 4).succ),
      innerProd2ROABP.prefixProd (2 : Fin 4).succ innerProd2ROABP.source j =
        ![X 0 * X 2, X 1] ⟨j.val, j.isLt⟩ := by
    intro j
    rw [ROABP.prefixProd_succ, Matrix.mul_apply]
    change ∑ r : Fin (innerProd2ROABP.width (1 : Fin 4).succ),
      innerProd2ROABP.prefixProd (1 : Fin 4).succ innerProd2ROABP.source r *
      innerProd2ROABP.evalLayer 2 r j = _
    simp_rw [h2]
    change ∑ r : Fin 2, ![X 0, X 1] r * innerProd2ROABP.evalLayer 2 r j = _
    rw [Fin.sum_univ_two]
    fin_cases j <;> simp [ROABP.evalLayer, innerProd2ROABP]
  rw [ROABP.polynomial]
  change innerProd2ROABP.prefixProd (3 : Fin 4).succ
    innerProd2ROABP.source innerProd2ROABP.sink = innerProd2
  rw [ROABP.prefixProd_succ, Matrix.mul_apply]
  change ∑ r : Fin (innerProd2ROABP.width (2 : Fin 4).succ),
    innerProd2ROABP.prefixProd (2 : Fin 4).succ innerProd2ROABP.source r *
    innerProd2ROABP.evalLayer 3 r innerProd2ROABP.sink = innerProd2
  simp_rw [h3]
  change ∑ r : Fin 2, ![X 0 * X 2, X 1] r *
    innerProd2ROABP.evalLayer 3 r innerProd2ROABP.sink = innerProd2
  rw [Fin.sum_univ_two]
  simp [ROABP.evalLayer, innerProd2ROABP, innerProd2, ROABP.sink]

theorem innerProd2_ne_zero : innerProd2 ≠ 0 := by
  intro h
  have hev := congrArg (eval (![1, 0, 1, 0] : Fin 4 → ℚ)) h
  simp [innerProd2] at hev

/-- The prefix-suffix cut rank of `x₀ x₂ + x₁ x₃` at cut `2` in standard order is exactly `2`,
confirming by Nisan's theorem that width `2` is strictly optimal. -/
theorem cutRank_innerProd2_two : cutRank (Equiv.refl (Fin 4)) 2 innerProd2 = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := innerProd2ROABP.cutRank_le_width 2
    rw [innerProd2ROABP_polynomial] at hle
    exact hle
  · let u0 : Fin 4 →₀ ℕ := Finsupp.single 0 1
    let u1 : Fin 4 →₀ ℕ := Finsupp.single 1 1
    let v0 : Fin 4 →₀ ℕ := Finsupp.single 2 1
    let v1 : Fin 4 →₀ ℕ := Finsupp.single 3 1
    have hu0 : ∀ i ∉ prefixVars (Equiv.refl (Fin 4)) 2, u0 i = 0 := fun i hi => by
      fin_cases i <;> simp [u0, mem_prefixVars] at hi ⊢
    have hu1 : ∀ i ∉ prefixVars (Equiv.refl (Fin 4)) 2, u1 i = 0 := fun i hi => by
      fin_cases i <;> simp [u1, mem_prefixVars] at hi ⊢
    have hv0 : ∀ i ∉ suffixVars (Equiv.refl (Fin 4)) 2, v0 i = 0 := fun i hi => by
      fin_cases i <;> simp [v0, mem_suffixVars] at hi ⊢
    have hv1 : ∀ i ∉ suffixVars (Equiv.refl (Fin 4)) 2, v1 i = 0 := fun i hi => by
      fin_cases i <;> simp [v1, mem_suffixVars] at hi ⊢
    let r0 : cutRowSpace (Equiv.refl (Fin 4)) 2 innerProd2 :=
      ⟨cutRow (Equiv.refl (Fin 4)) 2 innerProd2 u0, Submodule.subset_span ⟨u0, hu0, rfl⟩⟩
    let r1 : cutRowSpace (Equiv.refl (Fin 4)) 2 innerProd2 :=
      ⟨cutRow (Equiv.refl (Fin 4)) 2 innerProd2 u1, Submodule.subset_span ⟨u1, hu1, rfl⟩⟩
    have hXmon : ∀ i : Fin 4,
        (X i : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single i 1) 1 := fun i => by
      rw [monomial_eq]
      simp
    have hcoeff_add : ∀ (p q : MvPolynomial (Fin 4) ℚ) (m : Fin 4 →₀ ℕ),
        (p + q).coeff m = p.coeff m + q.coeff m := fun p q m => by simp
    have hcoeff_eq : ∀ (a b : Fin 4),
        innerProd2.coeff (Finsupp.single a 1 + Finsupp.single b 1) =
          (if Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 =
              Finsupp.single a 1 + Finsupp.single b 1 then (1 : ℚ) else 0) +
          (if Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 =
              Finsupp.single a 1 + Finsupp.single b 1 then (1 : ℚ) else 0) := fun a b => by
      rw [innerProd2, hcoeff_add, hXmon 0, hXmon 2, hXmon 1, hXmon 3,
        monomial_mul_monomial, monomial_mul_monomial, coeff_monomial, coeff_monomial]
      simp
    have hli : LinearIndependent ℚ ![r0, r1] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hval := congrArg Subtype.val hg
      rw [Fin.sum_univ_two] at hval
      have hev0 := congrFun hval v0
      have hev1 := congrFun hval v1
      simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_zero, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, r0, r1, cutRow_apply_of_mem hv0, cutRow_apply_of_mem hv1, u0, u1,
        v0, v1, hcoeff_eq] at hev0 hev1
      have h01 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 ≠
          Finsupp.single 1 1 + Finsupp.single 2 1 := fun h => by
        have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h; simp at this
      have h03 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 ≠
          Finsupp.single 0 1 + Finsupp.single 3 1 := fun h => by
        have := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h; simp at this
      have h12 : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 ≠
          Finsupp.single 0 1 + Finsupp.single 2 1 := fun h => by
        have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h; simp at this
      have h02_ne_13 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 ≠
          Finsupp.single 1 1 + Finsupp.single 3 1 := h12.symm
      have h13 : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 ≠
          Finsupp.single 1 1 + Finsupp.single 2 1 := fun h => by
        have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h; simp at this
      have h10 : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 ≠
          Finsupp.single 0 1 + Finsupp.single 3 1 := fun h => by
        have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h; simp at this
      simp only [↓reduceIte, h01, h03, h12, h02_ne_13, h13, h10, add_zero, zero_add, mul_one,
        mul_zero] at hev0 hev1
      intro i
      fin_cases i
      · exact hev0
      · exact hev1
    have hcard := hli.fintype_card_le_finrank
    simpa [cutRank] using hcard

/-- Concrete non-vacuity of the condenser hitting set: `innerProd2` is hit by an explicit
condenser hitting set over `ℚ` built from `4` interpolation nodes and a grid of size
`4 * treeReductionDegBound 4 1 2 + 1`. -/
theorem exists_mem_roabpCondenserHittingSet_innerProd2 :
    let α : Fin 4 ↪ ℚ := ⟨fun i => (i.val : ℚ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
    let S : Finset ℚ :=
      (Finset.range (4 * 1 * treeReductionDegBound 4 1 (Nat.clog 2 4) + 1)).image
        (fun k : ℕ => (k : ℚ))
    ∃ a ∈ roabpCondenserHittingSet α (Equiv.refl (Fin 4)) 1 S, eval a innerProd2 ≠ 0 := by
  intro α S
  have hS : 4 * 1 * treeReductionDegBound 4 1 (Nat.clog 2 4) < S.card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self _
  have hmax : innerProd2ROABP.maxWidth ≤ 2 := by
    refine Finset.sup_le fun k _ => ?_
    fin_cases k <;> decide
  have hd : ∀ (k : Fin 4) (a : Fin (innerProd2ROABP.width k.castSucc))
      (b : Fin (innerProd2ROABP.width k.succ)), (innerProd2ROABP.layer k a b).natDegree ≤ 1 := by
    intro k a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [innerProd2ROABP]
  exact isHittingSet_roabpCondenserHittingSet α (Equiv.refl (Fin 4)) (w := 2) (by decide) hS
    innerProd2 ⟨innerProd2ROABP, rfl, hmax, hd, innerProd2ROABP_polynomial⟩ innerProd2_ne_zero

end Examples

end Cslib.Circuits.Arithmetic

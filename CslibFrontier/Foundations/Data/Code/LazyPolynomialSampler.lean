module

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

/-!
# Lazy Conditional Evaluation Sampling for Random Low-Degree Multivariate Polynomials

This module constructs an exact lazy conditional evaluation sampler for uniformly random
`m`-variate polynomials of bounded total degree `≤ d` over a finite field `F`, using iterative
Hadamard-product subspace propagation and linear-algebraic basis pruning.

## Main definitions

- `CslibFrontier.Code.TotalDegCoeff`: finite coefficient space of `m`-variate polynomials over `F`
  of total degree at most `d`.
- `CslibFrontier.Code.totalPolyOfCoeff`: linear embedding into `MvPolynomial (Fin m) F`.
- `CslibFrontier.Code.hadamardMul`: coordinatewise multiplication linear map on `ι → F`.
- `CslibFrontier.Code.hadamardSubspace`: `d`-layer Hadamard-product subspace over a finite point
  set `pts : ι → (Fin m → F)`.
- `CslibFrontier.Code.pruneBasis`: constructive basis pruning keeping only vectors outside the span
  of previously retained vectors.
- `CslibFrontier.Code.hadamardBasis`: pruned spanning basis of `hadamardSubspace pts d` of length
  at most `n`.
- `CslibFrontier.Code.polySimTotal`: exact lazy conditional sampler for `Q(α)` given prior query
  answers `Q(qs i) = bs i`.

## Main results

- `CslibFrontier.Code.hadamardSubspace_eq_range_evalTotalOnPts`: `hadamardSubspace pts d` equals
  the exact evaluation image of all total-degree-`≤ d` polynomials on `pts`.
- `CslibFrontier.Code.span_pruneBasis`, `CslibFrontier.Code.linearIndependent_pruneBasis`,
  `CslibFrontier.Code.length_pruneBasis_le`, and `CslibFrontier.Code.length_hadamardBasis_le`:
  basis correctness and polynomial-width bound (`≤ n`).
- `CslibFrontier.Code.polySimTotal_correct`: for every consistent query history `(qs, bs)` and
  every query point `α` and field value `β`, `polySimTotal` matches the exact conditional
  distribution `Pr_{Q ~ Unif}[Q(α) = β | ∀ i, Q(qs i) = bs i]`.
-/

public section

namespace CslibFrontier.Code

open Finset Cslib.Probability

/-- Finite coefficient space of `m`-variate polynomials over `F` of total degree at most `d`. -/
abbrev TotalDegCoeff (F : Type*) (m d : ℕ) : Type _ :=
  {e : Fin m → Fin (d + 1) // ∑ i : Fin m, (e i).1 ≤ d} → F

/-- Exponent vector in `Fin m →₀ ℕ` associated with a bounded total-degree exponent tuple. -/
noncomputable def totalExpFinsupp {m d : ℕ}
    (e : {e : Fin m → Fin (d + 1) // ∑ i : Fin m, (e i).1 ≤ d}) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e.1 i).1)

/-- Injectivity of `totalExpFinsupp`. -/
theorem totalExpFinsupp_injective {m d : ℕ} :
    Function.Injective (totalExpFinsupp (m := m) (d := d)) := by
  intro e₁ e₂ h
  have hfun := Finsupp.equivFunOnFinite.symm.injective h
  exact Subtype.ext (funext fun i => Fin.ext (congrFun hfun i))

/-- Linear embedding of `TotalDegCoeff F m d` into `MvPolynomial (Fin m) F`. -/
noncomputable def totalPolyOfCoeff {F : Type*} [CommSemiring F] (m d : ℕ) :
    TotalDegCoeff F m d →ₗ[F] MvPolynomial (Fin m) F where
  toFun c := ∑ e : {e : Fin m → Fin (d + 1) // ∑ i : Fin m, (e i).1 ≤ d},
    MvPolynomial.monomial (totalExpFinsupp e) (c e)
  map_add' c₁ c₂ := by simp [Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => by rw [MvPolynomial.smul_monomial, smul_eq_mul]

/-- Every polynomial in the image of `totalPolyOfCoeff m d` has total degree at most `d`. -/
theorem totalDegree_totalPolyOfCoeff_le {F : Type*} [CommSemiring F] {m d : ℕ}
    (c : TotalDegCoeff F m d) : (totalPolyOfCoeff m d c).totalDegree ≤ d := by
  simp only [totalPolyOfCoeff, LinearMap.coe_mk, AddHom.coe_mk]
  refine MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hsum : (totalExpFinsupp e).sum (fun _ => id) = ∑ i : Fin m, (e.1 i).1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  rw [hsum]
  exact e.2

/-- Surjectivity of `totalPolyOfCoeff m d` onto polynomials of total degree at most `d`. -/
theorem exists_totalPolyOfCoeff_eq {F : Type*} [CommSemiring F] {m d : ℕ}
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) :
    ∃ c : TotalDegCoeff F m d, totalPolyOfCoeff m d c = P := by
  refine ⟨fun e => P.coeff (totalExpFinsupp e), ?_⟩
  ext s
  by_cases hs : ∑ i : Fin m, s i ≤ d
  · let e : {e : Fin m → Fin (d + 1) // ∑ i : Fin m, (e i).1 ≤ d} :=
      ⟨fun i => ⟨s i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans hs)⟩, hs⟩
    have hs_eq : totalExpFinsupp e = s := by
      ext i; simp [totalExpFinsupp, e]
    rw [← hs_eq]
    simp only [totalPolyOfCoeff, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      exact ite_eq_right fun h => hne (totalExpFinsupp_injective h)
    · intro h; exact absurd (mem_univ e) h
  · have hP0 : P.coeff s = 0 := by
      by_contra hne
      apply hs
      have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hP
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
    rw [hP0]
    simp only [totalPolyOfCoeff, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    refine Finset.sum_eq_zero fun e _ => ite_eq_right fun hEq => ?_
    exfalso
    apply hs
    rw [← hEq]
    simpa [totalExpFinsupp] using e.2

/-- Coordinatewise (Hadamard) multiplication by a fixed vector `v : ι → F`. -/
def hadamardMul {F ι : Type*} [CommSemiring F] (v : ι → F) : (ι → F) →ₗ[F] (ι → F) where
  toFun u j := v j * u j
  map_add' u₁ u₂ := funext fun j => mul_add _ _ _
  map_smul' a u := funext fun j => by simp [mul_left_comm]

/-- Iterative Hadamard-product subspace propagation over a point set `pts : ι → (Fin m → F)`:
starts from the constant-`1` line and expands at each degree layer by coordinatewise multiplication
with the `m` coordinate vectors `j ↦ pts j i`. -/
def hadamardSubspace {F ι : Type*} [Field F] {m : ℕ} (pts : ι → (Fin m → F)) :
    ℕ → Submodule F (ι → F)
  | 0 => Submodule.span F {fun _ => (1 : F)}
  | t + 1 =>
      hadamardSubspace pts t ⊔
        ⨆ i : Fin m, (hadamardSubspace pts t).map (hadamardMul fun j => pts j i)

/-- Evaluation linear map `TotalDegCoeff F m d →ₗ[F] (ι → F)` on points `pts`. -/
noncomputable def evalTotalOnPts {F ι : Type*} [Field F] (m d : ℕ) (pts : ι → (Fin m → F)) :
    TotalDegCoeff F m d →ₗ[F] (ι → F) where
  toFun c j := MvPolynomial.eval (pts j) (totalPolyOfCoeff m d c)
  map_add' c₁ c₂ := funext fun j => by simp
  map_smul' a c := funext fun j => by simp

/-- `hadamardSubspace pts d` equals the exact evaluation image
`LinearMap.range (evalTotalOnPts m d pts)`. -/
theorem hadamardSubspace_eq_range_evalTotalOnPts {F ι : Type*} [Field F] {m : ℕ}
    (pts : ι → (Fin m → F)) (d : ℕ) :
    hadamardSubspace pts d = LinearMap.range (evalTotalOnPts m d pts) := by
  induction d with
  | zero =>
      apply le_antisymm
      · rw [hadamardSubspace, Submodule.span_le, Set.singleton_subset_iff]
        obtain ⟨c, hc⟩ := exists_totalPolyOfCoeff_eq (m := m) (d := 0) (1 : MvPolynomial (Fin m) F)
          (by simp)
        refine ⟨c, funext fun j => ?_⟩
        simp [evalTotalOnPts, hc]
      · rintro _ ⟨c, rfl⟩
        have hP := totalDegree_totalPolyOfCoeff_le c
        have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP)
        have hEq : evalTotalOnPts m 0 pts c =
            (totalPolyOfCoeff m 0 c).coeff 0 • (fun _ => (1 : F)) := by
          funext j
          simp only [evalTotalOnPts, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            mul_one]
          conv_lhs => rw [hconst]
          simp
        rw [hEq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  | succ t ih =>
      apply le_antisymm
      · rw [hadamardSubspace, sup_le_iff]
        constructor
        · rw [ih]
          rintro _ ⟨c, rfl⟩
          obtain ⟨c', hc'⟩ := exists_totalPolyOfCoeff_eq (m := m) (d := t + 1)
            (totalPolyOfCoeff m t c)
            ((totalDegree_totalPolyOfCoeff_le c).trans (Nat.le_succ t))
          exact ⟨c', funext fun j => by simp [evalTotalOnPts, hc']⟩
        · rw [iSup_le_iff]
          intro i
          rw [Submodule.map_le_iff_le_comap, ih]
          rintro _ ⟨c, rfl⟩
          have hdeg : (MvPolynomial.X i * totalPolyOfCoeff m t c).totalDegree ≤ t + 1 := by
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have := totalDegree_totalPolyOfCoeff_le c
            have hX : (MvPolynomial.X (R := F) i).totalDegree ≤ 1 := by
              rw [MvPolynomial.totalDegree_X]
            omega
          obtain ⟨c', hc'⟩ := exists_totalPolyOfCoeff_eq (m := m) (d := t + 1) _ hdeg
          refine ⟨c', funext fun j => ?_⟩
          simp [evalTotalOnPts, hadamardMul, hc']
      · rintro _ ⟨c, rfl⟩
        have hmon_mem : ∀ s : Fin m →₀ ℕ, s.sum (fun _ k => k) ≤ t + 1 →
            (fun j => MvPolynomial.eval (pts j) (MvPolynomial.monomial s (1 : F))) ∈
              hadamardSubspace pts (t + 1) := by
          intro s hs
          by_cases hle : s.sum (fun _ k => k) ≤ t
          · have hdeg : (MvPolynomial.monomial s (1 : F)).totalDegree ≤ t :=
              (MvPolynomial.totalDegree_monomial_le _ _).trans hle
            obtain ⟨c', hc'⟩ := exists_totalPolyOfCoeff_eq (m := m) (d := t) _ hdeg
            have hmem : (fun j => MvPolynomial.eval (pts j) (MvPolynomial.monomial s (1 : F))) ∈
                hadamardSubspace pts t := by
              rw [ih]
              exact ⟨c', funext fun j => by simp [evalTotalOnPts, hc']⟩
            exact Submodule.mem_sup_left hmem
          · have hpos : 0 < s.sum (fun _ k => k) := by omega
            have hne : s ≠ 0 := fun h0 => by simp [h0] at hpos
            obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
            have hsi_pos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            let s' : Fin m →₀ ℕ := s - Finsupp.single i 1
            have hs_eq : s = Finsupp.single i 1 + s' := by
              ext k
              simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hki : i = k
              · subst hki; simp; omega
              · simp [hki]
            have hs'_sum : s'.sum (fun _ k => k) ≤ t := by
              have hadd : s.sum (fun _ k => k) = 1 + s'.sum (fun _ k => k) := by
                conv_lhs => rw [hs_eq]
                rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                  Finsupp.sum_single_index rfl]
              omega
            have hdeg' : (MvPolynomial.monomial s' (1 : F)).totalDegree ≤ t :=
              (MvPolynomial.totalDegree_monomial_le _ _).trans hs'_sum
            obtain ⟨c', hc'⟩ := exists_totalPolyOfCoeff_eq (m := m) (d := t) _ hdeg'
            have hmem' : (fun j => MvPolynomial.eval (pts j) (MvPolynomial.monomial s' (1 : F))) ∈
                hadamardSubspace pts t := by
              rw [ih]
              exact ⟨c', funext fun j => by simp [evalTotalOnPts, hc']⟩
            have hmul_eq :
                (fun j => MvPolynomial.eval (pts j) (MvPolynomial.monomial s (1 : F))) =
                  hadamardMul (fun j => pts j i)
                    (fun j => MvPolynomial.eval (pts j) (MvPolynomial.monomial s' (1 : F))) := by
              funext j
              have hm : MvPolynomial.monomial s (1 : F) =
                  MvPolynomial.X i * MvPolynomial.monomial s' (1 : F) := by
                rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← hs_eq]
              simp [hm, hadamardMul]
            rw [hmul_eq]
            exact Submodule.mem_sup_right
              (Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hmem'))
        have hP := (totalPolyOfCoeff m (t + 1) c).as_sum
        have hEq : evalTotalOnPts m (t + 1) pts c =
            ∑ s ∈ (totalPolyOfCoeff m (t + 1) c).support,
              (totalPolyOfCoeff m (t + 1) c).coeff s •
                (fun j => MvPolynomial.eval (pts j) (MvPolynomial.monomial s (1 : F))) := by
          funext j
          simp only [evalTotalOnPts, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          conv_lhs => rw [hP]
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]
        rw [hEq]
        refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
        have hle := (MvPolynomial.le_totalDegree hs).trans (totalDegree_totalPolyOfCoeff_le c)
        exact hmon_mem s hle

/-- Constructive basis pruning for a list of vectors in `Fin n → F`, discarding any vector already
in the span of previously retained vectors. -/
noncomputable def pruneBasis {F : Type*} [Field F] {n : ℕ} :
    List (Fin n → F) → List (Fin n → F)
  | [] => []
  | v :: vs =>
      let rest := pruneBasis vs
      @ite _ (v ∈ Submodule.span F {x : Fin n → F | x ∈ rest}) (Classical.propDecidable _)
        rest (v :: rest)

/-- `pruneBasis` preserves the linear span of a list of vectors. -/
theorem span_pruneBasis {F : Type*} [Field F] {n : ℕ} (L : List (Fin n → F)) :
    Submodule.span F {x : Fin n → F | x ∈ pruneBasis L} =
      Submodule.span F {x : Fin n → F | x ∈ L} := by
  induction L with
  | nil => simp [pruneBasis]
  | cons v vs ih =>
      have hset : {x : Fin n → F | x ∈ v :: vs} = insert v {x : Fin n → F | x ∈ vs} := by
        ext x; simp
      rw [hset]
      by_cases hv : v ∈ Submodule.span F {x : Fin n → F | x ∈ pruneBasis vs}
      · have hEq : pruneBasis (v :: vs) = pruneBasis vs := by simp [pruneBasis, hv]
        rw [hEq]
        rw [ih] at hv ⊢
        exact (Submodule.span_insert_eq_span hv).symm
      · have hEq : pruneBasis (v :: vs) = v :: pruneBasis vs := by simp [pruneBasis, hv]
        have hset2 : {x : Fin n → F | x ∈ v :: pruneBasis vs} =
            insert v {x : Fin n → F | x ∈ pruneBasis vs} := by
          ext x; simp
        rw [hEq, hset2, Submodule.span_insert, Submodule.span_insert, ih]

private theorem linearIndependent_of_list_eq {F α : Type*} [Field F] [AddCommGroup α] [Module F α]
    {l₁ l₂ : List α} (h : l₁ = l₂)
    (hl : LinearIndependent F (fun i : Fin l₂.length => l₂[i])) :
    LinearIndependent F (fun i : Fin l₁.length => l₁[i]) := by
  subst h
  exact hl

/-- The vectors returned by `pruneBasis` are linearly independent. -/
theorem linearIndependent_pruneBasis {F : Type*} [Field F] {n : ℕ} (L : List (Fin n → F)) :
    LinearIndependent F (fun i : Fin (pruneBasis L).length => (pruneBasis L)[i]) := by
  induction L with
  | nil =>
      exact linearIndependent_of_list_eq (l₂ := [])
        (by rfl : pruneBasis ([] : List (Fin n → F)) = [])
        (linearIndependent_iff'.mpr fun _ _ _ i => Fin.elim0 i)
  | cons v vs ih =>
      by_cases hv : v ∈ Submodule.span F {x : Fin n → F | x ∈ pruneBasis vs}
      · exact linearIndependent_of_list_eq (l₂ := pruneBasis vs) (by simp [pruneBasis, hv]) ih
      · refine linearIndependent_of_list_eq (l₂ := v :: pruneBasis vs) (by simp [pruneBasis, hv]) ?_
        rw [linearIndependent_iff']
        intro s g hsum i hi
        by_cases hi0 : i = 0
        · subst hi0
          by_contra hg0
          apply hv
          have hsolve : v = ∑ j ∈ s.erase 0, (-(g 0)⁻¹ * g j) • (v :: pruneBasis vs)[j] := by
            have hsplit := Finset.add_sum_erase s
              (fun j : Fin (pruneBasis vs).length.succ => g j • (v :: pruneBasis vs)[j]) hi
            rw [hsum] at hsplit
            have h0v : (v :: pruneBasis vs)[(0 : Fin (pruneBasis vs).length.succ)] = v := rfl
            rw [h0v] at hsplit
            have hv_eq : g 0 • v = -∑ j ∈ s.erase 0, g j • (v :: pruneBasis vs)[j] :=
              eq_neg_of_add_eq_zero_left hsplit
            calc v = (g 0)⁻¹ • (g 0 • v) := by rw [smul_smul, inv_mul_cancel₀ hg0, one_smul]
              _ = (g 0)⁻¹ • (-∑ j ∈ s.erase 0, g j • (v :: pruneBasis vs)[j]) := by rw [hv_eq]
              _ = ∑ j ∈ s.erase 0, (-(g 0)⁻¹ * g j) • (v :: pruneBasis vs)[j] := by
                  rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [smul_smul, neg_mul, neg_smul]
          rw [hsolve]
          refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
          refine Submodule.subset_span ?_
          change (pruneBasis vs)[j'] ∈ pruneBasis vs
          exact List.getElem_mem _
        · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
          let s' : Finset (Fin (pruneBasis vs).length) :=
            univ.filter fun j' => j'.succ ∈ s
          have hsum' : ∑ j' ∈ s', g j'.succ • (pruneBasis vs)[j'] = 0 := by
            have hbi : ∑ j' ∈ s', g j'.succ • (pruneBasis vs)[j'] =
                ∑ j ∈ s.erase 0, g j • (v :: pruneBasis vs)[j] := by
              refine Finset.sum_bij (fun j' _ => j'.succ)
                (fun j' hj' => Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, (mem_filter.mp hj').2⟩)
                (fun _ _ _ _ h => Fin.succ_injective _ h)
                (fun j hj => by
                  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hj).1
                  exact ⟨j', mem_filter.mpr ⟨mem_univ _, (Finset.mem_erase.mp hj).2⟩, rfl⟩)
                (fun j' _ => rfl)
            rw [hbi]
            by_cases h0s : (0 : Fin (pruneBasis vs).length.succ) ∈ s
            · have hg0 : g 0 = 0 := by
                by_contra hg0
                apply hv
                have hsplit := Finset.add_sum_erase s
                  (fun j : Fin (pruneBasis vs).length.succ => g j • (v :: pruneBasis vs)[j]) h0s
                rw [hsum] at hsplit
                have hv_eq : g 0 • v = -∑ j ∈ s.erase 0, g j • (v :: pruneBasis vs)[j] :=
                  eq_neg_of_add_eq_zero_left hsplit
                have hsolve : v =
                    ∑ j ∈ s.erase 0, (-(g 0)⁻¹ * g j) • (v :: pruneBasis vs)[j] := by
                  calc v = (g 0)⁻¹ • (g 0 • v) := by rw [smul_smul, inv_mul_cancel₀ hg0, one_smul]
                    _ = (g 0)⁻¹ • (-∑ j ∈ s.erase 0, g j • (v :: pruneBasis vs)[j]) := by rw [hv_eq]
                    _ = ∑ j ∈ s.erase 0, (-(g 0)⁻¹ * g j) • (v :: pruneBasis vs)[j] := by
                        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                        refine Finset.sum_congr rfl fun j _ => ?_
                        rw [smul_smul, neg_mul, neg_smul]
                rw [hsolve]
                refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
                obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hj).1
                refine Submodule.subset_span ?_
                change (pruneBasis vs)[j'] ∈ pruneBasis vs
                exact List.getElem_mem _
              have hsplit := Finset.add_sum_erase s
                (fun j : Fin (pruneBasis vs).length.succ => g j • (v :: pruneBasis vs)[j]) h0s
              rw [hg0, zero_smul, zero_add] at hsplit
              exact hsplit.trans hsum
            · rw [Finset.erase_eq_of_notMem h0s]
              exact hsum
          exact (linearIndependent_iff'.mp ih) s' (fun j' => g j'.succ) hsum' i'
            (mem_filter.mpr ⟨mem_univ _, hi⟩)

/-- Every pruned basis in `Fin n → F` has length at most `n`. -/
theorem length_pruneBasis_le {F : Type*} [Field F] {n : ℕ} (L : List (Fin n → F)) :
    (pruneBasis L).length ≤ n := by
  have hli := linearIndependent_pruneBasis L
  have hle := hli.fintype_card_le_finrank
  simpa [Module.finrank_pi_fintype, Module.finrank_self] using hle

/-- Iterative pruned spanning basis of `hadamardSubspace pts d` of length at most `n`. -/
noncomputable def hadamardBasis {F : Type*} [Field F] {m n : ℕ} (pts : Fin n → (Fin m → F)) :
    ℕ → List (Fin n → F)
  | 0 => pruneBasis [fun _ => (1 : F)]
  | t + 1 =>
      let prev := hadamardBasis pts t
      let expanded :=
        prev ++ (List.ofFn fun i : Fin m => prev.map (hadamardMul fun j => pts j i)).flatten
      pruneBasis expanded

/-- At every degree layer `d`, `hadamardBasis pts d` stores at most `n` vectors. -/
theorem length_hadamardBasis_le {F : Type*} [Field F] {m n : ℕ}
    (pts : Fin n → (Fin m → F)) (d : ℕ) : (hadamardBasis pts d).length ≤ n := by
  cases d with
  | zero => exact length_pruneBasis_le _
  | succ t => exact length_pruneBasis_le _

/-- Exact lazy conditional evaluation sampler for uniformly random `m`-variate polynomials over `F`
of total degree at most `d`: given prior queries `qs : Fin ℓ → (Fin m → F)` with answers
`bs : Fin ℓ → F` and a new query point `α : Fin m → F`, samples `Q(α)` from its exact conditional
distribution using only `hadamardSubspace (Fin.snoc qs α) d`. -/
noncomputable def polySimTotal {F : Type*} [Field F] [Fintype F] {m d ℓ : ℕ}
    (qs : Fin ℓ → (Fin m → F)) (bs : Fin ℓ → F) (α : Fin m → F) : PMF F :=
  let pts : Fin (ℓ + 1) → (Fin m → F) := Fin.snoc qs α
  let V : Submodule F (Fin (ℓ + 1) → F) := hadamardSubspace pts d
  let eLast : Fin (ℓ + 1) → F := fun j => if j = Fin.last ℓ then 1 else 0
  @dite _ (∃ v ∈ V, ∀ i : Fin ℓ, v i.castSucc = bs i) (Classical.propDecidable _)
    (fun hEx =>
      @ite _ (eLast ∈ V) (Classical.propDecidable _)
        (PMF.uniformOfFintype F)
        (PMF.pure (hEx.choose (Fin.last ℓ))))
    (fun _ => PMF.uniformOfFintype F)

/-- Exact conditional-probability identity for `polySimTotal`: for every consistent query history
`(qs, bs)` admitting a polynomial of total degree at most `d`, and every `(α, β) ∈ F^m × F`,
`polySimTotal qs bs α β` equals the exact conditional probability
`Pr_{Q ~ Unif}[Q(α) = β | ∀ i, Q(qs i) = bs i]`. -/
theorem polySimTotal_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d ℓ : ℕ} (qs : Fin ℓ → (Fin m → F)) (bs : Fin ℓ → F) (α : Fin m → F) (β : F)
    (hcons : ∃ c : TotalDegCoeff F m d,
      ∀ i : Fin ℓ, MvPolynomial.eval (qs i) (totalPolyOfCoeff m d c) = bs i) :
    (polySimTotal (m := m) (d := d) qs bs α β : ENNReal) *
      (#(univ.filter fun c : TotalDegCoeff F m d =>
          ∀ i : Fin ℓ, MvPolynomial.eval (qs i) (totalPolyOfCoeff m d c) = bs i) : ENNReal) =
      (#(univ.filter fun c : TotalDegCoeff F m d =>
          (∀ i : Fin ℓ, MvPolynomial.eval (qs i) (totalPolyOfCoeff m d c) = bs i) ∧
          MvPolynomial.eval α (totalPolyOfCoeff m d c) = β) : ENNReal) := by
  classical
  let pts : Fin (ℓ + 1) → (Fin m → F) := Fin.snoc qs α
  let L : TotalDegCoeff F m d →ₗ[F] (Fin (ℓ + 1) → F) := evalTotalOnPts m d pts
  let V : Submodule F (Fin (ℓ + 1) → F) := hadamardSubspace pts d
  have hV_eq : V = LinearMap.range L := hadamardSubspace_eq_range_evalTotalOnPts pts d
  let eLast : Fin (ℓ + 1) → F := fun j => if j = Fin.last ℓ then 1 else 0
  have hEx : ∃ v ∈ V, ∀ i : Fin ℓ, v i.castSucc = bs i := by
    obtain ⟨c₀, hc₀⟩ := hcons
    refine ⟨L c₀, hV_eq ▸ ⟨c₀, rfl⟩, fun i => ?_⟩
    simp [L, evalTotalOnPts, pts, hc₀ i]
  have hfib_ker : ∀ v ∈ V,
      #(univ.filter fun c : TotalDegCoeff F m d => L c = v) =
        #(univ.filter fun c : TotalDegCoeff F m d => L c = 0) := by
    intro v hv
    rw [hV_eq] at hv
    obtain ⟨c₀, rfl⟩ := hv
    refine Finset.card_bij (fun c _ => c - c₀)
      (fun c hc => by
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        rw [map_sub, hc, sub_self])
      (fun _ _ _ _ h => sub_left_injective h)
      (fun z hz => by
        simp only [mem_filter, mem_univ, true_and] at hz
        refine ⟨z + c₀, ?_, add_sub_cancel_right z c₀⟩
        simp only [mem_filter, mem_univ, true_and, map_add, hz, zero_add])
  have hsnoc_iff : ∀ (c : TotalDegCoeff F m d) (γ : F),
      L c = Fin.snoc bs γ ↔
        (∀ i : Fin ℓ, MvPolynomial.eval (qs i) (totalPolyOfCoeff m d c) = bs i) ∧
        MvPolynomial.eval α (totalPolyOfCoeff m d c) = γ := by
    intro c γ
    constructor
    · intro hEq
      refine ⟨fun i => ?_, ?_⟩
      · have hi := congrFun hEq i.castSucc
        simpa [L, evalTotalOnPts, pts] using hi
      · have hl := congrFun hEq (Fin.last ℓ)
        simpa [L, evalTotalOnPts, pts] using hl
    · rintro ⟨h1, h2⟩
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [L, evalTotalOnPts, pts] using h2
      · simpa [L, evalTotalOnPts, pts] using h1 i
  have hpart :
      #(univ.filter fun c : TotalDegCoeff F m d =>
          ∀ i : Fin ℓ, MvPolynomial.eval (qs i) (totalPolyOfCoeff m d c) = bs i) =
        ∑ γ : F, #(univ.filter fun c : TotalDegCoeff F m d => L c = Fin.snoc bs γ) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, hsnoc_iff]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    · intro γ₁ _ γ₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro c hc1 hc2
      simp only [mem_filter, mem_univ, true_and, hsnoc_iff] at hc1 hc2
      exact hne (hc1.2.symm.trans hc2.2)
  have hrhs_eq :
      #(univ.filter fun c : TotalDegCoeff F m d =>
          (∀ i : Fin ℓ, MvPolynomial.eval (qs i) (totalPolyOfCoeff m d c) = bs i) ∧
          MvPolynomial.eval α (totalPolyOfCoeff m d c) = β) =
        #(univ.filter fun c : TotalDegCoeff F m d => L c = Fin.snoc bs β) := by
    congr 1; ext c; simp [hsnoc_iff]
  rw [hrhs_eq]
  have hpoly_eq : polySimTotal (m := m) (d := d) qs bs α =
      if eLast ∈ V then PMF.uniformOfFintype F else PMF.pure (hEx.choose (Fin.last ℓ)) := by
    unfold polySimTotal
    exact dite_eq_left hEx
  rw [hpoly_eq]
  by_cases heL : eLast ∈ V <;> simp only [heL, ↓reduceIte]
  · have hsnoc_mem : ∀ γ : F, Fin.snoc bs γ ∈ V := by
      intro γ
      let v₀ := hEx.choose
      have hv₀_mem : v₀ ∈ V := hEx.choose_spec.1
      have hv₀_bs : ∀ i : Fin ℓ, v₀ i.castSucc = bs i := hEx.choose_spec.2
      have hEq : Fin.snoc bs γ = v₀ + (γ - v₀ (Fin.last ℓ)) • eLast := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [eLast]
        · simp [eLast, Fin.castSucc_ne_last, hv₀_bs i]
      rw [hEq]
      exact V.add_mem hv₀_mem (V.smul_mem _ heL)
    have htotal : #(univ.filter fun c : TotalDegCoeff F m d =>
        ∀ i : Fin ℓ, MvPolynomial.eval (qs i) (totalPolyOfCoeff m d c) = bs i) =
        Fintype.card F * #(univ.filter fun c : TotalDegCoeff F m d => L c = 0) := by
      rw [hpart]
      have hterm : ∀ γ : F,
          #(univ.filter fun c : TotalDegCoeff F m d => L c = Fin.snoc bs γ) =
            #(univ.filter fun c : TotalDegCoeff F m d => L c = 0) := fun γ =>
        hfib_ker (Fin.snoc bs γ) (hsnoc_mem γ)
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [PMF.uniformOfFintype_apply, htotal, hfib_ker (Fin.snoc bs β) (hsnoc_mem β),
      Nat.cast_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
  · let β₀ : F := hEx.choose (Fin.last ℓ)
    have hsnoc_eq_v₀ : Fin.snoc bs β₀ = hEx.choose := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [β₀]
      · simp [hEx.choose_spec.2 i]
    have hsnoc_mem_iff : ∀ γ : F, Fin.snoc bs γ ∈ V ↔ γ = β₀ := by
      intro γ
      constructor
      · intro hγ
        by_contra hne
        have hdiff : Fin.snoc bs γ - hEx.choose = (γ - β₀) • eLast := by
          funext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp [eLast, β₀]
          · simp [eLast, Fin.castSucc_ne_last, hEx.choose_spec.2 i]
        have hmem_diff : (γ - β₀) • eLast ∈ V := hdiff ▸ V.sub_mem hγ hEx.choose_spec.1
        have heLast_mem : eLast ∈ V := by
          have := V.smul_mem ((γ - β₀)⁻¹) hmem_diff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        exact heL heLast_mem
      · rintro rfl
        rw [hsnoc_eq_v₀]
        exact hEx.choose_spec.1
    have hzero_of_ne : ∀ γ : F, γ ≠ β₀ →
        #(univ.filter fun c : TotalDegCoeff F m d => L c = Fin.snoc bs γ) = 0 := by
      intro γ hne
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ hEq
      have hmem : Fin.snoc bs γ ∈ V := hV_eq ▸ ⟨c, hEq⟩
      exact hne ((hsnoc_mem_iff γ).mp hmem)
    have htotal : #(univ.filter fun c : TotalDegCoeff F m d =>
        ∀ i : Fin ℓ, MvPolynomial.eval (qs i) (totalPolyOfCoeff m d c) = bs i) =
        #(univ.filter fun c : TotalDegCoeff F m d => L c = 0) := by
      rw [hpart, Finset.sum_eq_single β₀]
      · exact hfib_ker _ ((hsnoc_mem_iff β₀).mpr rfl)
      · intro γ _ hne; exact hzero_of_ne γ hne
      · intro h; exact absurd (mem_univ β₀) h
    rw [htotal, PMF.pure_apply]
    by_cases hβ : β = β₀
    · subst hβ
      rw [ite_eq_left (rfl : β₀ = hEx.choose (Fin.last ℓ)), one_mul,
        hfib_ker _ ((hsnoc_mem_iff β₀).mpr rfl)]
    · have hne' : β ≠ hEx.choose (Fin.last ℓ) := hβ
      simp [hne', hzero_of_ne β hβ]

end CslibFrontier.Code

end

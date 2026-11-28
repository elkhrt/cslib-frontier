module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fintype.BigOperators

/-!
# Vanishing Certificates on Finite Product Grids

This module formalizes degree-preserving Combinatorial Nullstellensatz ideal decompositions and
doubled-variable vanishing certificate polynomials for multivariate polynomials vanishing on
finite product grids `H^m ⊆ F^m` over a field `F`.

## Main definitions

- `uniVanishingPoly`: univariate vanishing polynomial `∏_{h ∈ H} (X - h)`.
- `gridVanishingPoly`: coordinate vanishing polynomial `Z_H^{(i)}(X) = ∏_{h ∈ H} (X_i - h)`.
- `evalCertAtZero`, `evalCertAtZH`: substitutions `Y ↦ 0` and `Y ↦ Z_H(X)` on
  `MvPolynomial (Fin m ⊕ Fin m) F`.

## Main results

- `vanishes_on_grid_iff_ideal_comb`: `P` vanishes on `H^m` iff `P = ∑ i, Q i * Z_H^{(i)}`
  with `Q i = 0 ∨ (Q i).totalDegree + |H| ≤ P.totalDegree`.
- `vanishes_on_grid_iff_vanishingCertificate`: `P` vanishes on `H^m` iff there exists
  `M ∈ F[X, Y]` with `M.totalDegree ≤ P.totalDegree`, `M(X, 0) = 0`, and `M(X, Z_H(X)) = P(X)`.
- `evalCertAtZero_totalDegree_le`, `evalCertAtZH_totalDegree_le`: total-degree bounds under
  certificate specialization.
-/

public section

open scoped BigOperators

namespace CslibFrontier.MvPolynomial

private lemma totalDegree_X_le_one {R σ : Type*} [CommSemiring R] (s : σ) :
    (MvPolynomial.X s : MvPolynomial σ R).totalDegree ≤ 1 := by
  by_cases h : Nontrivial R
  · exact le_of_eq (MvPolynomial.totalDegree_X s)
  · rw [not_nontrivial_iff_subsingleton] at h
    have h0 : (MvPolynomial.X s : MvPolynomial σ R) = 0 := Subsingleton.elim _ _
    simp [h0]

private noncomputable def embedVarPoly {F : Type*} [CommSemiring F] {m : ℕ}
    (i : Fin m) (p : Polynomial F) : MvPolynomial (Fin m) F :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) p

private lemma eval_embedVarPoly {F : Type*} [CommSemiring F] {m : ℕ}
    (i : Fin m) (p : Polynomial F) (a : Fin m → F) :
    MvPolynomial.eval a (embedVarPoly i p) = p.eval (a i) := by
  unfold embedVarPoly
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.eval₂_add, ih₁, ih₂]
  | monomial k c => simp [Polynomial.eval₂_monomial]

private lemma embedVarPoly_totalDegree_le {F : Type*} [CommSemiring F] {m : ℕ}
    (i : Fin m) (p : Polynomial F) :
    (embedVarPoly i p).totalDegree ≤ p.natDegree := by
  classical
  conv_lhs =>
    unfold embedVarPoly
    rw [p.as_sum_range, Polynomial.eval₂_finsetSum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_) (le_refl _)
  rw [Polynomial.eval₂_monomial]
  by_cases hc : p.coeff k = 0
  · simp [hc]
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have hk_le : k ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hc
    have hX := totalDegree_X_le_one (R := F) i
    exact le_trans (Nat.mul_le_mul_left k hX) (by simpa using hk_le)

/-- Univariate vanishing polynomial `Z_H(Y) = ∏_{h ∈ H} (Y - h)` on `H ⊆ F`. -/
noncomputable def uniVanishingPoly {F : Type*} [CommRing F] (H : Finset F) : Polynomial F :=
  ∏ h ∈ H, (Polynomial.X - Polynomial.C h)

/-- `uniVanishingPoly H` is monic. -/
theorem uniVanishingPoly_monic {F : Type*} [CommRing F] (H : Finset F) :
    (uniVanishingPoly H).Monic :=
  Polynomial.monic_prod_of_monic H _ fun h _ ↦ Polynomial.monic_X_sub_C h

/-- The degree of `uniVanishingPoly H` equals `|H|`. -/
theorem uniVanishingPoly_natDegree {F : Type*} [CommRing F] [Nontrivial F] (H : Finset F) :
    (uniVanishingPoly H).natDegree = H.card := by
  unfold uniVanishingPoly
  rw [Polynomial.natDegree_prod_of_monic H _ (fun h _ ↦ Polynomial.monic_X_sub_C h)]
  simp

/-- `uniVanishingPoly H` vanishes on every element of `H`. -/
theorem uniVanishingPoly_eval_eq_zero {F : Type*} [CommRing F] (H : Finset F)
    {x : F} (hx : x ∈ H) : (uniVanishingPoly H).eval x = 0 := by
  unfold uniVanishingPoly
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

/-- Coordinate vanishing polynomial `Z_H^{(i)}(X) = ∏_{h ∈ H} (X_i - h)`. -/
noncomputable def gridVanishingPoly {F : Type*} [CommRing F] {m : ℕ}
    (H : Finset F) (i : Fin m) : MvPolynomial (Fin m) F :=
  embedVarPoly i (uniVanishingPoly H)

private lemma gridVanishingPoly_eq_prod {F : Type*} [CommRing F] {m : ℕ}
    (H : Finset F) (i : Fin m) :
    gridVanishingPoly H i = ∏ h ∈ H, (MvPolynomial.X i - MvPolynomial.C h) := by
  unfold gridVanishingPoly embedVarPoly uniVanishingPoly
  change Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i) _ = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun h _ ↦ ?_
  simp

/-- `gridVanishingPoly H i` vanishes whenever `a i ∈ H`. -/
theorem eval_gridVanishingPoly_eq_zero {F : Type*} [CommRing F] {m : ℕ}
    (H : Finset F) (i : Fin m) {a : Fin m → F} (ha : a i ∈ H) :
    MvPolynomial.eval a (gridVanishingPoly H i) = 0 := by
  unfold gridVanishingPoly
  rw [eval_embedVarPoly]
  exact uniVanishingPoly_eval_eq_zero H ha

/-- Total degree of `gridVanishingPoly H i` is at most `|H|`. -/
theorem gridVanishingPoly_totalDegree_le {F : Type*} [CommRing F] [Nontrivial F] {m : ℕ}
    (H : Finset F) (i : Fin m) :
    (gridVanishingPoly H i).totalDegree ≤ H.card := by
  unfold gridVanishingPoly
  exact le_trans (embedVarPoly_totalDegree_le i _) (le_of_eq (uniVanishingPoly_natDegree H))

private lemma totalDegree_mul_gridVanishingPoly_eq {F : Type*} [Field F] {m : ℕ}
    (H : Finset F) (i : Fin m) {Q : MvPolynomial (Fin m) F} (hQ : Q ≠ 0) :
    (gridVanishingPoly H i * Q).totalDegree = Q.totalDegree + H.card := by
  classical
  have hle : (gridVanishingPoly H i * Q).totalDegree ≤ Q.totalDegree + H.card := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h1 := gridVanishingPoly_totalDegree_le H i
    omega
  refine le_antisymm hle ?_
  let wt (s : Fin m →₀ ℕ) : ℕ := s.sum fun _ e ↦ e
  let Top := Q.support.filter fun s ↦ wt s = Q.totalDegree
  have hTop_ne : Top.Nonempty := by
    obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_max_image Q.support wt
      (MvPolynomial.support_nonempty.mpr hQ)
    have hwt : wt α = Q.totalDegree := by
      apply le_antisymm (MvPolynomial.le_totalDegree hα_mem)
      rw [MvPolynomial.totalDegree]
      exact Finset.sup_le hα_max
    exact ⟨α, Finset.mem_filter.mpr ⟨hα_mem, hwt⟩⟩
  obtain ⟨α, hα_top, _⟩ := Finset.exists_max_image Top (fun s ↦ s i) hTop_ne
  have hα_mem : α ∈ Q.support := (Finset.mem_filter.mp hα_top).1
  have hα_wt : wt α = Q.totalDegree := (Finset.mem_filter.mp hα_top).2
  have hZ_coeff : ∀ β : Fin m →₀ ℕ,
      (gridVanishingPoly H i).coeff β =
        if β = Finsupp.single i (β i) then (uniVanishingPoly H).coeff (β i) else 0 := by
    intro β
    conv_lhs =>
      unfold gridVanishingPoly embedVarPoly
      rw [(uniVanishingPoly H).as_sum_range, Polynomial.eval₂_finsetSum, MvPolynomial.coeff_sum]
    have hterm : ∀ k ∈ Finset.range ((uniVanishingPoly H).natDegree + 1),
        (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i)
          (Polynomial.monomial k ((uniVanishingPoly H).coeff k))).coeff β =
        if Finsupp.single i k = β then (uniVanishingPoly H).coeff k else 0 := by
      intro k _
      rw [Polynomial.eval₂_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.coeff_monomial]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hβ
    · by_cases hk : β i < (uniVanishingPoly H).natDegree + 1
      · rw [Finset.sum_eq_single (β i)]
        · simp [← hβ]
        · intro k _ hkne
          have hne_s : Finsupp.single i k ≠ β := by
            intro heq
            have := congrArg (fun f : Fin m →₀ ℕ ↦ f i) heq
            simp only [Finsupp.single_eq_same] at this
            exact hkne this
          simp [hne_s]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        intro k hk'
        rw [Finset.mem_range] at hk'
        have hne_s : Finsupp.single i k ≠ β := by
          intro heq
          have := congrArg (fun f : Fin m →₀ ℕ ↦ f i) heq
          simp only [Finsupp.single_eq_same] at this
          omega
        simp [hne_s]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne_s : Finsupp.single i k ≠ β := by
        intro heq
        apply hβ
        have hki : k = β i := by
          have := congrArg (fun f : Fin m →₀ ℕ ↦ f i) heq
          simpa using this
        rw [← heq, hki]
        simp
      simp [hne_s]
  let target : Fin m →₀ ℕ := Finsupp.single i H.card + α
  have hwt_add : ∀ u v : Fin m →₀ ℕ, wt (u + v) = wt u + wt v := fun u v ↦ by
    dsimp only [wt]
    rw [Finsupp.sum_fintype (u + v) _ (fun _ ↦ rfl), Finsupp.sum_fintype u _ (fun _ ↦ rfl),
      Finsupp.sum_fintype v _ (fun _ ↦ rfl)]
    simp [Finset.sum_add_distrib]
  have hcoeff_target : (gridVanishingPoly H i * Q).coeff target = Q.coeff α := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (Finsupp.single i H.card, α)]
    · rw [hZ_coeff]
      split_ifs with hs
      · rw [Finsupp.single_eq_same, ← uniVanishingPoly_natDegree H,
          ← Polynomial.leadingCoeff, (uniVanishingPoly_monic H).leadingCoeff, one_mul]
      · exfalso
        exact hs (by simp)
    · rintro ⟨β, γ⟩ hmem hne
      rw [Finset.mem_antidiagonal] at hmem
      by_cases hZ0 : (gridVanishingPoly H i).coeff β = 0
      · rw [hZ0, zero_mul]
      · by_cases hQ0 : Q.coeff γ = 0
        · rw [hQ0, mul_zero]
        · exfalso
          have hβ_deg : wt β ≤ H.card :=
            le_trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hZ0))
              (gridVanishingPoly_totalDegree_le H i)
          have hγ_deg : wt γ ≤ Q.totalDegree :=
            MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hQ0)
          have hwt_sum : wt β + wt γ = H.card + Q.totalDegree := by
            have h1 : wt (β + γ) = wt target := congrArg wt hmem
            rw [hwt_add, hwt_add, hα_wt] at h1
            have hws : wt (Finsupp.single i H.card) = H.card := by simp [wt]
            rwa [hws] at h1
          have hβ_eq : wt β = H.card := by omega
          have hβ_single : β = Finsupp.single i (β i) := by
            by_contra hns
            rw [hZ_coeff] at hZ0
            simp [hns] at hZ0
          have hβi_eq : β i = H.card := by
            have h1 : wt β = β i := by conv_lhs => rw [hβ_single]; simp [wt]
            omega
          have hβ_is : β = Finsupp.single i H.card := by rw [hβ_single, hβi_eq]
          have hγ_is : γ = α := by
            rw [hβ_is] at hmem
            exact add_left_cancel hmem
          exact hne (Prod.ext hβ_is hγ_is)
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (Eq.refl target)) hnot
  have ht_mem : target ∈ (gridVanishingPoly H i * Q).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_target]
    exact MvPolynomial.mem_support_iff.mp hα_mem
  have hle_t := MvPolynomial.le_totalDegree ht_mem
  have hwt_t : target.sum (fun _ e ↦ e) = Q.totalDegree + H.card := by
    change wt target = Q.totalDegree + H.card
    rw [hwt_add]
    have hws : wt (Finsupp.single i H.card) = H.card := by simp [wt]
    rw [hws, hα_wt]
    omega
  omega

/-- Degree-preserving Combinatorial Nullstellensatz ideal decomposition on `H^m`:
for nonempty `H ⊆ F`, `P` vanishes on `H^m` iff `P = ∑ i, Q i * gridVanishingPoly H i`
with `Q i = 0 ∨ (Q i).totalDegree + |H| ≤ P.totalDegree`. -/
theorem vanishes_on_grid_iff_ideal_comb {F : Type*} [Field F]
    {m : ℕ} {H : Finset F} (hH : H.Nonempty) (P : MvPolynomial (Fin m) F) :
    (∀ u : Fin m → H, MvPolynomial.eval (fun i ↦ (u i).1) P = 0) ↔
      ∃ Q : Fin m → MvPolynomial (Fin m) F,
        P = ∑ i : Fin m, Q i * gridVanishingPoly H i ∧
        ∀ i : Fin m, Q i = 0 ∨ (Q i).totalDegree + H.card ≤ P.totalDegree := by
  classical
  constructor
  · intro hvan
    have hvan' : ∀ x : Fin m → F, (∀ i, x i ∈ H) → MvPolynomial.eval x P = 0 := by
      intro x hx
      exact hvan (fun i ↦ ⟨x i, hx i⟩)
    obtain ⟨h, hdeg, hlin⟩ :=
      MvPolynomial.combinatorial_nullstellensatz_exists_linearCombination
        (fun _ : Fin m ↦ H) (fun _ ↦ hH) P hvan'
    refine ⟨fun i ↦ h i, ?_, ?_⟩
    · rw [hlin, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, gridVanishingPoly_eq_prod]
    · intro i
      by_cases hi : h i = 0
      · exact Or.inl hi
      · right
        have h1 := hdeg i
        rw [← gridVanishingPoly_eq_prod, totalDegree_mul_gridVanishingPoly_eq H i hi] at h1
        exact h1
  · rintro ⟨Q, rfl, _⟩ u
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul, eval_gridVanishingPoly_eq_zero H i (u i).2, mul_zero]

/-- Specialize the `Y`-variables (`Sum.inr`) of `M ∈ F[X, Y]` to `0`. -/
noncomputable def evalCertAtZero {F : Type*} [CommRing F] {m : ℕ}
    (M : MvPolynomial (Fin m ⊕ Fin m) F) : MvPolynomial (Fin m) F :=
  MvPolynomial.eval₂ MvPolynomial.C (Sum.elim MvPolynomial.X (fun _ ↦ 0)) M

/-- Specialize the `Y`-variables (`Sum.inr`) of `M ∈ F[X, Y]` to `Z_H(X)`. -/
noncomputable def evalCertAtZH {F : Type*} [CommRing F] {m : ℕ}
    (H : Finset F) (M : MvPolynomial (Fin m ⊕ Fin m) F) : MvPolynomial (Fin m) F :=
  MvPolynomial.eval₂ MvPolynomial.C (Sum.elim MvPolynomial.X (gridVanishingPoly H)) M

/-- Pointwise evaluation of `evalCertAtZero M`. -/
theorem eval_evalCertAtZero {F : Type*} [CommRing F] {m : ℕ}
    (M : MvPolynomial (Fin m ⊕ Fin m) F) (a : Fin m → F) :
    MvPolynomial.eval a (evalCertAtZero M) = MvPolynomial.eval (Sum.elim a 0) M := by
  unfold evalCertAtZero
  induction M using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [MvPolynomial.eval₂_add, ihp, ihq]
  | mul_X p s ih =>
    rw [MvPolynomial.eval₂_mul, map_mul, ih]
    rcases s with i | i <;> simp

/-- Pointwise evaluation of `evalCertAtZH H M`. -/
theorem eval_evalCertAtZH {F : Type*} [CommRing F] {m : ℕ}
    (H : Finset F) (M : MvPolynomial (Fin m ⊕ Fin m) F) (a : Fin m → F) :
    MvPolynomial.eval a (evalCertAtZH H M) =
      MvPolynomial.eval (Sum.elim a (fun i ↦ MvPolynomial.eval a (gridVanishingPoly H i))) M := by
  unfold evalCertAtZH
  induction M using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [MvPolynomial.eval₂_add, ihp, ihq]
  | mul_X p s ih =>
    rw [MvPolynomial.eval₂_mul, map_mul, ih]
    rcases s with i | i <;> simp

/-- Vanishing certificate characterization on finite product grids `H^m`:
`P` vanishes on `H^m` iff there exists `M ∈ F[X, Y]` with `M.totalDegree ≤ P.totalDegree`,
`evalCertAtZero M = 0`, and `evalCertAtZH H M = P`. -/
theorem vanishes_on_grid_iff_vanishingCertificate {F : Type*} [Field F]
    {m : ℕ} {H : Finset F} (hH : H.Nonempty) (P : MvPolynomial (Fin m) F) :
    (∀ u : Fin m → H, MvPolynomial.eval (fun i ↦ (u i).1) P = 0) ↔
      ∃ M : MvPolynomial (Fin m ⊕ Fin m) F,
        M.totalDegree ≤ P.totalDegree ∧
        evalCertAtZero M = 0 ∧
        evalCertAtZH H M = P := by
  classical
  constructor
  · intro hvan
    rcases (vanishes_on_grid_iff_ideal_comb hH P).mp hvan with ⟨Q, hP_eq, hQ_deg⟩
    let M : MvPolynomial (Fin m ⊕ Fin m) F :=
      ∑ i : Fin m, MvPolynomial.rename Sum.inl (Q i) * MvPolynomial.X (Sum.inr i)
    refine ⟨M, ?_, ?_, ?_⟩
    · refine le_trans (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_) (le_refl _)
      rcases hQ_deg i with h0 | hle
      · simp [h0]
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have hr := MvPolynomial.totalDegree_rename_le (Sum.inl : Fin m → Fin m ⊕ Fin m) (Q i)
        have hpos : 1 ≤ H.card := Finset.card_pos.mpr hH
        simp only [MvPolynomial.totalDegree_X]
        omega
    · unfold evalCertAtZero
      change MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X (fun _ ↦ 0)) M = 0
      dsimp only [M]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp
    · unfold evalCertAtZH
      change MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (gridVanishingPoly H)) M = P
      dsimp only [M]
      rw [map_sum, hP_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, MvPolynomial.eval₂Hom_X']
      simp only [Sum.elim_inr]
      congr 1
      change MvPolynomial.eval₂ MvPolynomial.C (Sum.elim MvPolynomial.X (gridVanishingPoly H))
        (MvPolynomial.rename Sum.inl (Q i)) = Q i
      induction (Q i) using MvPolynomial.induction_on with
      | C c => simp
      | add q₁ q₂ ih₁ ih₂ => rw [map_add, MvPolynomial.eval₂_add, ih₁, ih₂]
      | mul_X q j ih => rw [map_mul, MvPolynomial.rename_X, MvPolynomial.eval₂_mul, ih]; simp
  · rintro ⟨M, _, hM0, hMZH⟩ u
    let a : Fin m → F := fun i ↦ (u i).1
    have ha_ZH : (fun i ↦ MvPolynomial.eval a (gridVanishingPoly H i)) = 0 := by
      funext i
      exact eval_gridVanishingPoly_eq_zero H i (u i).2
    rw [← hMZH, eval_evalCertAtZH, ha_ZH, ← eval_evalCertAtZero, hM0, map_zero]

/-- Degree bound `(evalCertAtZero M).totalDegree ≤ M.totalDegree`. -/
theorem evalCertAtZero_totalDegree_le {F : Type*} [CommRing F] {m : ℕ}
    (M : MvPolynomial (Fin m ⊕ Fin m) F) :
    (evalCertAtZero M).totalDegree ≤ M.totalDegree := by
  conv_lhs => unfold evalCertAtZero; rw [M.as_sum]
  change (MvPolynomial.eval₂Hom MvPolynomial.C _ _).totalDegree ≤ _
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum_le fun α hα ↦ ?_) (le_refl _)
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  have hle : (∑ s : Fin m ⊕ Fin m,
      ((Sum.elim MvPolynomial.X (fun _ : Fin m ↦ (0 : MvPolynomial (Fin m) F)) s) ^
        (α s)).totalDegree) ≤ ∑ s : Fin m ⊕ Fin m, α s := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    rcases s with i | i
    · simp only [Sum.elim_inl]
      simpa using Nat.mul_le_mul_left (α (Sum.inl i)) (totalDegree_X_le_one i)
    · simp
  have htot : (∑ s : Fin m ⊕ Fin m, α s) ≤ M.totalDegree := by
    rw [← Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)]
    exact MvPolynomial.le_totalDegree hα
  exact le_trans hle htot

/-- Degree bound `(evalCertAtZH H M).totalDegree ≤ M.totalDegree * max 1 |H|`. -/
theorem evalCertAtZH_totalDegree_le {F : Type*} [CommRing F] [Nontrivial F] {m : ℕ}
    (H : Finset F) (M : MvPolynomial (Fin m ⊕ Fin m) F) :
    (evalCertAtZH H M).totalDegree ≤ M.totalDegree * max 1 H.card := by
  conv_lhs => unfold evalCertAtZH; rw [M.as_sum]
  change (MvPolynomial.eval₂Hom MvPolynomial.C _ _).totalDegree ≤ _
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum_le fun α hα ↦ ?_) (le_refl _)
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  have hterm : ∀ s : Fin m ⊕ Fin m,
      ((Sum.elim MvPolynomial.X (gridVanishingPoly H) s) ^ (α s)).totalDegree ≤
        α s * max 1 H.card := by
    intro s
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    rcases s with i | i
    · simp only [Sum.elim_inl, MvPolynomial.totalDegree_X]
      exact Nat.mul_le_mul_left (α (Sum.inl i)) (le_max_left 1 H.card)
    · simp only [Sum.elim_inr]
      exact Nat.mul_le_mul_left (α (Sum.inr i))
        (le_trans (gridVanishingPoly_totalDegree_le H i) (le_max_right 1 H.card))
  calc
    (∑ s : Fin m ⊕ Fin m,
        ((Sum.elim MvPolynomial.X (gridVanishingPoly H) s) ^ (α s)).totalDegree)
        ≤ ∑ s : Fin m ⊕ Fin m, α s * max 1 H.card := Finset.sum_le_sum fun s _ ↦ hterm s
    _ = (∑ s : Fin m ⊕ Fin m, α s) * max 1 H.card := (Finset.sum_mul _ _ _).symm
    _ ≤ M.totalDegree * max 1 H.card := by
          apply Nat.mul_le_mul_right
          rw [← Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)]
          exact MvPolynomial.le_totalDegree hα

end CslibFrontier.MvPolynomial

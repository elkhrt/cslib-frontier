module


public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# `k`-ary Helmert Orthonormal Basis, Fourier Analysis, and Noise Operator

Constructs the Helmert orthonormal basis on `Fin k` (`k ≥ 2`), multi-index `k`-ary multilinear
polynomials over `Fin L → (Fin m → ℝ)`, coordinate decompositions (`karyExpectCoeff`,
`karyDerivCoeff`, `karyInfluence`), Fourier expansions on `(Fin L → Fin k) → ℝ`, and the `k`-ary
Bonami–Beckner noise operator `karyNoiseOp` and noise stability `karyNoiseStability`.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.helmert`, `karyVec`, `helmertOpt`: Helmert orthonormal
  basis on
  `Fin k`.
* `CslibFrontier.Foundations.BooleanAnalysis.karySupp`, `karyDeg`, `karyPolyEval`,
  `karyExpectCoeff`,
  `karyDerivCoeff`, `karyInfluence`: `k`-ary multilinear polynomials and coordinate derivatives.
* `CslibFrontier.Foundations.BooleanAnalysis.karyFourierCoeff`, `karyNoiseKernel`, `karyNoiseOp`,
  `karyNoiseStability`, `karyMean`, `karyLowDegInfluence`: Fourier analysis and noise stability on
  `Fin L → Fin k`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.sum_helmert_mul_helmert`,
  `CslibFrontier.Foundations.BooleanAnalysis.sum_helmert_mul_helmert_col`: row and column
  orthonormality.
* `CslibFrontier.Foundations.BooleanAnalysis.karyPolyEval_update`: one-coordinate affine
  decomposition.
* `CslibFrontier.Foundations.BooleanAnalysis.karyPolyEval_karyFourierCoeff`: exact Fourier
  inversion.
* `CslibFrontier.Foundations.BooleanAnalysis.karyNoiseOp_eq_spectral`,
  `CslibFrontier.Foundations.BooleanAnalysis.karyNoiseStability_eq_sum`,
  `CslibFrontier.Foundations.BooleanAnalysis.sum_karyFourierCoeff_sq`: spectral formulas and
  Parseval identity.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Real
open scoped BigOperators

/-! ### Helmert orthonormal basis on `Fin k` -/

/-- Helmert orthonormal basis on `Fin k` with respect to the uniform distribution. -/
noncomputable def helmert (k : ℕ) (r a : Fin k) : ℝ :=
  if r.val = 0 then 1
  else if a.val < r.val then √((k : ℝ) / ((r.val : ℝ) * (r.val + 1 : ℝ)))
  else if a.val = r.val then -((r.val : ℝ) * √((k : ℝ) / ((r.val : ℝ) * (r.val + 1 : ℝ))))
  else 0

theorem helmert_zero {k : ℕ} [NeZero k] (a : Fin k) : helmert k 0 a = 1 := by
  simp [helmert]

private theorem card_fin_lt {k : ℕ} (r : Fin k) :
    (Finset.univ.filter fun a : Fin k => a.val < r.val).card = r.val := by
  let emb : Fin r.val → Fin k := fun j => ⟨j.val, lt_trans j.isLt r.isLt⟩
  have hinj : Function.Injective emb := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
  have hbij : Finset.image emb Finset.univ = Finset.univ.filter fun a : Fin k => a.val < r.val := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, emb]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun ha => ⟨⟨a.val, ha⟩, rfl⟩⟩
  rw [← hbij, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]

theorem sum_helmert_eq_zero {k : ℕ} {r : Fin k} (hr : r.val ≠ 0) :
    ∑ a : Fin k, helmert k r a = 0 := by
  let c : ℝ := √((k : ℝ) / ((r.val : ℝ) * (r.val + 1 : ℝ)))
  have hsplit : ∑ a : Fin k, helmert k r a =
      ∑ a ∈ Finset.univ.filter (fun a : Fin k => a.val < r.val), c +
      (-(r.val : ℝ) * c) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), add_comm]
    have hr_val : helmert k r r = -((r.val : ℝ) * c) := by simp [helmert, hr, c]
    rw [hr_val]
    have hrest : ∑ a ∈ Finset.univ.erase r, helmert k r a =
        ∑ a ∈ Finset.univ.filter (fun a : Fin k => a.val < r.val), c := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun a : Fin k => a.val < r.val)
        (s₂ := Finset.univ.erase r)]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have hlt : a.val < r.val := (Finset.mem_filter.1 ha).2
        simp [helmert, hr, hlt, c]
      · intro a ha
        have hlt : a.val < r.val := (Finset.mem_filter.1 ha).2
        exact Finset.mem_erase.2 ⟨fun h => by subst h; omega, Finset.mem_univ a⟩
      · intro a ha hnot
        have hne : a ≠ r := (Finset.mem_erase.1 ha).1
        have hnotlt : ¬ a.val < r.val := fun h => hnot (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)
        have hneval : a.val ≠ r.val := fun h => hne (Fin.ext h)
        simp [helmert, hr, hnotlt, hneval]
    rw [hrest]; ring
  rw [hsplit, Finset.sum_const, nsmul_eq_mul, card_fin_lt r]
  ring

private theorem sum_helmert_mul_of_lt {k : ℕ} {r s : Fin k} (hrs : r.val < s.val) :
    ∑ a : Fin k, helmert k r a * helmert k s a = 0 := by
  have hs0 : s.val ≠ 0 := by omega
  let cs : ℝ := √((k : ℝ) / ((s.val : ℝ) * (s.val + 1 : ℝ)))
  by_cases hr0 : r.val = 0
  · have hEq : ∀ a : Fin k, helmert k r a * helmert k s a = helmert k s a := fun a => by
      simp [helmert, hr0]
    simp_rw [hEq]
    exact sum_helmert_eq_zero hs0
  · have hEq : ∀ a : Fin k, helmert k r a * helmert k s a = cs * helmert k r a := fun a => by
      by_cases hle : a.val ≤ r.val
      · have has : a.val < s.val := lt_of_le_of_lt hle hrs
        have hsh : helmert k s a = cs := by simp [helmert, hs0, has, cs]
        rw [hsh, mul_comm]
      · have hnotlt : ¬ a.val < r.val := by omega
        have hne : a.val ≠ r.val := by omega
        simp [helmert, hr0, hnotlt, hne]
    simp_rw [hEq, ← Finset.mul_sum, sum_helmert_eq_zero hr0, mul_zero]

theorem sum_helmert_mul_helmert {k : ℕ} (r s : Fin k) :
    ∑ a : Fin k, helmert k r a * helmert k s a = if r = s then (k : ℝ) else 0 := by
  rcases lt_trichotomy r.val s.val with hlt | heq | hgt
  · have hne : r ≠ s := fun h => by subst h; omega
    simp only [hne, ↓reduceIte]
    exact sum_helmert_mul_of_lt hlt
  · have hrs : r = s := Fin.ext heq
    subst hrs
    simp only [↓reduceIte]
    by_cases hr0 : r.val = 0
    · simp [helmert, hr0]
    · let c : ℝ := √((k : ℝ) / ((r.val : ℝ) * (r.val + 1 : ℝ)))
      have hc2 : c ^ 2 = (k : ℝ) / ((r.val : ℝ) * (r.val + 1 : ℝ)) :=
        Real.sq_sqrt (by positivity)
      have hr_pos : (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hdiag : helmert k r r * helmert k r r = (r.val : ℝ) ^ 2 * c ^ 2 := by
        simp only [helmert, hr0, ↓reduceIte, lt_self_iff_false, c]; ring
      have hrest : ∑ a ∈ Finset.univ.erase r, helmert k r a * helmert k r a =
          ∑ a ∈ Finset.univ.filter (fun a : Fin k => a.val < r.val), c ^ 2 := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun a : Fin k => a.val < r.val)
          (s₂ := Finset.univ.erase r)]
        · refine Finset.sum_congr rfl fun a ha => ?_
          have hlt : a.val < r.val := (Finset.mem_filter.1 ha).2
          simp [helmert, hr0, hlt, c, sq]
        · intro a ha
          have hlt : a.val < r.val := (Finset.mem_filter.1 ha).2
          exact Finset.mem_erase.2 ⟨fun h => by subst h; omega, Finset.mem_univ a⟩
        · intro a ha hnot
          have hne : a ≠ r := (Finset.mem_erase.1 ha).1
          have hnotlt : ¬ a.val < r.val := fun h =>
            hnot (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)
          have hneval : a.val ≠ r.val := fun h => hne (Fin.ext h)
          simp [helmert, hr0, hnotlt, hneval]
      rw [hdiag, hrest, Finset.sum_const, nsmul_eq_mul, card_fin_lt r, hc2]
      have hden : (r.val : ℝ) * ((r.val : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden]
  · have hne : r ≠ s := fun h => by subst h; omega
    simp only [hne, ↓reduceIte]
    have hcomm : ∀ a : Fin k, helmert k r a * helmert k s a = helmert k s a * helmert k r a :=
      fun _ => mul_comm _ _
    simp_rw [hcomm]
    exact sum_helmert_mul_of_lt hgt

/-- Completeness (column orthonormality) of the Helmert basis on `Fin k`. -/
theorem sum_helmert_mul_helmert_col {k : ℕ} [NeZero k] (a b : Fin k) :
    ∑ r : Fin k, helmert k r a * helmert k r b = if a = b then (k : ℝ) else 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast NeZero.pos k
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r x => (√(k : ℝ))⁻¹ * helmert k r x
  have hMMT : M * M.transpose = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, M]
    have hpull : ∑ x : Fin k, (√(k : ℝ))⁻¹ * helmert k r x * ((√(k : ℝ))⁻¹ * helmert k s x) =
        ((√(k : ℝ))⁻¹ * (√(k : ℝ))⁻¹) * ∑ x : Fin k, helmert k r x * helmert k s x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull, sum_helmert_mul_helmert r s]
    split_ifs
    · have hsq : √(k : ℝ) * √(k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      rw [← mul_inv, hsq, inv_mul_cancel₀ hk_pos.ne']
    · ring
  have hMTM : M.transpose * M = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin k))).mp hMMT
  have hab := congrArg (fun A : Matrix (Fin k) (Fin k) ℝ => A a b) hMTM
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, M] at hab
  have hpull : ∑ r : Fin k, (√(k : ℝ))⁻¹ * helmert k r a * ((√(k : ℝ))⁻¹ * helmert k r b) =
      (k : ℝ)⁻¹ * ∑ r : Fin k, helmert k r a * helmert k r b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsq : (√(k : ℝ))⁻¹ * (√(k : ℝ))⁻¹ = (k : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hk_pos.le]
    calc (√(k : ℝ))⁻¹ * helmert k r a * ((√(k : ℝ))⁻¹ * helmert k r b)
        = ((√(k : ℝ))⁻¹ * (√(k : ℝ))⁻¹) * (helmert k r a * helmert k r b) := by ring
      _ = (k : ℝ)⁻¹ * (helmert k r a * helmert k r b) := by rw [hsq]
  rw [hpull] at hab
  have hmul := congrArg ((k : ℝ) * ·) hab
  rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at hmul
  simpa using hmul

/-- Embedding of `Fin k` into `Fin (k - 1) → ℝ` via the `k - 1` non-constant Helmert basis
functions. -/
noncomputable def karyVec (k : ℕ) (a : Fin k) : Fin (k - 1) → ℝ :=
  fun r => helmert k ⟨r.val + 1, by omega⟩ a

/-- Option-indexed Helmert basis element: `none ↦ 1`, `some r ↦ karyVec k a r`. -/
noncomputable def helmertOpt (k : ℕ) (o : Option (Fin (k - 1))) (a : Fin k) : ℝ :=
  match o with
  | none => 1
  | some r => karyVec k a r

theorem sum_karyVec_sq {k : ℕ} [NeZero k] (a : Fin k) :
    ∑ r : Fin (k - 1), karyVec k a r ^ 2 = (k : ℝ) - 1 := by
  have hcol := sum_helmert_mul_helmert_col a a
  simp only [↓reduceIte] at hcol
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k)), helmert_zero, mul_one] at hcol
  have hbij : ∑ r : Fin (k - 1), karyVec k a r ^ 2 =
      ∑ r ∈ Finset.univ.erase (0 : Fin k), helmert k r a * helmert k r a := by
    refine Finset.sum_bij (fun (r : Fin (k - 1)) _ => (⟨r.val + 1, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_erase.2 ⟨by intro h; have := congrArg Fin.val h; simp at this,
        Finset.mem_univ _⟩
    · intro r₁ _ r₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro r hr
      have hr0 : r.val ≠ 0 := fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
      refine ⟨⟨r.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; omega
    · intro r _; simp [karyVec, sq]
  linarith

theorem sum_karyVec_eq_zero {k : ℕ} (r : Fin (k - 1)) :
    ∑ a : Fin k, karyVec k a r = 0 :=
  sum_helmert_eq_zero (r := ⟨r.val + 1, by omega⟩) (by simp)

theorem sum_karyVec_mul_karyVec {k : ℕ} (r s : Fin (k - 1)) :
    ∑ a : Fin k, karyVec k a r * karyVec k a s = if r = s then (k : ℝ) else 0 := by
  have h := sum_helmert_mul_helmert (⟨r.val + 1, by omega⟩ : Fin k) ⟨s.val + 1, by omega⟩
  have hiff : (⟨r.val + 1, by omega⟩ : Fin k) = ⟨s.val + 1, by omega⟩ ↔ r = s := by
    constructor
    · intro heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
    · intro heq; subst heq; rfl
  simpa [karyVec, hiff] using h

theorem sum_helmertOpt_mul {k : ℕ} (o₁ o₂ : Option (Fin (k - 1))) :
    ∑ a : Fin k, helmertOpt k o₁ a * helmertOpt k o₂ a = if o₁ = o₂ then (k : ℝ) else 0 := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp [helmertOpt]
    | some s =>
      simp only [helmertOpt, one_mul, reduceCtorEq, ↓reduceIte]
      exact sum_karyVec_eq_zero s
  | some r =>
    cases o₂ with
    | none =>
      simp only [helmertOpt, mul_one, reduceCtorEq, ↓reduceIte]
      exact sum_karyVec_eq_zero r
    | some s =>
      simpa [helmertOpt] using sum_karyVec_mul_karyVec r s

/-! ### `k`-ary multilinear polynomials over `Fin L → (Fin m → ℝ)` -/

/-- Support (set of non-constant coordinates) of a multi-index `α : Fin L → Option (Fin m)`. -/
@[expose] def karySupp {L m : ℕ} (α : Fin L → Option (Fin m)) : Finset (Fin L) :=
  Finset.univ.filter fun i => (α i).isSome

theorem karySupp_eq_filter {L m : ℕ} (α : Fin L → Option (Fin m)) :
    karySupp α = Finset.univ.filter fun i => (α i).isSome := rfl

theorem mem_karySupp {L m : ℕ} {α : Fin L → Option (Fin m)} {i : Fin L} :
    i ∈ karySupp α ↔ (α i).isSome := by
  simp [karySupp]

/-- Degree of a multi-index `α : Fin L → Option (Fin m)`. -/
@[expose] def karyDeg {L m : ℕ} (α : Fin L → Option (Fin m)) : ℕ :=
  (karySupp α).card

theorem karyDeg_eq_card {L m : ℕ} (α : Fin L → Option (Fin m)) :
    karyDeg α = (karySupp α).card := rfl

/-- Evaluation of a `k`-ary multilinear polynomial with coefficients `c` at `z`. -/
@[expose] def karyPolyEval {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ)
    (z : Fin L → Fin m → ℝ) : ℝ :=
  ∑ α : Fin L → Option (Fin m), c α * ∏ i : Fin L, match α i with
    | none => 1
    | some r => z i r

theorem karyPolyEval_eq_sum {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ)
    (z : Fin L → Fin m → ℝ) :
    karyPolyEval c z = ∑ α : Fin L → Option (Fin m), c α * ∏ i : Fin L, match α i with
      | none => 1
      | some r => z i r := rfl

/-- Coordinate expectation coefficient `E_t c`: retains terms with `α t = none`. -/
@[expose] def karyExpectCoeff {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ) (t : Fin L)
    (α : Fin L → Option (Fin m)) : ℝ :=
  if α t = none then c α else 0

theorem karyExpectCoeff_eq_ite {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ) (t : Fin L)
    (α : Fin L → Option (Fin m)) :
    karyExpectCoeff c t α = if α t = none then c α else 0 := rfl

/-- Coordinate partial-derivative coefficient `D_{t, r} c`: shifts `α t = some r` to `none`. -/
@[expose] def karyDerivCoeff {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ) (t : Fin L) (r : Fin m)
    (α : Fin L → Option (Fin m)) : ℝ :=
  if α t = none then c (Function.update α t (some r)) else 0

/-- Influence of coordinate `t` on a `k`-ary multilinear polynomial `c`. -/
@[expose] def karyInfluence {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ) (t : Fin L) : ℝ :=
  ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin m) => (α t).isSome), c α ^ 2

theorem karyInfluence_eq_sum {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ) (t : Fin L) :
    karyInfluence c t =
      ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin m) => (α t).isSome), c α ^ 2 := rfl

theorem karyInfluence_nonneg {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ) (t : Fin L) :
    0 ≤ karyInfluence c t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem karyInfluence_eq_sum_deriv {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ) (t : Fin L) :
    karyInfluence c t = ∑ r : Fin m, ∑ α : Fin L → Option (Fin m), karyDerivCoeff c t r α ^ 2 := by
  unfold karyInfluence
  have hinner : ∀ r : Fin m,
      ∑ α : Fin L → Option (Fin m), karyDerivCoeff c t r α ^ 2 =
        ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin m) => α t = some r), c α ^ 2 := by
    intro r
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α : Fin L → Option (Fin m) =>
      α t = none)]
    have hzero : ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin m) => ¬ α t = none),
        karyDerivCoeff c t r α ^ 2 = 0 :=
      Finset.sum_eq_zero fun α hα => by simp [karyDerivCoeff, (Finset.mem_filter.1 hα).2]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun α _ => Function.update α t (some r)) ?_ ?_ ?_ ?_
    · intro α _; simp
    · intro α₁ h₁ α₂ h₂ heq
      funext i
      by_cases hi : i = t
      · subst hi
        rw [(Finset.mem_filter.1 h₁).2, (Finset.mem_filter.1 h₂).2]
      · have := congrFun heq i
        simpa [Function.update_of_ne hi] using this
    · intro α hα
      refine ⟨Function.update α t none, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      funext i
      by_cases hi : i = t
      · subst hi; simp [(Finset.mem_filter.1 hα).2]
      · simp [Function.update_of_ne hi]
    · intro α hα; simp [karyDerivCoeff, (Finset.mem_filter.1 hα).2]
  simp_rw [hinner]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Option.isSome_iff_exists]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α h₁ h₂
    have e1 := (Finset.mem_filter.1 h₁).2
    have e2 := (Finset.mem_filter.1 h₂).2
    rw [e1] at e2
    exact hne (Option.some.inj e2)

theorem sum_karyInfluence {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ) :
    ∑ t : Fin L, karyInfluence c t = ∑ α : Fin L → Option (Fin m), (karyDeg α : ℝ) * c α ^ 2 := by
  simp only [karyInfluence, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, karyDeg, karySupp]

theorem karyPolyEval_update {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ) (t : Fin L)
    (z : Fin L → Fin m → ℝ) (v : Fin m → ℝ) :
    karyPolyEval c (Function.update z t v) =
      karyPolyEval (karyExpectCoeff c t) z +
        ∑ r : Fin m, v r * karyPolyEval (karyDerivCoeff c t r) z := by
  unfold karyPolyEval
  have hpart : ∑ α : Fin L → Option (Fin m),
        c α * ∏ i : Fin L,
          (match α i with | none => (1 : ℝ) | some r => Function.update z t v i r) =
      ∑ o : Option (Fin m), ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin m) => α t = o),
        c α * ∏ i : Fin L,
          (match α i with | none => (1 : ℝ) | some r => Function.update z t v i r) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  rw [hpart, Fintype.sum_option]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α : Fin L → Option (Fin m) =>
      α t = none)]
    have hzero : ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin m) => ¬ α t = none),
        karyExpectCoeff c t α * ∏ i : Fin L, (match α i with | none => 1 | some r => z i r) = 0 :=
      Finset.sum_eq_zero fun α hα => by simp [karyExpectCoeff, (Finset.mem_filter.1 hα).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hαt : α t = none := (Finset.mem_filter.1 hα).2
    simp only [karyExpectCoeff, hαt, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = t
    · subst hi; simp [hαt]
    · simp [Function.update_of_ne hi]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun α : Fin L → Option (Fin m) => α t = none)]
    have hzero : ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin m) => ¬ α t = none),
        v r * (karyDerivCoeff c t r α *
          ∏ i : Fin L, (match α i with | none => 1 | some r' => z i r')) = 0 :=
      Finset.sum_eq_zero fun α hα => by simp [karyDerivCoeff, (Finset.mem_filter.1 hα).2]
    rw [hzero, add_zero]
    refine (Finset.sum_bij (fun α _ => Function.update α t (some r)) ?_ ?_ ?_ ?_).symm
    · intro α _; simp
    · intro α₁ h₁ α₂ h₂ heq
      funext i
      by_cases hi : i = t
      · subst hi; rw [(Finset.mem_filter.1 h₁).2, (Finset.mem_filter.1 h₂).2]
      · have := congrFun heq i; simpa [Function.update_of_ne hi] using this
    · intro α hα
      refine ⟨Function.update α t none, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      funext i
      by_cases hi : i = t
      · subst hi; simp [(Finset.mem_filter.1 hα).2]
      · simp [Function.update_of_ne hi]
    · intro α hα
      have hαt : α t = none := (Finset.mem_filter.1 hα).2
      simp only [karyDerivCoeff, hαt, ↓reduceIte]
      have hprod : ∏ i : Fin L, (match Function.update α t (some r) i with
            | none => (1 : ℝ) | some r' => Function.update z t v i r') =
          v r * ∏ i : Fin L, (match α i with | none => (1 : ℝ) | some r' => z i r') := by
        have hL := (Finset.mul_prod_erase Finset.univ
          (fun i => match Function.update α t (some r) i with
            | none => (1 : ℝ) | some r' => Function.update z t v i r') (Finset.mem_univ t)).symm
        have hR := (Finset.mul_prod_erase Finset.univ
          (fun i => match α i with | none => (1 : ℝ) | some r' => z i r')
          (Finset.mem_univ t)).symm
        rw [hL, hR]
        simp only [Function.update_self, hαt, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ t := (Finset.mem_erase.1 hi).1
        simp [Function.update_of_ne hne]
      rw [hprod]; ring

theorem karyPolyEval_eq_of_eq_none {L m : ℕ} {c : (Fin L → Option (Fin m)) → ℝ}
    (hc : ∀ α, α ≠ (fun _ => none) → c α = 0) (z : Fin L → Fin m → ℝ) :
    karyPolyEval c z = c (fun _ => none) := by
  unfold karyPolyEval
  rw [Finset.sum_eq_single (fun _ => none)]
  · simp
  · intro α _ hne; simp [hc α hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem karyExpectCoeff_eq_zero_of_not_subset {L m : ℕ} {c : (Fin L → Option (Fin m)) → ℝ}
    {T : Finset (Fin L)} {t : Fin L} (hc : ∀ α, ¬ karySupp α ⊆ insert t T → c α = 0) :
    ∀ α, ¬ karySupp α ⊆ T → karyExpectCoeff c t α = 0 := by
  intro α hsub
  unfold karyExpectCoeff
  split_ifs with ht
  · refine hc α fun h => hsub fun i hi => ?_
    rcases Finset.mem_insert.1 (h hi) with rfl | hT
    · simp [karySupp, ht] at hi
    · exact hT
  · rfl

theorem karyExpectCoeff_eq_zero_of_deg_gt {L m : ℕ} {c : (Fin L → Option (Fin m)) → ℝ}
    {d : ℕ} (hc : ∀ α, d < karyDeg α → c α = 0) (t : Fin L) :
    ∀ α, d < karyDeg α → karyExpectCoeff c t α = 0 := by
  intro α hdeg
  unfold karyExpectCoeff
  split_ifs
  · exact hc α hdeg
  · rfl

theorem karyDerivCoeff_eq_zero_of_not_subset {L m : ℕ} {c : (Fin L → Option (Fin m)) → ℝ}
    {T : Finset (Fin L)} {t : Fin L} (hc : ∀ α, ¬ karySupp α ⊆ insert t T → c α = 0) (r : Fin m) :
    ∀ α, ¬ karySupp α ⊆ T → karyDerivCoeff c t r α = 0 := by
  intro α hsub
  unfold karyDerivCoeff
  split_ifs with ht
  · refine hc (Function.update α t (some r)) fun h => hsub fun i hi => ?_
    have hit : i ≠ t := fun heq => by subst heq; simp [karySupp, ht] at hi
    have hi' : i ∈ karySupp (Function.update α t (some r)) := by
      simpa [karySupp, Function.update_of_ne hit] using hi
    rcases Finset.mem_insert.1 (h hi') with rfl | hT
    · exact absurd rfl hit
    · exact hT
  · rfl

theorem karyDerivCoeff_eq_zero_of_deg_gt {L m : ℕ} {c : (Fin L → Option (Fin m)) → ℝ}
    {d : ℕ} (hc : ∀ α, d + 1 < karyDeg α → c α = 0) (t : Fin L) (r : Fin m) :
    ∀ α, d < karyDeg α → karyDerivCoeff c t r α = 0 := by
  intro α hdeg
  unfold karyDerivCoeff
  split_ifs with ht
  · refine hc (Function.update α t (some r)) ?_
    have hsupp : karySupp (Function.update α t (some r)) = insert t (karySupp α) := by
      ext i
      by_cases hi : i = t
      · subst hi; simp [karySupp]
      · simp [karySupp, hi]
    have hnot : t ∉ karySupp α := by simp [karySupp, ht]
    have hcard : karyDeg (Function.update α t (some r)) = karyDeg α + 1 := by
      rw [karyDeg, hsupp, Finset.card_insert_of_notMem hnot, karyDeg]
    omega
  · rfl

theorem karyDerivCoeff_eq_zero_of_deg_zero {L m : ℕ} {c : (Fin L → Option (Fin m)) → ℝ}
    (hc : ∀ α, 0 < karyDeg α → c α = 0) (t : Fin L) (r : Fin m) :
    karyDerivCoeff c t r = 0 := by
  funext α
  unfold karyDerivCoeff
  split_ifs with ht
  · refine hc (Function.update α t (some r)) ?_
    rw [karyDeg]
    exact Finset.card_pos.mpr ⟨t, by simp [karySupp]⟩
  · rfl

theorem continuous_karyPolyEval {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ) :
    Continuous (karyPolyEval c) := by
  unfold karyPolyEval
  suffices ∀ (s : Finset (Fin L → Option (Fin m))),
      Continuous (fun z : Fin L → Fin m → ℝ =>
        ∑ α ∈ s, c α * ∏ i : Fin L, match α i with | none => (1 : ℝ) | some r => z i r) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert α s hα ih =>
    have hEq : (fun z : Fin L → Fin m → ℝ =>
        ∑ β ∈ insert α s, c β * ∏ i : Fin L, match β i with | none => (1 : ℝ) | some r => z i r) =
      fun z => c α * (∏ i : Fin L, match α i with | none => (1 : ℝ) | some r => z i r) +
        ∑ β ∈ s, c β * ∏ i : Fin L, match β i with | none => (1 : ℝ) | some r => z i r := by
      funext z; exact Finset.sum_insert hα
    rw [hEq]
    refine (continuous_const.mul ?_).add ih
    suffices ∀ t : Finset (Fin L),
        Continuous (fun z : Fin L → Fin m → ℝ =>
          ∏ i ∈ t, match α i with | none => (1 : ℝ) | some r => z i r) from this Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i t hi iht =>
      have hP : (fun z : Fin L → Fin m → ℝ =>
          ∏ j ∈ insert i t, match α j with | none => (1 : ℝ) | some r => z j r) =
        fun z => (match α i with | none => (1 : ℝ) | some r => z i r) *
          ∏ j ∈ t, match α j with | none => (1 : ℝ) | some r => z j r := by
        funext z; exact Finset.prod_insert hi
      rw [hP]
      refine Continuous.mul ?_ iht
      cases α i with
      | none => exact continuous_const
      | some r => exact (continuous_apply r).comp (continuous_apply i)

/-! ### Fourier expansion, `k`-ary noise operator, and noise stability on `Fin L → Fin k` -/

/-- Uniform expectation of `f : (Fin L → Fin k) → ℝ`. -/
@[expose] noncomputable def karyMean {L k : ℕ} (f : (Fin L → Fin k) → ℝ) : ℝ :=
  ((k : ℝ)⁻¹ ^ L) * ∑ x : Fin L → Fin k, f x

theorem karyMean_eq_avg {L k : ℕ} (f : (Fin L → Fin k) → ℝ) :
    karyMean f = ((k : ℝ)⁻¹ ^ L) * ∑ x : Fin L → Fin k, f x := rfl

/-- `k`-ary Fourier coefficient `f̂(α)` of `f : (Fin L → Fin k) → ℝ` with respect to the
Helmert orthonormal basis. -/
@[expose] noncomputable def karyFourierCoeff {L k : ℕ} (f : (Fin L → Fin k) → ℝ)
    (α : Fin L → Option (Fin (k - 1))) : ℝ :=
  ((k : ℝ)⁻¹ ^ L) * ∑ x : Fin L → Fin k, f x * ∏ i : Fin L, helmertOpt k (α i) (x i)

theorem karyFourierCoeff_eq_sum {L k : ℕ} (f : (Fin L → Fin k) → ℝ)
    (α : Fin L → Option (Fin (k - 1))) :
    karyFourierCoeff f α =
      ((k : ℝ)⁻¹ ^ L) * ∑ x : Fin L → Fin k, f x * ∏ i : Fin L, helmertOpt k (α i) (x i) := rfl

/-- Degree-`≤ d` influence of coordinate `t` on `f : (Fin L → Fin k) → ℝ`. -/
@[expose] noncomputable def karyLowDegInfluence {L k : ℕ} (f : (Fin L → Fin k) → ℝ) (d : ℕ)
    (t : Fin L) : ℝ :=
  ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin (k - 1)) =>
    (α t).isSome ∧ karyDeg α ≤ d), karyFourierCoeff f α ^ 2

theorem karyLowDegInfluence_eq_sum {L k : ℕ} (f : (Fin L → Fin k) → ℝ) (d : ℕ) (t : Fin L) :
    karyLowDegInfluence f d t =
      ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin (k - 1)) =>
        (α t).isSome ∧ karyDeg α ≤ d), karyFourierCoeff f α ^ 2 := rfl

theorem karyFourierCoeff_none {L k : ℕ} (f : (Fin L → Fin k) → ℝ) :
    karyFourierCoeff f (fun _ => none) = karyMean f := by
  simp [karyFourierCoeff, karyMean, helmertOpt]

theorem karyPolyEval_karyVec {L k : ℕ} (c : (Fin L → Option (Fin (k - 1))) → ℝ)
    (x : Fin L → Fin k) :
    karyPolyEval c (fun i => karyVec k (x i)) =
      ∑ α : Fin L → Option (Fin (k - 1)), c α * ∏ i : Fin L, helmertOpt k (α i) (x i) := by
  unfold karyPolyEval
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases α i <;> rfl

/-- Fourier inversion: evaluating `karyPolyEval (karyFourierCoeff f)` at
`fun i => karyVec k (x i)` recovers `f x` exactly. -/
theorem karyPolyEval_karyFourierCoeff {L k : ℕ} [NeZero k] (f : (Fin L → Fin k) → ℝ)
    (x : Fin L → Fin k) :
    karyPolyEval (karyFourierCoeff f) (fun i => karyVec k (x i)) = f x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast NeZero.pos k
  rw [karyPolyEval_karyVec]
  unfold karyFourierCoeff
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin L → Fin k,
      ∑ α : Fin L → Option (Fin (k - 1)),
        (k : ℝ)⁻¹ ^ L * (f y * ∏ i : Fin L, helmertOpt k (α i) (y i)) *
          ∏ i : Fin L, helmertOpt k (α i) (x i) =
      if y = x then f x else 0 := by
    intro y
    have hfactor : ∀ α : Fin L → Option (Fin (k - 1)),
        (k : ℝ)⁻¹ ^ L * (f y * ∏ i : Fin L, helmertOpt k (α i) (y i)) *
          ∏ i : Fin L, helmertOpt k (α i) (x i) =
        (k : ℝ)⁻¹ ^ L * f y *
          ∏ i : Fin L, (helmertOpt k (α i) (y i) * helmertOpt k (α i) (x i)) := fun α => by
      rw [Finset.prod_mul_distrib]; ring
    simp_rw [hfactor, ← Finset.mul_sum]
    have hprod_sum : ∑ α : Fin L → Option (Fin (k - 1)),
          ∏ i : Fin L, (helmertOpt k (α i) (y i) * helmertOpt k (α i) (x i)) =
        ∏ i : Fin L, ∑ o : Option (Fin (k - 1)), helmertOpt k o (y i) * helmertOpt k o (x i) :=
      (Fintype.prod_sum fun i o => helmertOpt k o (y i) * helmertOpt k o (x i)).symm
    have hcol : ∀ a b : Fin k,
        ∑ o : Option (Fin (k - 1)), helmertOpt k o a * helmertOpt k o b =
          if a = b then (k : ℝ) else 0 := fun a b => by
      rw [Fintype.sum_option]
      have h0 : helmertOpt k none a * helmertOpt k none b = helmert k 0 a * helmert k 0 b := by
        simp [helmertOpt, helmert_zero]
      have hpos : ∑ r : Fin (k - 1), helmertOpt k (some r) a * helmertOpt k (some r) b =
          ∑ r ∈ Finset.univ.erase (0 : Fin k), helmert k r a * helmert k r b := by
        refine Finset.sum_bij (fun (r : Fin (k - 1)) _ => (⟨r.val + 1, by omega⟩ : Fin k))
          ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_erase.2 ⟨by intro h; have := congrArg Fin.val h; simp at this,
            Finset.mem_univ _⟩
        · intro r₁ _ r₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro r hr
          have hr0 : r.val ≠ 0 := fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
          refine ⟨⟨r.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp; omega
        · intro r _; rfl
      rw [h0, hpos, Finset.add_sum_erase Finset.univ
        (fun r : Fin k => helmert k r a * helmert k r b) (Finset.mem_univ (0 : Fin k))]
      exact sum_helmert_mul_helmert_col a b
    rw [hprod_sum]
    simp_rw [hcol]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [mul_comm ((k : ℝ)⁻¹ ^ L), mul_assoc, ← mul_pow, inv_mul_cancel₀ hk_pos.ne', one_pow,
        mul_one]
    · simp only [hyx, ↓reduceIte]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hyx
      have hprod0 : ∏ j : Fin L, (if y j = x j then (k : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hprod0, mul_zero]
  simp_rw [hinner]
  simp

/-- Single-coordinate `ρ`-noise kernel on `Fin k`. -/
@[expose] noncomputable def karyNoiseKernel (k : ℕ) (ρ : ℝ) (a b : Fin k) : ℝ :=
  if a = b then ρ + (1 - ρ) / (k : ℝ) else (1 - ρ) / (k : ℝ)

theorem karyNoiseKernel_eq_ite (k : ℕ) (ρ : ℝ) (a b : Fin k) :
    karyNoiseKernel k ρ a b = if a = b then ρ + (1 - ρ) / (k : ℝ) else (1 - ρ) / (k : ℝ) := rfl

theorem karyNoiseKernel_nonneg {k : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a b : Fin k) : 0 ≤ karyNoiseKernel k ρ a b := by
  unfold karyNoiseKernel
  split_ifs <;> positivity

theorem sum_karyNoiseKernel {k : ℕ} [NeZero k] (ρ : ℝ) (a : Fin k) :
    ∑ b : Fin k, karyNoiseKernel k ρ a b = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  unfold karyNoiseKernel
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hrest : ∑ b ∈ Finset.univ.erase a, (if a = b then ρ + (1 - ρ) / (k : ℝ)
      else (1 - ρ) / (k : ℝ)) = ((k : ℝ) - 1) * ((1 - ρ) / (k : ℝ)) := by
    have hEq : ∀ b ∈ Finset.univ.erase a,
        (if a = b then ρ + (1 - ρ) / (k : ℝ) else (1 - ρ) / (k : ℝ)) = (1 - ρ) / (k : ℝ) :=
      fun b hb => by simp [(Finset.mem_erase.1 hb).1.symm]
    rw [Finset.sum_congr rfl hEq, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem
      (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
    rw [Nat.cast_sub hk1, Nat.cast_one]
  simp only [↓reduceIte, hrest]
  field_simp [hk_ne]
  ring

/-- `k`-ary Bonami–Beckner noise operator `T_ρ` on `(Fin L → Fin k) → ℝ`. -/
@[expose] noncomputable def karyNoiseOp {L k : ℕ} (ρ : ℝ) (f : (Fin L → Fin k) → ℝ)
    (x : Fin L → Fin k) : ℝ :=
  ∑ y : Fin L → Fin k, (∏ i : Fin L, karyNoiseKernel k ρ (x i) (y i)) * f y

theorem karyNoiseOp_mem_Icc {L k : ℕ} [NeZero k] {ρ a b : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (Fin L → Fin k) → ℝ} (hf : ∀ x, f x ∈ Set.Icc a b) (x : Fin L → Fin k) :
    karyNoiseOp ρ f x ∈ Set.Icc a b := by
  unfold karyNoiseOp
  have hsum1 : ∑ y : Fin L → Fin k, ∏ i : Fin L, karyNoiseKernel k ρ (x i) (y i) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => sum_karyNoiseKernel ρ (x i)
  have hnn : ∀ y : Fin L → Fin k, 0 ≤ ∏ i : Fin L, karyNoiseKernel k ρ (x i) (y i) :=
    fun y => Finset.prod_nonneg fun i _ => karyNoiseKernel_nonneg hρ0 hρ1 (x i) (y i)
  refine ⟨?_, ?_⟩
  · calc a = (∑ y : Fin L → Fin k, ∏ i : Fin L, karyNoiseKernel k ρ (x i) (y i)) * a := by
          rw [hsum1, one_mul]
      _ = ∑ y : Fin L → Fin k, (∏ i : Fin L, karyNoiseKernel k ρ (x i) (y i)) * a :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ y : Fin L → Fin k, (∏ i : Fin L, karyNoiseKernel k ρ (x i) (y i)) * f y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y).1 (hnn y)
  · calc ∑ y : Fin L → Fin k, (∏ i : Fin L, karyNoiseKernel k ρ (x i) (y i)) * f y
        ≤ ∑ y : Fin L → Fin k, (∏ i : Fin L, karyNoiseKernel k ρ (x i) (y i)) * b :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y).2 (hnn y)
      _ = (∑ y : Fin L → Fin k, ∏ i : Fin L, karyNoiseKernel k ρ (x i) (y i)) * b :=
          (Finset.sum_mul _ _ _).symm
      _ = b := by rw [hsum1, one_mul]

/-- Spectral action of `T_ρ` on arbitrary functions on `Fin L → Fin k`. -/
theorem karyNoiseOp_eq_spectral {L k : ℕ} [NeZero k] (ρ : ℝ) (f : (Fin L → Fin k) → ℝ)
    (x : Fin L → Fin k) :
    karyNoiseOp ρ f x =
      karyPolyEval (fun α => ρ ^ karyDeg α * karyFourierCoeff f α) (fun i => karyVec k (x i)) := by
  have h1d : ∀ (o : Option (Fin (k - 1))) (a : Fin k),
      ∑ b : Fin k, karyNoiseKernel k ρ a b * helmertOpt k o b =
        (if o.isSome then ρ else 1) * helmertOpt k o a := fun o a => by
    cases o with
    | none =>
      simp only [helmertOpt, mul_one, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact sum_karyNoiseKernel ρ a
    | some r =>
      simp only [helmertOpt, Option.isSome_some, ↓reduceIte]
      have hsplit : ∀ b : Fin k, karyNoiseKernel k ρ a b * karyVec k b r =
          (if a = b then ρ * karyVec k a r else 0) + ((1 - ρ) / (k : ℝ)) * karyVec k b r := by
        intro b; unfold karyNoiseKernel
        split_ifs with hab
        · subst hab; ring
        · ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
        sum_karyVec_eq_zero r, mul_zero, add_zero]
  unfold karyNoiseOp
  have hinv : ∀ y : Fin L → Fin k,
      f y = ∑ α : Fin L → Option (Fin (k - 1)),
        karyFourierCoeff f α * ∏ i : Fin L, helmertOpt k (α i) (y i) := fun y => by
    rw [← karyPolyEval_karyVec, karyPolyEval_karyFourierCoeff]
  rw [karyPolyEval_karyVec]
  simp_rw [hinv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hpull : ∀ y : Fin L → Fin k,
      (∏ i : Fin L, karyNoiseKernel k ρ (x i) (y i)) *
        (karyFourierCoeff f α * ∏ i : Fin L, helmertOpt k (α i) (y i)) =
      karyFourierCoeff f α *
        ∏ i : Fin L, (karyNoiseKernel k ρ (x i) (y i) * helmertOpt k (α i) (y i)) := fun y => by
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hpull, ← Finset.mul_sum]
  have hprod_sum : ∑ y : Fin L → Fin k,
        ∏ i : Fin L, (karyNoiseKernel k ρ (x i) (y i) * helmertOpt k (α i) (y i)) =
      ∏ i : Fin L, ∑ b : Fin k, karyNoiseKernel k ρ (x i) b * helmertOpt k (α i) b :=
    (Fintype.prod_sum fun i b => karyNoiseKernel k ρ (x i) b * helmertOpt k (α i) b).symm
  rw [hprod_sum]
  simp_rw [h1d, Finset.prod_mul_distrib]
  have hpow : ∏ i : Fin L, (if (α i).isSome then ρ else (1 : ℝ)) = ρ ^ karyDeg α := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, karyDeg, karySupp]
  rw [hpow]; ring

/-- `k`-ary noise stability `Stab_ρ[f] = E_x[f(x) · T_ρ f(x)]`. -/
@[expose] noncomputable def karyNoiseStability {L k : ℕ} (ρ : ℝ)
    (f : (Fin L → Fin k) → ℝ) : ℝ :=
  ((k : ℝ)⁻¹ ^ L) * ∑ x : Fin L → Fin k, f x * karyNoiseOp ρ f x

/-- Spectral formula for `k`-ary noise stability: `Stab_ρ[f] = ∑_α ρ^{|α|} f̂(α)²`. -/
theorem karyNoiseStability_eq_sum {L k : ℕ} [NeZero k] (ρ : ℝ) (f : (Fin L → Fin k) → ℝ) :
    karyNoiseStability ρ f =
      ∑ α : Fin L → Option (Fin (k - 1)), ρ ^ karyDeg α * karyFourierCoeff f α ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast NeZero.pos k
  unfold karyNoiseStability
  have hspec : ∀ x : Fin L → Fin k, karyNoiseOp ρ f x =
      ∑ β : Fin L → Option (Fin (k - 1)),
        ρ ^ karyDeg β * karyFourierCoeff f β * ∏ i : Fin L, helmertOpt k (β i) (x i) := fun x => by
    rw [karyNoiseOp_eq_spectral, karyPolyEval_karyVec]
  have hinv : ∀ x : Fin L → Fin k, f x =
      ∑ α : Fin L → Option (Fin (k - 1)),
        karyFourierCoeff f α * ∏ i : Fin L, helmertOpt k (α i) (x i) := fun x => by
    rw [← karyPolyEval_karyVec, karyPolyEval_karyFourierCoeff]
  have hexp : ∀ x : Fin L → Fin k, f x * karyNoiseOp ρ f x =
      ∑ α : Fin L → Option (Fin (k - 1)), ∑ β : Fin L → Option (Fin (k - 1)),
        (karyFourierCoeff f α * (ρ ^ karyDeg β * karyFourierCoeff f β)) *
          ∏ i : Fin L, (helmertOpt k (α i) (x i) * helmertOpt k (β i) (x i)) := fun x => by
    conv_lhs => rw [hinv x, hspec x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [Finset.sum_eq_single α]
  · rw [← Finset.mul_sum]
    have hps : ∑ x : Fin L → Fin k,
          ∏ i : Fin L, (helmertOpt k (α i) (x i) * helmertOpt k (α i) (x i)) =
        ∏ i : Fin L, ∑ a : Fin k, helmertOpt k (α i) a * helmertOpt k (α i) a :=
      (Fintype.prod_sum fun i a => helmertOpt k (α i) a * helmertOpt k (α i) a).symm
    rw [hps]
    simp only [sum_helmertOpt_mul, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hinv_k : (k : ℝ)⁻¹ ^ L * (k : ℝ) ^ L = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hk_pos.ne', one_pow]
    calc (k : ℝ)⁻¹ ^ L * (karyFourierCoeff f α * (ρ ^ karyDeg α * karyFourierCoeff f α) *
            (k : ℝ) ^ L)
        = ((k : ℝ)⁻¹ ^ L * (k : ℝ) ^ L) * (ρ ^ karyDeg α * karyFourierCoeff f α ^ 2) := by ring
      _ = ρ ^ karyDeg α * karyFourierCoeff f α ^ 2 := by rw [hinv_k, one_mul]
  · intro β _ hβα
    rw [← Finset.mul_sum]
    have hps : ∑ x : Fin L → Fin k,
          ∏ i : Fin L, (helmertOpt k (α i) (x i) * helmertOpt k (β i) (x i)) =
        ∏ i : Fin L, ∑ a : Fin k, helmertOpt k (α i) a * helmertOpt k (β i) a :=
      (Fintype.prod_sum fun i a => helmertOpt k (α i) a * helmertOpt k (β i) a).symm
    rw [hps]
    simp_rw [sum_helmertOpt_mul]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hβα
    have hprod0 : ∏ j : Fin L, (if α j = β j then (k : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])
    rw [hprod0, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Parseval identity on `Fin L → Fin k`: `E[f²] = ∑_α f̂(α)²`. -/
theorem sum_karyFourierCoeff_sq {L k : ℕ} [NeZero k] (f : (Fin L → Fin k) → ℝ) :
    ∑ α : Fin L → Option (Fin (k - 1)), karyFourierCoeff f α ^ 2 =
      ((k : ℝ)⁻¹ ^ L) * ∑ x : Fin L → Fin k, f x ^ 2 := by
  have h := karyNoiseStability_eq_sum 1 f
  have h1 : ∀ x : Fin L → Fin k, karyNoiseOp 1 f x = f x := fun x => by
    rw [karyNoiseOp_eq_spectral]
    simpa using karyPolyEval_karyFourierCoeff f x
  unfold karyNoiseStability at h
  simp only [one_pow, one_mul, h1, ← sq] at h
  exact h.symm

end CslibFrontier.Foundations.BooleanAnalysis

end

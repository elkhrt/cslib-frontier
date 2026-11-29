module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jordan Alternating-Projection Algebra for Quantum Witness Amplification

Division-free polynomial algebra for alternating two orthogonal projections `P₁` and `P₀ = E E†`
on an eigenvector `ψ` of `E† P₁ E` with eigenvalue `p ∈ ℝ`: the squared norm along every binary
outcome record `r : Fin m → Bool` equals the Bernoulli product weight of its agreement-bit string
`agreeBits r`, and distinct orthogonal eigenvectors remain orthogonal under every outcome record.

## Main definitions

- `agreeBits`: agreement indicators `d_0 = r_0`, `d_t = (r_t == r_{t-1})` of an alternating record.
- `agreeEquiv`: bijection `(Fin m → Bool) ≃ (Fin m → Bool)` given by `agreeBits`.
- `altStepOp`: single alternating projection step (`P₁`/`1 - P₁` at even steps, `P₀`/`1 - P₀` at
  odd steps).
- `altProjOp`: composition of `m` alternating projection steps along an outcome record.

## Main results

- `norm_sq_altProjOp_eigenvector`: `‖altProjOp E P₁ m r (E ψ)‖² = (∏ i, ...) * ‖ψ‖²`.
- `inner_altProjOp_eigenvectors`: orthogonal eigenvectors remain orthogonal after `altProjOp`.
-/

public section

namespace CslibFrontier.Quantum

open Finset
open scoped BigOperators

/-- Agreement indicators of an alternating-projection record `r : Fin m → Bool`:
`d_0 = r_0` and `d_t = (r_t == r_{t-1})` for `t ≥ 1`. -/
@[expose] def agreeBits {m : ℕ} (r : Fin m → Bool) : Fin m → Bool :=
  fun i => if h : i.val = 0 then r i else (r i == r ⟨i.val - 1, by omega⟩)

private def invAgreeBits {m : ℕ} (d : Fin m → Bool) : Fin m → Bool :=
  fun i =>
    (List.range (i.val + 1)).foldl
      (fun prev j => if h : j < m then (prev == d ⟨j, h⟩) else prev) true

private theorem invAgreeBits_zero {m : ℕ} (d : Fin m → Bool) (h0 : 0 < m) :
    invAgreeBits d ⟨0, h0⟩ = d ⟨0, h0⟩ := by
  simp [invAgreeBits, h0]

private theorem invAgreeBits_succ {m : ℕ} (d : Fin m → Bool) {i : ℕ} (hi : i + 1 < m) :
    invAgreeBits d ⟨i + 1, hi⟩ = (invAgreeBits d ⟨i, by omega⟩ == d ⟨i + 1, hi⟩) := by
  simp only [invAgreeBits, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    hi, ↓reduceDIte]

/-- Bijection between alternating-projection outcome strings and agreement bitstrings. -/
def agreeEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := agreeBits
  invFun := invAgreeBits
  left_inv r := by
    funext i
    rcases i with ⟨i, hi⟩
    induction i with
    | zero =>
      rw [invAgreeBits_zero _ hi]
      simp [agreeBits]
    | succ i ih =>
      rw [invAgreeBits_succ _ hi, ih (by omega)]
      simp only [agreeBits, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      cases r ⟨i, by omega⟩ <;> cases r ⟨i + 1, hi⟩ <;> rfl
  right_inv d := by
    funext i
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [agreeBits, ↓reduceDIte]
      exact invAgreeBits_zero d hi
    | succ i =>
      simp only [agreeBits, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
        invAgreeBits_succ d hi]
      cases invAgreeBits d ⟨i, by omega⟩ <;> cases d ⟨i + 1, hi⟩ <;> rfl

private def lastBit : (m : ℕ) → (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, r => r (Fin.last m)

private def jordanStepCoeff (m : ℕ) (prev b : Bool) (p : ℝ) : ℝ :=
  if m % 2 = 0 then
    if prev then 1 else if b then 1 - p else -p
  else
    if prev then (if b then p else 1) else (if b then 1 - p else -1)

private def jordanCoeff : (m : ℕ) → ℝ → (Fin m → Bool) → ℝ
  | 0, _, _ => 1
  | m + 1, p, r =>
    jordanCoeff m p (Fin.init r) *
      jordanStepCoeff m (lastBit m (Fin.init r)) (r (Fin.last m)) p

private def jordanBaseNormSq (m : ℕ) (prev : Bool) (p : ℝ) : ℝ :=
  if m % 2 = 0 then (if prev then 1 else p * (1 - p))
  else (if prev then p else 1 - p)

private theorem agreeBits_snoc {m : ℕ} (r : Fin (m + 1) → Bool) :
    agreeBits r = Fin.snoc (agreeBits (Fin.init r)) (r (Fin.last m) == lastBit m (Fin.init r)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    cases m with
    | zero => simp [agreeBits, lastBit]
    | succ m =>
      simp only [agreeBits, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
        lastBit, Fin.init]
      rfl
  · rw [Fin.snoc_castSucc]
    by_cases hj : j.val = 0
    · simp [agreeBits, hj, Fin.init]
    · simp only [agreeBits, Fin.val_castSucc, hj, ↓reduceDIte, Fin.init]
      rfl

private theorem jordanCoeff_sq_mul_baseNormSq (m : ℕ) (p : ℝ) (r : Fin m → Bool) :
    (jordanCoeff m p r) ^ 2 * jordanBaseNormSq m (lastBit m r) p =
      ∏ i : Fin m, if agreeBits r i then p else 1 - p := by
  induction m with
  | zero =>
    simp [jordanCoeff, jordanBaseNormSq, lastBit]
  | succ m ih =>
    rw [agreeBits_snoc r, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← ih (Fin.init r)]
    have hlast : lastBit (m + 1) r = r (Fin.last m) := rfl
    simp only [jordanCoeff, hlast, jordanStepCoeff, jordanBaseNormSq]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      cases lastBit m (Fin.init r) <;> cases r (Fin.last m) <;> simp <;> ring
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      cases lastBit m (Fin.init r) <;> cases r (Fin.last m) <;> simp <;> ring

section Operators

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The alternating projection step operator: `P₁` / `1 - P₁` on even steps, `P₀ = E E†` / `1 - P₀`
on odd steps. -/
@[expose] noncomputable def altStepOp (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H) (t : ℕ) (b : Bool) :
    H →ₗ[ℂ] H :=
  let P₀ : H →ₗ[ℂ] H := E.toLinearMap ∘ₗ E.toLinearMap.adjoint
  if t % 2 = 0 then (if b then P₁ else 1 - P₁) else (if b then P₀ else 1 - P₀)

/-- Product of `m` alternating projections along outcome string `r : Fin m → Bool`. -/
@[expose] noncomputable def altProjOp (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H) :
    (m : ℕ) → (Fin m → Bool) → H →ₗ[ℂ] H
  | 0, _ => 1
  | m + 1, r => altStepOp E P₁ m (r (Fin.last m)) ∘ₗ altProjOp E P₁ m (Fin.init r)

private noncomputable def jordanBaseVec (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H)
    (m : ℕ) (prev : Bool) (p : ℝ) (ψ : V) : H :=
  if m % 2 = 0 then
    if prev then E ψ else P₁ (E ψ) - (p : ℂ) • E ψ
  else
    if prev then P₁ (E ψ) else E ψ - P₁ (E ψ)

private theorem adjoint_comp_self_isometry (E : V →ₗᵢ[ℂ] H) :
    E.toLinearMap.adjoint ∘ₗ E.toLinearMap = 1 := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, one_apply_eq_self]
  exact E.inner_map_map u v

private theorem altProjOp_apply_eigenvector (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H)
    (hP₁_idem : P₁ ∘ₗ P₁ = P₁) {ψ : V} {p : ℝ}
    (heig : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ = (p : ℂ) • ψ)
    (m : ℕ) (r : Fin m → Bool) :
    altProjOp E P₁ m r (E ψ) =
      (jordanCoeff m p r : ℂ) • jordanBaseVec E P₁ m (lastBit m r) p ψ := by
  have hP₁P₁ : P₁ (P₁ (E ψ)) = P₁ (E ψ) := LinearMap.congr_fun hP₁_idem (E ψ)
  have hP₀_E : (E.toLinearMap ∘ₗ E.toLinearMap.adjoint) (E ψ) = E ψ := by
    change E ((E.toLinearMap.adjoint ∘ₗ E.toLinearMap) ψ) = E ψ
    rw [adjoint_comp_self_isometry]; rfl
  have hP₀_P₁ : (E.toLinearMap ∘ₗ E.toLinearMap.adjoint) (P₁ (E ψ)) = (p : ℂ) • E ψ := by
    change E ((E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ) = (p : ℂ) • E ψ
    rw [heig, map_smul]
  induction m with
  | zero =>
    simp [altProjOp, jordanCoeff, jordanBaseVec, lastBit]
  | succ m ih =>
    rw [altProjOp, LinearMap.comp_apply, ih (Fin.init r), map_smul]
    simp only [jordanCoeff, Complex.ofReal_mul, mul_smul]
    congr 1
    have hlast : lastBit (m + 1) r = r (Fin.last m) := rfl
    simp only [altStepOp, jordanStepCoeff, jordanBaseVec, hlast]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      cases lastBit m (Fin.init r) <;> cases r (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply, one_apply_eq_self,
          map_sub, map_smul, hP₁P₁, Complex.ofReal_neg]
        module
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_smul, hP₁P₁, Complex.ofReal_sub,
          Complex.ofReal_one]
        module
      · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply, one_apply_eq_self,
          Complex.ofReal_one, one_smul]
      · simp only [↓reduceIte, Complex.ofReal_one, one_smul]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      cases lastBit m (Fin.init r) <;> cases r (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply, one_apply_eq_self,
          map_sub, hP₀_E, hP₀_P₁, Complex.ofReal_neg, Complex.ofReal_one]
        module
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, hP₀_E, hP₀_P₁, Complex.ofReal_sub,
          Complex.ofReal_one]
        module
      · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply, one_apply_eq_self,
          hP₀_P₁, Complex.ofReal_one, one_smul]
      · simp only [↓reduceIte, hP₀_P₁]

private theorem norm_sq_jordanBaseVec (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H)
    (hP₁_symm : P₁.IsSymmetric) (hP₁_idem : P₁ ∘ₗ P₁ = P₁) {ψ : V} {p : ℝ}
    (heig : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ = (p : ℂ) • ψ)
    (m : ℕ) (prev : Bool) :
    ‖jordanBaseVec E P₁ m prev p ψ‖ ^ 2 = jordanBaseNormSq m prev p * ‖ψ‖ ^ 2 := by
  have hE : ‖E ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by rw [E.norm_map]
  have hinner_P₁ : inner ℂ (E ψ) (P₁ (E ψ)) = ((p * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : inner ℂ (E ψ) (P₁ (E ψ)) =
        inner ℂ ψ ((E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ) := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]; rfl
    rw [h1, heig, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    push_cast; rfl
  have hP₁_sq : ‖P₁ (E ψ)‖ ^ 2 = p * ‖ψ‖ ^ 2 := by
    have h1 : ((‖P₁ (E ψ)‖ ^ 2 : ℝ) : ℂ) = inner ℂ (P₁ (E ψ)) (P₁ (E ψ)) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
    have h2 : inner ℂ (P₁ (E ψ)) (P₁ (E ψ)) = inner ℂ (E ψ) (P₁ (E ψ)) := by
      rw [hP₁_symm, ← LinearMap.comp_apply, hP₁_idem]
    exact Complex.ofReal_injective (h1.trans (h2.trans hinner_P₁))
  have hre : RCLike.re (inner ℂ (E ψ) (P₁ (E ψ))) = p * ‖ψ‖ ^ 2 := by
    rw [hinner_P₁, RCLike.re_to_complex, Complex.ofReal_re]
  unfold jordanBaseVec jordanBaseNormSq
  by_cases hm : m % 2 = 0
  · simp only [hm, ↓reduceIte]
    cases prev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs,
        sq_abs, hP₁_sq, hE, inner_smul_right, ← inner_conj_symm]
      have hre2 : RCLike.re ((p : ℂ) * (starRingEnd ℂ) (inner ℂ (E ψ) (P₁ (E ψ)))) =
          p ^ 2 * ‖ψ‖ ^ 2 := by
        rw [hinner_P₁, Complex.conj_ofReal, ← Complex.ofReal_mul, RCLike.re_to_complex,
          Complex.ofReal_re]
        ring
      rw [hre2]; ring
    · simp only [↓reduceIte, hE, one_mul]
  · simp only [hm, ↓reduceIte]
    cases prev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [norm_sub_sq (𝕜 := ℂ), hE, hP₁_sq, hre]; ring
    · simp only [↓reduceIte, hP₁_sq]

/-- Exact squared norm of alternating projections on an eigenvector of `E† P₁ E`. -/
theorem norm_sq_altProjOp_eigenvector (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H)
    (hP₁_symm : P₁.IsSymmetric) (hP₁_idem : P₁ ∘ₗ P₁ = P₁) {ψ : V} {p : ℝ}
    (heig : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ = (p : ℂ) • ψ)
    (m : ℕ) (r : Fin m → Bool) :
    ‖altProjOp E P₁ m r (E ψ)‖ ^ 2 =
      (∏ i : Fin m, if agreeBits r i then p else 1 - p) * ‖ψ‖ ^ 2 := by
  rw [altProjOp_apply_eigenvector E P₁ hP₁_idem heig m r, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_jordanBaseVec E P₁ hP₁_symm hP₁_idem heig,
    ← mul_assoc, jordanCoeff_sq_mul_baseNormSq]

/-- Exact orthogonality of alternating projections on orthogonal eigenvectors of `E† P₁ E`. -/
theorem inner_altProjOp_eigenvectors (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H)
    (hP₁_symm : P₁.IsSymmetric) (hP₁_idem : P₁ ∘ₗ P₁ = P₁) {ψ ψ' : V} {p p' : ℝ}
    (heig : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ = (p : ℂ) • ψ)
    (heig' : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ' = (p' : ℂ) • ψ')
    (hperp : inner ℂ ψ ψ' = 0) (m : ℕ) (r : Fin m → Bool) :
    inner ℂ (altProjOp E P₁ m r (E ψ)) (altProjOp E P₁ m r (E ψ')) = 0 := by
  rw [altProjOp_apply_eigenvector E P₁ hP₁_idem heig m r,
    altProjOp_apply_eigenvector E P₁ hP₁_idem heig' m r,
    inner_smul_left, inner_smul_right]
  have hEE : inner ℂ (E ψ) (E ψ') = 0 := by rw [E.inner_map_map, hperp]
  have hEP : inner ℂ (E ψ) (P₁ (E ψ')) = 0 := by
    have h1 : inner ℂ (E ψ) (P₁ (E ψ')) =
        inner ℂ ψ ((E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ') := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]; rfl
    rw [h1, heig', inner_smul_right, hperp, mul_zero]
  have hPE : inner ℂ (P₁ (E ψ)) (E ψ') = 0 := by
    rw [hP₁_symm, hEP]
  have hPP : inner ℂ (P₁ (E ψ)) (P₁ (E ψ')) = 0 := by
    rw [hP₁_symm, ← LinearMap.comp_apply, hP₁_idem, hEP]
  suffices h0 : inner ℂ (jordanBaseVec E P₁ m (lastBit m r) p ψ)
      (jordanBaseVec E P₁ m (lastBit m r) p' ψ') = 0 by simp [h0]
  unfold jordanBaseVec
  by_cases hm : m % 2 = 0
  · simp only [hm, ↓reduceIte]
    cases lastBit m r
    · simp only [Bool.false_eq_true, ↓reduceIte, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, hEE, hEP, hPE, hPP, mul_zero, sub_self]
    · simp [hEE]
  · simp only [hm, ↓reduceIte]
    cases lastBit m r
    · simp [inner_sub_left, inner_sub_right, hEE, hEP, hPE, hPP]
    · simp [hPP]

end Operators

end CslibFrontier.Quantum

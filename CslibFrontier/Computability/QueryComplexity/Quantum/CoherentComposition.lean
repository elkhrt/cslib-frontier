module

public import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent Composition for Quantum Query Algorithms

Combinators for quantum query algorithms built on `Cslib.Quantum.run`:

- Measurement probability Lipschitz continuity (`abs_measureProb_sub_le_two_mul_norm`).
- Finite-dimensional unitary inversion and uncomputation (`toIsometryEquiv`, `runRev`,
  `run_runRev`).
- Sequential chaining (`seqAlg`, `run_seqAlg`), Householder state preparation (`prepState`), and
  coherent phase-kickback subroutine evaluation (`kickbackAlg`, `norm_run_kickbackAlg_sub_le`).
- Coherent oracle substitution (`composeOracleAlg`, `composeOracle_spec`): substituting
  `T_sub`-query `η`-error subroutines into a `T_out`-query outer algorithm uses `2 * T_sub * T_out`
  queries and perturbs acceptance probabilities by at most `4 * T_out * √η`.
- Classical-register controlled sequential composition (`pairCtrlAlg`,
  `measureProb_run_pairCtrlAlg`).
-/

public section

namespace CslibFrontier.QueryComplexity.Quantum

open Finset Cslib Cslib.BitString Cslib.Quantum Cslib.QueryComplexity
open scoped BigOperators

/-! ### Measurement Lipschitz bound and linear-isometry inversion -/

/-- Measurement probability is `2`-Lipschitz on unit vectors:
`|measureProb ψ S - measureProb φ S| ≤ 2 * ‖ψ - φ‖`. -/
theorem abs_measureProb_sub_le_two_mul_norm {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ ≤ 1) (hφ : ‖φ‖ ≤ 1) (S : Finset ι) :
    |measureProb ψ S - measureProb φ S| ≤ 2 * ‖ψ - φ‖ := by
  have h1 : |measureProb ψ S - measureProb φ S| ≤
      ∑ y ∈ S, ‖(ψ - φ).ofLp y‖ * (‖ψ.ofLp y‖ + ‖φ.ofLp y‖) := by
    rw [measureProb, measureProb, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    have hsq : ‖ψ.ofLp y‖ ^ 2 - ‖φ.ofLp y‖ ^ 2 =
        (‖ψ.ofLp y‖ - ‖φ.ofLp y‖) * (‖ψ.ofLp y‖ + ‖φ.ofLp y‖) := by ring
    rw [hsq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖ψ.ofLp y‖ + ‖φ.ofLp y‖)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (ψ.ofLp y) (φ.ofLp y)) (by positivity)
  have hcs : (∑ y ∈ S, ‖(ψ - φ).ofLp y‖ * (‖ψ.ofLp y‖ + ‖φ.ofLp y‖)) ^ 2 ≤
      (∑ y ∈ S, ‖(ψ - φ).ofLp y‖ ^ 2) * (∑ y ∈ S, (‖ψ.ofLp y‖ + ‖φ.ofLp y‖) ^ 2) :=
    sum_mul_sq_le_sq_mul_sq S (fun y => ‖(ψ - φ).ofLp y‖) (fun y => ‖ψ.ofLp y‖ + ‖φ.ofLp y‖)
  have hleft : ∑ y ∈ S, ‖(ψ - φ).ofLp y‖ ^ 2 ≤ ‖ψ - φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hright : ∑ y ∈ S, (‖ψ.ofLp y‖ + ‖φ.ofLp y‖) ^ 2 ≤ 4 := by
    calc
      ∑ y ∈ S, (‖ψ.ofLp y‖ + ‖φ.ofLp y‖) ^ 2
        ≤ ∑ y : ι, (‖ψ.ofLp y‖ + ‖φ.ofLp y‖) ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ ∑ y : ι, (2 * ‖ψ.ofLp y‖ ^ 2 + 2 * ‖φ.ofLp y‖ ^ 2) :=
          sum_le_sum fun y _ => by nlinarith [sq_nonneg (‖ψ.ofLp y‖ - ‖φ.ofLp y‖)]
      _ = 2 * ‖ψ‖ ^ 2 + 2 * ‖φ‖ ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq]
      _ ≤ 4 := by nlinarith [norm_nonneg ψ, norm_nonneg φ]
  have hsum_nonneg : 0 ≤ ∑ y ∈ S, ‖(ψ - φ).ofLp y‖ * (‖ψ.ofLp y‖ + ‖φ.ofLp y‖) :=
    sum_nonneg fun _ _ => by positivity
  have hsq_le : (∑ y ∈ S, ‖(ψ - φ).ofLp y‖ * (‖ψ.ofLp y‖ + ‖φ.ofLp y‖)) ^ 2 ≤
      (2 * ‖ψ - φ‖) ^ 2 := by
    calc
      (∑ y ∈ S, ‖(ψ - φ).ofLp y‖ * (‖ψ.ofLp y‖ + ‖φ.ofLp y‖)) ^ 2
        ≤ (∑ y ∈ S, ‖(ψ - φ).ofLp y‖ ^ 2) * (∑ y ∈ S, (‖ψ.ofLp y‖ + ‖φ.ofLp y‖) ^ 2) := hcs
      _ ≤ ‖ψ - φ‖ ^ 2 * 4 := mul_le_mul hleft hright (sum_nonneg fun _ _ => sq_nonneg _)
          (sq_nonneg _)
      _ = (2 * ‖ψ - φ‖) ^ 2 := by ring
  exact h1.trans ((sq_le_sq₀ hsum_nonneg (by positivity)).mp hsq_le)

/-- Every linear isometry of a finite-dimensional complex Euclidean space is a linear isometry
equivalence. -/
noncomputable def toIsometryEquiv {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  let hbij : Function.Bijective U.toLinearMap :=
    ⟨U.injective, LinearMap.injective_iff_surjective.mp U.injective⟩
  { LinearEquiv.ofBijective U.toLinearMap hbij with norm_map' := U.norm_map }

@[simp] theorem toIsometryEquiv_apply {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) :
    toIsometryEquiv U ψ = U ψ := by
  rfl

/-- Linearity of `Cslib.Quantum.run` with respect to vector subtraction. -/
theorem run_sub {N : ℕ} {W : Type*} [Fintype W] (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    (ψ φ : State N W) (x : Fin N → Bool) (t : ℕ) :
    run U (ψ - φ) x t = run U ψ x t - run U φ x t := by
  induction t with
  | zero => exact map_sub (U 0) ψ φ
  | succ t ih => simp only [run, ih, map_sub]

/-- `phaseOracle x` is an involution. -/
@[simp] theorem phaseOracle_phaseOracle {N : ℕ} {W : Type*} (x : Fin N → Bool) (ψ : State N W) :
    phaseOracle x (phaseOracle x ψ) = ψ := by
  ext ⟨i, b, w⟩
  simp only [phaseOracle_apply]
  cases b <;> cases x i <;> simp

/-- Reverse (uncompute) a `T`-query algorithm `U` on `State N W`: running `runRev U T` for `T`
queries inverts `ψ ↦ run U ψ x T`. -/
noncomputable def runRev {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (T : ℕ) :
    ℕ → State N W →ₗᵢ[ℂ] State N W := fun t =>
  if t ≤ T then (toIsometryEquiv (U (T - t))).symm.toLinearIsometry else LinearIsometry.id

/-- Exact inversion of `run U ψ x T` by `runRev U T`. -/
theorem run_runRev {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (T : ℕ) (ψ : State N W) (x : Fin N → Bool) :
    run (runRev U T) (run U ψ x T) x T = ψ := by
  have hstep : ∀ k ≤ T,
      run (runRev U T) (run U ψ x T) x k =
        (toIsometryEquiv (U (T - k))).symm (run U ψ x (T - k)) := by
    intro k hk
    induction k with
    | zero =>
      simp [run, runRev]
    | succ k ih =>
      have hk1 : k ≤ T := by omega
      have hsub : T - k = (T - (k + 1)) + 1 := by omega
      rw [run, ih hk1, runRev, ite_eq_left hk]
      simp only [LinearIsometryEquiv.coe_toLinearIsometry]
      conv_lhs => rw [hsub]
      rw [run, ← toIsometryEquiv_apply, LinearIsometryEquiv.symm_apply_apply,
        phaseOracle_phaseOracle]
  have hT := hstep T le_rfl
  rw [Nat.sub_self, run, ← toIsometryEquiv_apply, LinearIsometryEquiv.symm_apply_apply] at hT
  exact hT

/-! ### Sequential chaining, Householder state preparation, and phase kickback -/

/-- Sequential composition of a `T₁`-query algorithm `U₁` followed by `U₂` on the same state
space. -/
noncomputable def seqAlg {N : ℕ} {W : Type*} [Fintype W] (T₁ : ℕ)
    (U₁ U₂ : ℕ → State N W →ₗᵢ[ℂ] State N W) : ℕ → State N W →ₗᵢ[ℂ] State N W := fun t =>
  if t < T₁ then U₁ t
  else if t = T₁ then (U₂ 0).comp (U₁ T₁)
  else U₂ (t - T₁)

/-- Running `seqAlg T₁ U₁ U₂` for `T₁ + T₂` queries equals running `U₂` for `T₂` queries starting
from the state of `U₁` after `T₁` queries. -/
theorem run_seqAlg {N : ℕ} {W : Type*} [Fintype W] (T₁ T₂ : ℕ)
    (U₁ U₂ : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (x : Fin N → Bool) :
    run (seqAlg T₁ U₁ U₂) ψ₀ x (T₁ + T₂) = run U₂ (run U₁ ψ₀ x T₁) x T₂ := by
  have hmid : run (seqAlg T₁ U₁ U₂) ψ₀ x T₁ = U₂ 0 (run U₁ ψ₀ x T₁) := by
    cases T₁ with
    | zero => simp [run, seqAlg]
    | succ T₁ =>
      rw [run, run, run_congr (U' := U₁) (fun s hs => by simp [seqAlg, show s < T₁ + 1 by omega])]
      simp [seqAlg]
  rw [run_add (V := fun r => if r = 0 then LinearIsometry.id else U₂ r) (by simp)
    (fun r => by
      simp only [seqAlg, Nat.add_assoc, show ¬ T₁ + (r + 1) < T₁ by omega,
        show T₁ + (r + 1) ≠ T₁ by omega, ite_false, show r + 1 ≠ 0 by omega,
        Nat.add_sub_cancel_left])
    ψ₀ x T₂, hmid]
  simpa [run] using (run_add (U := U₂) (T := 0) (by simp) (fun _ => by simp)
    (run U₁ ψ₀ x T₁) x T₂).symm

/-- Householder reflection linear isometry mapping a unit vector `e` to any target unit vector `v`
in `EuclideanSpace ℂ ι`. -/
noncomputable def prepState {ι : Type*} [Fintype ι]
    (e v : EuclideanSpace ℂ ι) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  let c : ℂ := inner ℂ e v
  let α : ℂ := if c = 0 then 1 else -star c / (‖c‖ : ℂ)
  let u : EuclideanSpace ℂ ι := e - α • v
  have hα_norm : ‖α‖ = 1 := by
    dsimp only [α]
    split_ifs with hc
    · simp
    · rw [norm_div, norm_neg, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg c), div_self (norm_ne_zero_iff.mpr hc)]
  have hαc : α * c = -((‖c‖ : ℝ) : ℂ) := by
    dsimp only [α]
    split_ifs with hc
    · simp [hc]
    · have hne : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      rw [div_mul_eq_mul_div, neg_mul, Complex.star_def, Complex.conj_mul', sq, neg_div,
        mul_div_cancel_right₀ _ hne]
  have hu_sq : ‖u‖ ^ 2 = 2 + 2 * ‖c‖ := by
    have hinner : inner ℂ e (α • v) = -((‖c‖ : ℝ) : ℂ) := by
      rw [inner_smul_right]; exact hαc
    have hnorm := norm_sub_sq (𝕜 := ℂ) e (α • v)
    rw [RCLike.re_to_complex, he, norm_smul, hα_norm, hv, hinner, Complex.neg_re,
      Complex.ofReal_re] at hnorm
    change ‖e - α • v‖ ^ 2 = _
    linarith
  have hu_pos : 0 < ‖u‖ ^ 2 := by rw [hu_sq]; linarith [norm_nonneg c]
  have hH_norm (x : EuclideanSpace ℂ ι) :
      ‖x - (((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * inner ℂ u x) • u‖ = ‖x‖ := by
    set t : ℂ := ((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * inner ℂ u x
    have hsq : ‖x - t • u‖ ^ 2 = ‖x‖ ^ 2 := by
      have h := norm_sub_sq (𝕜 := ℂ) x (t • u)
      rw [RCLike.re_to_complex] at h
      have hre : (inner ℂ x (t • u)).re = (2 / ‖u‖ ^ 2) * ‖inner ℂ u x‖ ^ 2 := by
        rw [inner_smul_right]
        conv_lhs => rw [← inner_conj_symm x u]
        dsimp only [t]
        rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have ht : ‖t • u‖ ^ 2 = (4 / ‖u‖ ^ 2) * ‖inner ℂ u x‖ ^ 2 := by
        rw [norm_smul, mul_pow]
        dsimp only [t]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / ‖u‖ ^ 2),
          mul_pow, div_pow]
        field_simp [hu_pos.ne']
        ring
      rw [h, hre, ht]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  { toFun := fun x => star α • (x - (((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * inner ℂ u x) • u)
    map_add' := fun x y => by
      simp only [inner_add_right, mul_add, add_smul]
      module
    map_smul' := fun s x => by
      simp only [inner_smul_right, RingHom.id_apply]
      rw [show (((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * (s * inner ℂ u x)) • u =
        s • ((((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * inner ℂ u x) • u) by rw [smul_smul]; congr 1; ring]
      rw [← smul_sub, smul_comm]
    norm_map' := fun x => by
      change ‖star α • (x - (((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * inner ℂ u x) • u)‖ = ‖x‖
      rw [norm_smul, norm_star, hα_norm, one_mul, hH_norm x] }

/-- `prepState e v he hv` maps the unit vector `e` to `v`. -/
theorem prepState_apply_self {ι : Type*} [Fintype ι]
    (e v : EuclideanSpace ℂ ι) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) :
    prepState e v he hv e = v := by
  dsimp only [prepState]
  set c : ℂ := inner ℂ e v
  set α : ℂ := if c = 0 then 1 else -star c / (‖c‖ : ℂ)
  set u : EuclideanSpace ℂ ι := e - α • v
  have hα_norm : ‖α‖ = 1 := by
    dsimp only [α]
    split_ifs with hc
    · simp
    · rw [norm_div, norm_neg, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg c), div_self (norm_ne_zero_iff.mpr hc)]
  have hαc : α * c = -((‖c‖ : ℝ) : ℂ) := by
    dsimp only [α]
    split_ifs with hc
    · simp [hc]
    · have hne : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      rw [div_mul_eq_mul_div, neg_mul, Complex.star_def, Complex.conj_mul', sq, neg_div,
        mul_div_cancel_right₀ _ hne]
  have hu_sq : ‖u‖ ^ 2 = 2 + 2 * ‖c‖ := by
    have hinner : inner ℂ e (α • v) = -((‖c‖ : ℝ) : ℂ) := by
      rw [inner_smul_right]; exact hαc
    have h := norm_sub_sq (𝕜 := ℂ) e (α • v)
    rw [RCLike.re_to_complex, he, norm_smul, hα_norm, hv, hinner, Complex.neg_re,
      Complex.ofReal_re] at h
    linarith
  have hue : inner ℂ u e = ((1 + ‖c‖ : ℝ) : ℂ) := by
    rw [show u = e - α • v from rfl, inner_sub_left, inner_self_eq_norm_sq_to_K, he,
      inner_smul_left, ← inner_conj_symm v e]
    change (1 : ℂ) ^ 2 - star α * star c = _
    rw [← star_mul, mul_comm c α, hαc, star_neg, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have hcoeff : (((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * inner ℂ u e) = 1 := by
    rw [hue, ← Complex.ofReal_mul, hu_sq]
    have hpos : (0 : ℝ) < 2 + 2 * ‖c‖ := by linarith [norm_nonneg c]
    have h1 : (2 / (2 + 2 * ‖c‖)) * (1 + ‖c‖) = 1 := by field_simp [hpos.ne']
    rw [h1, Complex.ofReal_one]
  have hstar_mul : star α * α = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hα_norm]; simp
  change star α • (e - (((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * inner ℂ u e) • u) = v
  rw [hcoeff, one_smul]
  dsimp only [u]
  rw [sub_sub_cancel, smul_smul, hstar_mul, one_smul]

/-- Normalize any `T`-query algorithm starting from a unit state `ψ₀` to start from a chosen
fixed unit state `e`, with identical query count and identical final state. -/
noncomputable def rebaseAlg {N : ℕ} {W : Type*} [Fintype W]
    (e ψ₀ : State N W) (he : ‖e‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) : ℕ → State N W →ₗᵢ[ℂ] State N W := fun t =>
  if t = 0 then (U 0).comp (prepState e ψ₀ he hψ₀) else U t

theorem run_rebaseAlg {N : ℕ} {W : Type*} [Fintype W]
    (e ψ₀ : State N W) (he : ‖e‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (x : Fin N → Bool) (t : ℕ) :
    run (rebaseAlg e ψ₀ he hψ₀ U) e x t = run U ψ₀ x t := by
  induction t with
  | zero => simp [run, rebaseAlg, prepState_apply_self]
  | succ t ih => simp [run, rebaseAlg, ih]

/-- Diagonal phase-flip isometry multiplying basis states in `S` by `-1`. -/
noncomputable def phaseFlip {N : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (S : Finset (Fin N × Bool × W)) : State N W →ₗᵢ[ℂ] State N W where
  toFun ψ := WithLp.toLp 2 fun p => (if p ∈ S then -1 else 1) * ψ.ofLp p
  map_add' ψ φ := by ext p; simp [mul_add]
  map_smul' c ψ := by ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' ψ := by
    have h : ‖(WithLp.toLp 2 fun p => (if p ∈ S then (-1 : ℂ) else 1) * ψ.ofLp p :
        State N W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p _ => ?_
      rw [norm_mul]; split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Coherent phase-kickback algorithm: runs `V` for `T` queries, applies `phaseFlip S`, and
uncomputes `V` via `runRev V T` (`2 * T` queries total). -/
noncomputable def kickbackAlg {N : ℕ} {W : Type*} [Fintype W] [DecidableEq W] (T : ℕ)
    (V : ℕ → State N W →ₗᵢ[ℂ] State N W) (S : Finset (Fin N × Bool × W)) :
    ℕ → State N W →ₗᵢ[ℂ] State N W :=
  seqAlg T (fun t => if t = T then (phaseFlip S).comp (V T) else V t) (runRev V T)

/-- Idle compute-then-uncompute algorithm (`2 * T` queries) acting as the identity on all states. -/
noncomputable def idleAlg {N : ℕ} {W : Type*} [Fintype W] (T : ℕ)
    (V : ℕ → State N W →ₗᵢ[ℂ] State N W) : ℕ → State N W →ₗᵢ[ℂ] State N W :=
  seqAlg T V (runRev V T)

theorem run_idleAlg {N : ℕ} {W : Type*} [Fintype W] (T : ℕ)
    (V : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (x : Fin N → Bool) :
    run (idleAlg T V) ψ₀ x (T + T) = ψ₀ := by
  rw [idleAlg, run_seqAlg, run_runRev]

/-- Coherent phase kickback error bound: if `V` accepts with probability within `η` of
`bitVal ℝ b`, then `kickbackAlg T V S` approximates `(if b then -1 else 1) • ψ₀` within
`2 * √η` in `ℓ²`-norm. -/
theorem norm_run_kickbackAlg_sub_le {N : ℕ} {W : Type*} [Fintype W] [DecidableEq W] (T : ℕ)
    (V : ℕ → State N W →ₗᵢ[ℂ] State N W) (S : Finset (Fin N × Bool × W))
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (x : Fin N → Bool) (b : Bool) {η : ℝ} (hη : 0 ≤ η)
    (hacc : |measureProb (run V ψ₀ x T) S - bitVal ℝ b| ≤ η) :
    ‖run (kickbackAlg T V S) ψ₀ x (T + T) - (if b then (-1 : ℂ) else 1) • ψ₀‖ ≤
      2 * Real.sqrt η := by
  have hfirst : run (fun t => if t = T then (phaseFlip S).comp (V T) else V t) ψ₀ x T =
      phaseFlip S (run V ψ₀ x T) := by
    cases T with
    | zero => simp [run]
    | succ T =>
      rw [run, run, run_congr (U' := V) (fun s hs => by simp [show s ≠ T + 1 by omega])]
      simp
  rw [kickbackAlg, run_seqAlg, hfirst]
  set φ := run V ψ₀ x T
  have hφ_norm : ‖φ‖ = 1 := by rw [norm_run, hψ₀]
  have hback : (if b then (-1 : ℂ) else 1) • ψ₀ =
      run (runRev V T) ((if b then (-1 : ℂ) else 1) • φ) x T := by
    rw [run_smul, run_runRev]
  rw [hback, ← run_sub, norm_run]
  have hsq : ‖phaseFlip S φ - (if b then (-1 : ℂ) else 1) • φ‖ ^ 2 ≤ 4 * η := by
    rw [EuclideanSpace.norm_sq_eq]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, PiLp.sub_apply]
      have hterm (p : Fin N × Bool × W) :
          ‖(phaseFlip S φ).ofLp p - φ.ofLp p‖ ^ 2 = if p ∈ S then 4 * ‖φ.ofLp p‖ ^ 2 else 0 := by
        change ‖(if p ∈ S then (-1 : ℂ) else 1) * φ.ofLp p - φ.ofLp p‖ ^ 2 = _
        by_cases hp : p ∈ S
        · simp only [hp, ↓reduceIte]
          rw [show (-1 : ℂ) * φ.ofLp p - φ.ofLp p = (-2 : ℂ) * φ.ofLp p by ring, norm_mul,
            mul_pow]
          norm_num
        · simp [hp]
      simp_rw [hterm]
      rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter, ← mul_sum]
      have hm : measureProb φ S ≤ η := by
        simp only [bitVal_false, sub_zero, abs_of_nonneg (measureProb_nonneg φ S)] at hacc
        exact hacc
      change 4 * measureProb φ S ≤ 4 * η
      linarith
    · simp only [↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hterm (p : Fin N × Bool × W) :
          ‖(phaseFlip S φ).ofLp p - -1 * φ.ofLp p‖ ^ 2 =
            if p ∈ Sᶜ then 4 * ‖φ.ofLp p‖ ^ 2 else 0 := by
        change ‖(if p ∈ S then (-1 : ℂ) else 1) * φ.ofLp p - -1 * φ.ofLp p‖ ^ 2 = _
        by_cases hp : p ∈ S
        · simp [hp]
        · simp only [hp, ↓reduceIte, mem_compl, not_false_eq_true]
          rw [show (1 : ℂ) * φ.ofLp p - -1 * φ.ofLp p = (2 : ℂ) * φ.ofLp p by ring, norm_mul,
            mul_pow]
          norm_num
      simp_rw [hterm]
      rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter, ← mul_sum]
      change 4 * measureProb φ Sᶜ ≤ 4 * η
      rw [measureProb_compl, hφ_norm, one_pow]
      simp only [bitVal_true, abs_le] at hacc
      linarith
  have hsq2 : (2 * Real.sqrt η) ^ 2 = 4 * η := by
    rw [mul_pow, Real.sq_sqrt hη]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq2 ▸ hsq)

/-! ### Coherent oracle composition (`composeOracleAlg`) -/

/-- Tensor-product embedding `|ψ⟩ ↦ |φ₀⟩ ⊗ |ψ⟩` into `State N (W_sub × (Fin M × Bool × W_out))`. -/
noncomputable def tensorEmbed {N M : ℕ} {W_sub W_out : Type*}
    (φ₀ : State N W_sub) (ψ : State M W_out) :
    State N (W_sub × (Fin M × Bool × W_out)) :=
  WithLp.toLp 2 fun (i, c, w_s, g) => φ₀.ofLp (i, c, w_s) * ψ.ofLp g

@[simp] theorem slice_tensorEmbed {N M : ℕ} {W_sub W_out : Type*}
    (φ₀ : State N W_sub) (ψ : State M W_out) (g : Fin M × Bool × W_out) :
    slice g (tensorEmbed φ₀ ψ) = ψ.ofLp g • φ₀ := by
  ext ⟨i, c, w_s⟩
  simp [tensorEmbed, mul_comm]

theorem norm_tensorEmbed {N M : ℕ} {W_sub W_out : Type*} [Fintype W_sub] [Fintype W_out]
    {φ₀ : State N W_sub} (hφ₀ : ‖φ₀‖ = 1) (ψ : State M W_out) :
    ‖tensorEmbed φ₀ ψ‖ = ‖ψ‖ := by
  have hsq : ‖tensorEmbed φ₀ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_sum_slice, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun g _ => ?_
    rw [slice_tensorEmbed, norm_smul, hφ₀, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lift an outer isometry `U : State M W_out →ₗᵢ[ℂ] State M W_out` to act on the `G` register
of `State N (W_sub × (Fin M × Bool × W_out))` while leaving `Fin N × Bool × W_sub` fixed. -/
noncomputable def liftOuter {N M : ℕ} {W_sub W_out : Type*} [Fintype W_sub] [Fintype W_out]
    (U : State M W_out →ₗᵢ[ℂ] State M W_out) :
    State N (W_sub × (Fin M × Bool × W_out)) →ₗᵢ[ℂ]
      State N (W_sub × (Fin M × Bool × W_out)) where
  toFun Ψ := WithLp.toLp 2 fun (i, c, w_s, g) =>
    (U (WithLp.toLp 2 fun g' => Ψ.ofLp (i, c, w_s, g'))).ofLp g
  map_add' Ψ Φ := by
    ext ⟨i, c, w_s, g⟩
    change (U ((WithLp.toLp 2 fun g' => Ψ.ofLp (i, c, w_s, g')) +
        (WithLp.toLp 2 fun g' => Φ.ofLp (i, c, w_s, g')))).ofLp g = _
    rw [map_add]; rfl
  map_smul' a Ψ := by
    ext ⟨i, c, w_s, g⟩
    change (U (a • (WithLp.toLp 2 fun g' => Ψ.ofLp (i, c, w_s, g')))).ofLp g = _
    rw [map_smul]; rfl
  norm_map' Ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, c, w_s, g) =>
        (U (WithLp.toLp 2 fun g' => Ψ.ofLp (i, c, w_s, g'))).ofLp g :
          State N (W_sub × (Fin M × Bool × W_out)))‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => sum_congr rfl fun w_s _ => ?_
      have hU := congrArg (· ^ 2) (U.norm_map (WithLp.toLp 2 fun g' => Ψ.ofLp (i, c, w_s, g')))
      simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using hU
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem liftOuter_tensorEmbed {N M : ℕ} {W_sub W_out : Type*} [Fintype W_sub] [Fintype W_out]
    (U : State M W_out →ₗᵢ[ℂ] State M W_out) (φ₀ : State N W_sub) (ψ : State M W_out) :
    liftOuter U (tensorEmbed φ₀ ψ) = tensorEmbed φ₀ (U ψ) := by
  ext ⟨i, c, w_s, g⟩
  have hvec : (WithLp.toLp 2 fun g' => (tensorEmbed φ₀ ψ).ofLp (i, c, w_s, g') :
      State M W_out) = φ₀.ofLp (i, c, w_s) • ψ := by
    ext g'; simp [tensorEmbed]
  change (U (WithLp.toLp 2 fun g' => (tensorEmbed φ₀ ψ).ofLp (i, c, w_s, g'))).ofLp g = _
  rw [hvec, map_smul]
  rfl

theorem measureProb_tensorEmbed {N M : ℕ} {W_sub W_out : Type*} [Fintype W_sub] [Fintype W_out]
    [DecidableEq W_out] {φ₀ : State N W_sub} (hφ₀ : ‖φ₀‖ = 1)
    (ψ : State M W_out) (S_out : Finset (Fin M × Bool × W_out)) :
    measureProb (tensorEmbed φ₀ ψ) (univ.filter fun (_, _, _, g) => g ∈ S_out) =
      measureProb ψ S_out := by
  classical
  rw [measureProb_eq_sum_slice, measureProb]
  conv_rhs => rw [← univ_inter S_out, ← sum_ite_mem]
  refine sum_congr rfl fun g _ => ?_
  rw [measureProb, sum_filter]
  by_cases hg : g ∈ S_out
  · simp only [mem_filter, mem_univ, true_and, hg, ↓reduceIte]
    change measureProb (slice g (tensorEmbed φ₀ ψ)) univ = ‖ψ.ofLp g‖ ^ 2
    rw [slice_tensorEmbed, measureProb_smul, measureProb_univ, hφ₀, one_pow, mul_one]
  · simp [hg]

/-- One simulated outer oracle call (`2 * T_sub` queries to `x`) controlled on the outer query
index `j` and control bit `b`. -/
noncomputable def simOracleAlg {N M : ℕ} {W_sub W_out : Type*} [Fintype W_sub] [Fintype W_out]
    [DecidableEq W_sub] (T_sub : ℕ)
    (V : Fin M → ℕ → State N W_sub →ₗᵢ[ℂ] State N W_sub)
    (S_sub : Fin M → Finset (Fin N × Bool × W_sub)) :
    ℕ → State N (W_sub × (Fin M × Bool × W_out)) →ₗᵢ[ℂ]
      State N (W_sub × (Fin M × Bool × W_out)) := fun t =>
  controlled fun g =>
    if g.2.1 then kickbackAlg T_sub (V g.1) (S_sub g.1) t
    else idleAlg T_sub (V g.1) t

/-- Distance between one simulated outer oracle call and the ideal `phaseOracle y` on
`tensorEmbed φ₀ ψ`. -/
theorem norm_run_simOracleAlg_sub_le {N M : ℕ} {W_sub W_out : Type*} [Fintype W_sub]
    [Fintype W_out] [DecidableEq W_sub] (T_sub : ℕ)
    (V : Fin M → ℕ → State N W_sub →ₗᵢ[ℂ] State N W_sub)
    (S_sub : Fin M → Finset (Fin N × Bool × W_sub))
    {φ₀ : State N W_sub} (hφ₀ : ‖φ₀‖ = 1) (ψ : State M W_out)
    (x : Fin N → Bool) (y : Fin M → Bool) {η : ℝ} (hη : 0 ≤ η)
    (hsub : ∀ j, |measureProb (run (V j) φ₀ x T_sub) (S_sub j) - bitVal ℝ (y j)| ≤ η) :
    ‖run (simOracleAlg (W_out := W_out) T_sub V S_sub) (tensorEmbed φ₀ ψ) x (T_sub + T_sub) -
      tensorEmbed φ₀ (phaseOracle y ψ)‖ ≤ 2 * Real.sqrt η * ‖ψ‖ := by
  have hsq : ‖run (simOracleAlg (W_out := W_out) T_sub V S_sub) (tensorEmbed φ₀ ψ) x
      (T_sub + T_sub) - tensorEmbed φ₀ (phaseOracle y ψ)‖ ^ 2 ≤
      (2 * Real.sqrt η * ‖ψ‖) ^ 2 := by
    rw [norm_sq_eq_sum_slice, mul_pow, EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have hslice : slice g (run (simOracleAlg (W_out := W_out) T_sub V S_sub) (tensorEmbed φ₀ ψ) x
          (T_sub + T_sub) - tensorEmbed φ₀ (phaseOracle y ψ)) =
        ψ.ofLp g • (run (if g.2.1 then kickbackAlg T_sub (V g.1) (S_sub g.1)
            else idleAlg T_sub (V g.1)) φ₀ x (T_sub + T_sub) -
          (if g.2.1 && y g.1 then (-1 : ℂ) else 1) • φ₀) := by
      ext ⟨i, c, w_s⟩
      have h1 : slice g (run (simOracleAlg (W_out := W_out) T_sub V S_sub) (tensorEmbed φ₀ ψ) x
            (T_sub + T_sub)) =
          run (fun t => if g.2.1 then kickbackAlg T_sub (V g.1) (S_sub g.1) t
            else idleAlg T_sub (V g.1) t) (slice g (tensorEmbed φ₀ ψ)) x (T_sub + T_sub) :=
        slice_run (fun (g' : Fin M × Bool × W_out) t =>
          if g'.2.1 then kickbackAlg T_sub (V g'.1) (S_sub g'.1) t
          else idleAlg T_sub (V g'.1) t) (tensorEmbed φ₀ ψ) x g (T_sub + T_sub)
      have h1' := congrArg (fun ξ => ξ.ofLp (i, c, w_s)) h1
      simp only [PiLp.sub_apply, slice_apply] at h1' ⊢
      rw [h1', slice_tensorEmbed, run_smul]
      have hif : (fun t => if g.2.1 = true then kickbackAlg T_sub (V g.1) (S_sub g.1) t
            else idleAlg T_sub (V g.1) t) =
          (if g.2.1 = true then kickbackAlg T_sub (V g.1) (S_sub g.1)
            else idleAlg T_sub (V g.1)) := by
        cases g.2.1 <;> rfl
      rw [hif]
      simp only [tensorEmbed, phaseOracle_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      ring
    rw [hslice, norm_smul, mul_pow, mul_comm (‖ψ.ofLp g‖ ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rcases hg : g.2.1 with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, one_smul, run_idleAlg, sub_self,
        norm_zero, zero_pow two_ne_zero]
      positivity
    · simp only [↓reduceIte, Bool.true_and]
      have hkb := norm_run_kickbackAlg_sub_le T_sub (V g.1) (S_sub g.1) hφ₀ x (y g.1) hη (hsub g.1)
      exact pow_le_pow_left₀ (norm_nonneg _) hkb 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Recursively build the composed `(2 * T_sub * k)`-query algorithm substituting subroutines
`(V, S_sub)` for the first `k` oracle calls of `U_out`. -/
noncomputable def composeOracleAlg {N M : ℕ} {W_sub W_out : Type*} [Fintype W_sub] [Fintype W_out]
    [DecidableEq W_sub] (T_sub : ℕ)
    (U_out : ℕ → State M W_out →ₗᵢ[ℂ] State M W_out)
    (V : Fin M → ℕ → State N W_sub →ₗᵢ[ℂ] State N W_sub)
    (S_sub : Fin M → Finset (Fin N × Bool × W_sub)) :
    ℕ → (ℕ → State N (W_sub × (Fin M × Bool × W_out)) →ₗᵢ[ℂ]
      State N (W_sub × (Fin M × Bool × W_out)))
  | 0 => fun _ => liftOuter (U_out 0)
  | k + 1 =>
    let prev := composeOracleAlg T_sub U_out V S_sub k
    let step : ℕ → State N (W_sub × (Fin M × Bool × W_out)) →ₗᵢ[ℂ]
        State N (W_sub × (Fin M × Bool × W_out)) := fun t =>
      if t = T_sub + T_sub then
        (liftOuter (U_out (k + 1))).comp (simOracleAlg T_sub V S_sub (T_sub + T_sub))
      else simOracleAlg T_sub V S_sub t
    seqAlg (k * (T_sub + T_sub)) prev step

/-- **Coherent Oracle Composition**: substituting `T_sub`-query `η`-error subroutines
`(V j, S_sub j)` starting from a common unit state `φ₀` into a `T_out`-query outer algorithm
`(U_out, ψ_out, S_out)` uses `T_out * (T_sub + T_sub)` queries and shifts the acceptance
probability by at most `4 * T_out * √η`. -/
theorem composeOracle_spec {N M : ℕ} {W_sub W_out : Type*} [Fintype W_sub] [Fintype W_out]
    [DecidableEq W_sub] [DecidableEq W_out] (T_sub T_out : ℕ)
    (U_out : ℕ → State M W_out →ₗᵢ[ℂ] State M W_out) {ψ_out : State M W_out}
    (hψ_out : ‖ψ_out‖ = 1) (S_out : Finset (Fin M × Bool × W_out))
    (V : Fin M → ℕ → State N W_sub →ₗᵢ[ℂ] State N W_sub)
    (S_sub : Fin M → Finset (Fin N × Bool × W_sub))
    {φ₀ : State N W_sub} (hφ₀ : ‖φ₀‖ = 1)
    (x : Fin N → Bool) (y : Fin M → Bool) {η : ℝ} (hη : 0 ≤ η)
    (hsub : ∀ j, |measureProb (run (V j) φ₀ x T_sub) (S_sub j) - bitVal ℝ (y j)| ≤ η) :
    |measureProb
        (run (composeOracleAlg T_sub U_out V S_sub T_out) (tensorEmbed φ₀ ψ_out) x
          (T_out * (T_sub + T_sub)))
        (univ.filter fun (_, _, _, g) => g ∈ S_out) -
      measureProb (run U_out ψ_out y T_out) S_out| ≤
      4 * (T_out : ℝ) * Real.sqrt η := by
  have hdist : ∀ k : ℕ,
      ‖run (composeOracleAlg T_sub U_out V S_sub k) (tensorEmbed φ₀ ψ_out) x
          (k * (T_sub + T_sub)) -
        tensorEmbed φ₀ (run U_out ψ_out y k)‖ ≤
        2 * (k : ℝ) * Real.sqrt η := by
    intro k
    induction k with
    | zero =>
      simp only [zero_mul, run, composeOracleAlg, liftOuter_tensorEmbed, sub_self, norm_zero,
        Nat.cast_zero, mul_zero, zero_mul, le_refl]
    | succ k ih =>
      rw [Nat.succ_mul, composeOracleAlg, run_seqAlg]
      set Ψ_k := run (composeOracleAlg T_sub U_out V S_sub k) (tensorEmbed φ₀ ψ_out) x
        (k * (T_sub + T_sub))
      set ψ_k := run U_out ψ_out y k
      have hstep_run (Φ : State N (W_sub × (Fin M × Bool × W_out))) :
          run (fun t => if t = T_sub + T_sub then
              (liftOuter (U_out (k + 1))).comp (simOracleAlg T_sub V S_sub (T_sub + T_sub))
            else simOracleAlg T_sub V S_sub t) Φ x (T_sub + T_sub) =
          liftOuter (U_out (k + 1)) (run (simOracleAlg T_sub V S_sub) Φ x (T_sub + T_sub)) := by
        cases hT : T_sub + T_sub with
        | zero => simp [run]
        | succ m =>
          rw [run, run, run_congr (U' := simOracleAlg T_sub V S_sub)
            (fun s hs => by simp [show s ≠ m + 1 by omega])]
          simp
      rw [hstep_run, run, ← liftOuter_tensorEmbed, ← map_sub, LinearIsometry.norm_map]
      have hψk_norm : ‖ψ_k‖ = 1 := by rw [norm_run, hψ_out]
      calc
        ‖run (simOracleAlg T_sub V S_sub) Ψ_k x (T_sub + T_sub) -
            tensorEmbed φ₀ (phaseOracle y ψ_k)‖
          ≤ ‖run (simOracleAlg T_sub V S_sub) Ψ_k x (T_sub + T_sub) -
              run (simOracleAlg T_sub V S_sub) (tensorEmbed φ₀ ψ_k) x (T_sub + T_sub)‖ +
            ‖run (simOracleAlg T_sub V S_sub) (tensorEmbed φ₀ ψ_k) x (T_sub + T_sub) -
              tensorEmbed φ₀ (phaseOracle y ψ_k)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖Ψ_k - tensorEmbed φ₀ ψ_k‖ +
            ‖run (simOracleAlg T_sub V S_sub) (tensorEmbed φ₀ ψ_k) x (T_sub + T_sub) -
              tensorEmbed φ₀ (phaseOracle y ψ_k)‖ := by
            rw [← run_sub, norm_run]
        _ ≤ 2 * (k : ℝ) * Real.sqrt η + 2 * Real.sqrt η * ‖ψ_k‖ :=
            add_le_add ih (norm_run_simOracleAlg_sub_le T_sub V S_sub hφ₀ ψ_k x y hη hsub)
        _ = 2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt η := by
            rw [hψk_norm, mul_one]; push_cast; ring
  have hnorm1 : ‖run (composeOracleAlg T_sub U_out V S_sub T_out) (tensorEmbed φ₀ ψ_out) x
      (T_out * (T_sub + T_sub))‖ ≤ 1 := by
    rw [norm_run, norm_tensorEmbed hφ₀, hψ_out]
  have hnorm2 : ‖tensorEmbed φ₀ (run U_out ψ_out y T_out)‖ ≤ 1 := by
    rw [norm_tensorEmbed hφ₀, norm_run, hψ_out]
  rw [← measureProb_tensorEmbed hφ₀ (run U_out ψ_out y T_out) S_out]
  exact (abs_measureProb_sub_le_two_mul_norm hnorm1 hnorm2 _).trans
    (by linarith [hdist T_out])

/-! ### Classical-register sequential composition (`pairCtrlAlg`) -/

/-- Embed `State N W₁` into the left summand of `State N (W₁ ⊕ W₂)`. -/
noncomputable def embedLeft {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] :
    State N W₁ →ₗᵢ[ℂ] State N (W₁ ⊕ W₂) where
  toFun ψ := WithLp.toLp 2 fun (i, b, w) => match w with
    | Sum.inl w₁ => ψ.ofLp (i, b, w₁)
    | Sum.inr _ => 0
  map_add' ψ φ := by ext ⟨i, b, w⟩; cases w <;> simp
  map_smul' c ψ := by ext ⟨i, b, w⟩; cases w <;> simp
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, b, w) => match w with
        | Sum.inl w₁ => ψ.ofLp (i, b, w₁)
        | Sum.inr _ => 0 : State N (W₁ ⊕ W₂))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_sum_type,
        norm_zero, zero_pow two_ne_zero, sum_const_zero, add_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Embed `State N W₂` into the right summand of `State N (W₁ ⊕ W₂)`. -/
noncomputable def embedRight {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] :
    State N W₂ →ₗᵢ[ℂ] State N (W₁ ⊕ W₂) where
  toFun ψ := WithLp.toLp 2 fun (i, b, w) => match w with
    | Sum.inl _ => 0
    | Sum.inr w₂ => ψ.ofLp (i, b, w₂)
  map_add' ψ φ := by ext ⟨i, b, w⟩; cases w <;> simp
  map_smul' c ψ := by ext ⟨i, b, w⟩; cases w <;> simp
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, b, w) => match w with
        | Sum.inl _ => 0
        | Sum.inr w₂ => ψ.ofLp (i, b, w₂) : State N (W₁ ⊕ W₂))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_sum_type,
        norm_zero, zero_pow two_ne_zero, sum_const_zero, zero_add]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lift an isometry on `State N W₁` to act on the `Sum.inl` summand of `State N (W₁ ⊕ W₂)`. -/
noncomputable def liftLeft {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (U : State N W₁ →ₗᵢ[ℂ] State N W₁) : State N (W₁ ⊕ W₂) →ₗᵢ[ℂ] State N (W₁ ⊕ W₂) where
  toFun ψ := WithLp.toLp 2 fun (i, b, w) => match w with
    | Sum.inl w₁ => (U (WithLp.toLp 2 fun (i', b', w') => ψ.ofLp (i', b', Sum.inl w'))).ofLp
        (i, b, w₁)
    | Sum.inr w₂ => ψ.ofLp (i, b, Sum.inr w₂)
  map_add' ψ φ := by
    ext ⟨i, b, w⟩
    cases w with
    | inl w₁ =>
      change (U ((WithLp.toLp 2 fun (i', b', w') => ψ.ofLp (i', b', Sum.inl w')) +
          (WithLp.toLp 2 fun (i', b', w') => φ.ofLp (i', b', Sum.inl w')))).ofLp (i, b, w₁) = _
      rw [map_add]; rfl
    | inr w₂ => rfl
  map_smul' c ψ := by
    ext ⟨i, b, w⟩
    cases w with
    | inl w₁ =>
      change (U (c • (WithLp.toLp 2 fun (i', b', w') => ψ.ofLp (i', b', Sum.inl w')))).ofLp
          (i, b, w₁) = _
      rw [map_smul]; rfl
    | inr w₂ => rfl
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, b, w) => match w with
        | Sum.inl w₁ => (U (WithLp.toLp 2 fun (i', b', w') => ψ.ofLp (i', b', Sum.inl w'))).ofLp
            (i, b, w₁)
        | Sum.inr w₂ => ψ.ofLp (i, b, Sum.inr w₂) : State N (W₁ ⊕ W₂))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_sum_type,
        sum_add_distrib]
      congr 1
      have hU := congrArg (· ^ 2)
        (U.norm_map (WithLp.toLp 2 fun (i', b', w') => ψ.ofLp (i', b', Sum.inl w')))
      simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using hU
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lift an isometry on `State N W₂` to act on the `Sum.inr` summand of `State N (W₁ ⊕ W₂)`. -/
noncomputable def liftRight {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (U : State N W₂ →ₗᵢ[ℂ] State N W₂) : State N (W₁ ⊕ W₂) →ₗᵢ[ℂ] State N (W₁ ⊕ W₂) where
  toFun ψ := WithLp.toLp 2 fun (i, b, w) => match w with
    | Sum.inl w₁ => ψ.ofLp (i, b, Sum.inl w₁)
    | Sum.inr w₂ => (U (WithLp.toLp 2 fun (i', b', w') => ψ.ofLp (i', b', Sum.inr w'))).ofLp
        (i, b, w₂)
  map_add' ψ φ := by
    ext ⟨i, b, w⟩
    cases w with
    | inl w₁ => rfl
    | inr w₂ =>
      change (U ((WithLp.toLp 2 fun (i', b', w') => ψ.ofLp (i', b', Sum.inr w')) +
          (WithLp.toLp 2 fun (i', b', w') => φ.ofLp (i', b', Sum.inr w')))).ofLp (i, b, w₂) = _
      rw [map_add]; rfl
  map_smul' c ψ := by
    ext ⟨i, b, w⟩
    cases w with
    | inl w₁ => rfl
    | inr w₂ =>
      change (U (c • (WithLp.toLp 2 fun (i', b', w') => ψ.ofLp (i', b', Sum.inr w')))).ofLp
          (i, b, w₂) = _
      rw [map_smul]; rfl
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, b, w) => match w with
        | Sum.inl w₁ => ψ.ofLp (i, b, Sum.inl w₁)
        | Sum.inr w₂ => (U (WithLp.toLp 2 fun (i', b', w') => ψ.ofLp (i', b', Sum.inr w'))).ofLp
            (i, b, w₂) : State N (W₁ ⊕ W₂))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_sum_type,
        sum_add_distrib]
      congr 1
      have hU := congrArg (· ^ 2)
        (U.norm_map (WithLp.toLp 2 fun (i', b', w') => ψ.ofLp (i', b', Sum.inr w')))
      simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using hU
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem run_liftLeft {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (U : ℕ → State N W₁ →ₗᵢ[ℂ] State N W₁) (ψ : State N W₁) (x : Fin N → Bool) (t : ℕ) :
    run (fun s => liftLeft (W₂ := W₂) (U s)) (embedLeft ψ) x t = embedLeft (run U ψ x t) := by
  induction t with
  | zero => ext ⟨i, b, w⟩; cases w <;> rfl
  | succ t ih =>
    rw [run, run, ih]
    have hpo : phaseOracle x (embedLeft (W₂ := W₂) (run U ψ x t)) =
        embedLeft (phaseOracle x (run U ψ x t)) := by
      ext ⟨i, b, w⟩; cases w <;> simp [embedLeft]
    rw [hpo]
    ext ⟨i, b, w⟩; cases w <;> rfl

private theorem run_liftRight {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (U : ℕ → State N W₂ →ₗᵢ[ℂ] State N W₂) (ψ : State N W₂) (x : Fin N → Bool) (t : ℕ) :
    run (fun s => liftRight (W₁ := W₁) (U s)) (embedRight ψ) x t = embedRight (run U ψ x t) := by
  induction t with
  | zero => ext ⟨i, b, w⟩; cases w <;> rfl
  | succ t ih =>
    rw [run, run, ih]
    have hpo : phaseOracle x (embedRight (W₁ := W₁) (run U ψ x t)) =
        embedRight (phaseOracle x (run U ψ x t)) := by
      ext ⟨i, b, w⟩; cases w <;> simp [embedRight]
    rw [hpo]
    ext ⟨i, b, w⟩; cases w <;> rfl

/-- Initial state for `pairCtrlAlg`: `|ψ₁⟩` in the active `Sum.inl` register and `|ψ₂⟩` waiting in
the `QueryBasis` workspace register (`Sum.inr`). -/
noncomputable def pairCtrlInit {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (ψ₁ : State N W₁) (ψ₂ : State N W₂) :
    State N ((W₁ ⊕ W₂) × QueryBasis N (W₁ ⊕ W₂)) :=
  WithLp.toLp 2 fun (i, b, w, q) =>
    (embedLeft (W₂ := W₂) ψ₁).ofLp (i, b, w) *
      (embedRight (W₁ := W₁) ψ₂).ofLp (QueryBasis.equiv q)

theorem norm_pairCtrlInit {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {ψ₁ : State N W₁} {ψ₂ : State N W₂} (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1) :
    ‖pairCtrlInit ψ₁ ψ₂‖ = 1 := by
  have hsq : ‖pairCtrlInit ψ₁ ψ₂‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_slice]
    have hslice (q : QueryBasis N (W₁ ⊕ W₂)) :
        slice q (pairCtrlInit ψ₁ ψ₂) =
          (embedRight (W₁ := W₁) ψ₂).ofLp (QueryBasis.equiv q) • embedLeft (W₂ := W₂) ψ₁ := by
      ext ⟨i, b, w⟩; simp [pairCtrlInit, mul_comm]
    simp only [hslice, norm_smul, LinearIsometry.norm_map, h₁, mul_one]
    rw [Fintype.sum_equiv QueryBasis.equiv _
      (fun p => ‖(embedRight (W₁ := W₁) ψ₂).ofLp p‖ ^ 2) (fun _ => rfl),
      ← EuclideanSpace.norm_sq_eq, LinearIsometry.norm_map, h₂, one_pow]
  nlinarith [norm_nonneg (pairCtrlInit ψ₁ ψ₂)]

/-- Sequential classical-register composition: run `U₁` for `T₁` queries, swap its output basis
state `q₁ : QueryBasis N W₁` into the classical control register, and run `U₂ q₁` for `T₂`
queries. -/
noncomputable def pairCtrlAlg {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] (T₁ : ℕ)
    (U₁ : ℕ → State N W₁ →ₗᵢ[ℂ] State N W₁)
    (U₂ : QueryBasis N W₁ → ℕ → State N W₂ →ₗᵢ[ℂ] State N W₂) :
    ℕ → State N ((W₁ ⊕ W₂) × QueryBasis N (W₁ ⊕ W₂)) →ₗᵢ[ℂ]
      State N ((W₁ ⊕ W₂) × QueryBasis N (W₁ ⊕ W₂)) := fun t =>
  if t < T₁ then controlled fun _ => liftLeft (U₁ t)
  else if t = T₁ then
    (controlled fun q => match q.work with
      | Sum.inl w₁ => liftRight (U₂ ⟨q.index, q.ctrl, w₁⟩ 0)
      | Sum.inr _ => LinearIsometry.id).comp
      ((permute swapCopy).toLinearIsometry.comp (controlled fun _ => liftLeft (U₁ T₁)))
  else
    controlled fun q => match q.work with
      | Sum.inl w₁ => liftRight (U₂ ⟨q.index, q.ctrl, w₁⟩ (t - T₁))
      | Sum.inr _ => LinearIsometry.id

/-- Exact amplitudes of `pairCtrlAlg` after `T₁ + T₂` queries. -/
theorem run_pairCtrlAlg {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] (T₁ T₂ : ℕ)
    (U₁ : ℕ → State N W₁ →ₗᵢ[ℂ] State N W₁)
    (U₂ : QueryBasis N W₁ → ℕ → State N W₂ →ₗᵢ[ℂ] State N W₂)
    (ψ₁ : State N W₁) (ψ₂ : State N W₂) (x : Fin N → Bool)
    (i : Fin N) (b : Bool) (w : W₁ ⊕ W₂) (q : QueryBasis N (W₁ ⊕ W₂)) :
    (run (pairCtrlAlg T₁ U₁ U₂) (pairCtrlInit ψ₁ ψ₂) x (T₁ + T₂)).ofLp (i, b, w, q) =
      match w, q.work with
      | Sum.inr w₂, Sum.inl w₁ =>
        (run (U₂ ⟨q.index, q.ctrl, w₁⟩) ψ₂ x T₂).ofLp (i, b, w₂) *
          (run U₁ ψ₁ x T₁).ofLp (q.index, q.ctrl, w₁)
      | _, _ => 0 := by
  set F₁ := run U₁ ψ₁ x T₁
  have hslice_init (g : QueryBasis N (W₁ ⊕ W₂)) :
      slice g (pairCtrlInit ψ₁ ψ₂) =
        (embedRight (W₁ := W₁) ψ₂).ofLp (QueryBasis.equiv g) • embedLeft (W₂ := W₂) ψ₁ := by
    ext ⟨i', b', w'⟩; simp [pairCtrlInit, mul_comm]
  have hfirst (g : QueryBasis N (W₁ ⊕ W₂)) :
      slice g (run (fun s => controlled fun _ : QueryBasis N (W₁ ⊕ W₂) => liftLeft (U₁ s))
        (pairCtrlInit ψ₁ ψ₂) x T₁) =
        (embedRight (W₁ := W₁) ψ₂).ofLp (QueryBasis.equiv g) • embedLeft (W₂ := W₂) F₁ := by
    rw [slice_run (fun _ s => liftLeft (U₁ s)), hslice_init, run_smul, run_liftLeft]
  have hswap : run (pairCtrlAlg T₁ U₁ U₂) (pairCtrlInit ψ₁ ψ₂) x T₁ =
      (controlled fun g => match g.work with
        | Sum.inl w₁ => liftRight (U₂ ⟨g.index, g.ctrl, w₁⟩ 0)
        | Sum.inr _ => LinearIsometry.id)
      (permute swapCopy (run (fun s => controlled fun _ : QueryBasis N (W₁ ⊕ W₂) =>
        liftLeft (U₁ s)) (pairCtrlInit ψ₁ ψ₂) x T₁)) := by
    cases T₁ with
    | zero => simp [run, pairCtrlAlg]
    | succ T₁ =>
      rw [run, run, run_congr (U' := fun s => controlled fun _ => liftLeft (U₁ s))
        (fun s _ => by simp [pairCtrlAlg, show s < T₁ + 1 by omega])]
      simp [pairCtrlAlg]
  have hmid (g : QueryBasis N (W₁ ⊕ W₂)) :
      slice g (run (pairCtrlAlg T₁ U₁ U₂) (pairCtrlInit ψ₁ ψ₂) x T₁) =
        match g.work with
        | Sum.inl w₁ => F₁.ofLp (g.index, g.ctrl, w₁) •
            liftRight (W₁ := W₁) (U₂ ⟨g.index, g.ctrl, w₁⟩ 0) (embedRight ψ₂)
        | Sum.inr _ => 0 := by
    rw [hswap, slice_controlled]
    have hperm : slice g (permute swapCopy (run (fun s => controlled fun _ => liftLeft (U₁ s))
        (pairCtrlInit ψ₁ ψ₂) x T₁)) =
        (embedLeft (W₂ := W₂) F₁).ofLp (QueryBasis.equiv g) • embedRight (W₁ := W₁) ψ₂ := by
      ext ⟨i', b', w'⟩
      simpa only [slice_apply, PiLp.smul_apply, smul_eq_mul, permute_apply,
        show swapCopy.symm (i', b', w', g) = (g.index, g.ctrl, g.work, ⟨i', b', w'⟩) from rfl,
        QueryBasis.equiv_apply, mul_comm] using
        congrArg (fun φ => φ.ofLp (g.index, g.ctrl, g.work)) (hfirst ⟨i', b', w'⟩)
    rw [hperm]
    rcases g with ⟨gi, gb, gw⟩
    cases gw with
    | inl w₁ =>
      change liftRight (W₁ := W₁) (U₂ ⟨gi, gb, w₁⟩ 0)
        ((embedLeft (W₂ := W₂) F₁).ofLp (gi, gb, Sum.inl w₁) • embedRight (W₁ := W₁) ψ₂) = _
      rw [map_smul]; rfl
    | inr w₂ =>
      change (LinearIsometry.id : State N (W₁ ⊕ W₂) →ₗᵢ[ℂ] State N (W₁ ⊕ W₂))
        ((embedLeft (W₂ := W₂) F₁).ofLp (gi, gb, Sum.inr w₂) • embedRight (W₁ := W₁) ψ₂) = 0
      simp [embedLeft]
  have hsecond : run (pairCtrlAlg T₁ U₁ U₂) (pairCtrlInit ψ₁ ψ₂) x (T₁ + T₂) =
      run (fun r => controlled fun g : QueryBasis N (W₁ ⊕ W₂) =>
        if r = 0 then LinearIsometry.id
        else match g.work with
          | Sum.inl w₁ => liftRight (U₂ ⟨g.index, g.ctrl, w₁⟩ r)
          | Sum.inr _ => LinearIsometry.id)
        (run (pairCtrlAlg T₁ U₁ U₂) (pairCtrlInit ψ₁ ψ₂) x T₁) x T₂ :=
    run_add (by simp) (fun r => by
      simp only [pairCtrlAlg, Nat.add_assoc, show ¬ T₁ + (r + 1) < T₁ by omega,
        show T₁ + (r + 1) ≠ T₁ by omega, ite_false, show r + 1 ≠ 0 by omega,
        Nat.add_sub_cancel_left]) _ _ _
  have hstep := congrArg (fun φ => φ.ofLp (i, b, w))
    (slice_run (fun (g : QueryBasis N (W₁ ⊕ W₂)) r =>
      if r = 0 then LinearIsometry.id
      else match g.work with
        | Sum.inl w₁ => liftRight (U₂ ⟨g.index, g.ctrl, w₁⟩ r)
        | Sum.inr _ => LinearIsometry.id)
      (run (pairCtrlAlg T₁ U₁ U₂) (pairCtrlInit ψ₁ ψ₂) x T₁) x q T₂)
  rw [hsecond, ← slice_apply q, hstep, hmid q]
  cases hq : q.work with
  | inl w₁ =>
    rw [run_smul]
    have hU : run (fun r => if r = 0 then LinearIsometry.id else
          liftRight (W₁ := W₁) (U₂ ⟨q.index, q.ctrl, w₁⟩ r))
        (liftRight (W₁ := W₁) (U₂ ⟨q.index, q.ctrl, w₁⟩ 0) (embedRight ψ₂)) x T₂ =
        embedRight (run (U₂ ⟨q.index, q.ctrl, w₁⟩) ψ₂ x T₂) := by
      rw [← run_liftRight]
      simpa [run] using (run_add (U := fun r => liftRight (W₁ := W₁)
        (U₂ ⟨q.index, q.ctrl, w₁⟩ r)) (T := 0) (by simp) (fun _ => by simp)
        (embedRight ψ₂) x T₂).symm
    have heq : run (fun r => if r = 0 then LinearIsometry.id else
          match (Sum.inl w₁ : W₁ ⊕ W₂) with
          | Sum.inl w₁ => liftRight (W₁ := W₁) (U₂ ⟨q.index, q.ctrl, w₁⟩ r)
          | Sum.inr _ => LinearIsometry.id)
        (liftRight (W₁ := W₁) (U₂ ⟨q.index, q.ctrl, w₁⟩ 0) (embedRight (W₁ := W₁) ψ₂)) x T₂ =
        embedRight (W₁ := W₁) (run (U₂ ⟨q.index, q.ctrl, w₁⟩) ψ₂ x T₂) := hU
    rw [heq]
    cases w with
    | inl w₁' => simp [embedRight]
    | inr w₂ => simp [embedRight, mul_comm]
  | inr w₂ =>
    have hzero : run (fun r => if r = 0 then LinearIsometry.id else
          match (Sum.inr w₂ : W₁ ⊕ W₂) with
          | Sum.inl w₁ => liftRight (W₁ := W₁) (U₂ ⟨q.index, q.ctrl, w₁⟩ r)
          | Sum.inr _ => LinearIsometry.id) (0 : State N (W₁ ⊕ W₂)) x T₂ = 0 := by
      simpa using run_smul (fun r => if r = 0 then LinearIsometry.id else
        match (Sum.inr w₂ : W₁ ⊕ W₂) with
        | Sum.inl w₁ => liftRight (W₁ := W₁) (U₂ ⟨q.index, q.ctrl, w₁⟩ r)
        | Sum.inr _ => LinearIsometry.id) 0 (0 : State N (W₁ ⊕ W₂)) x T₂
    rw [hzero]
    cases w <;> simp

/-- Measurement probability of a `q₁`-dependent outcome set after `pairCtrlAlg`: exact weighted
average over the first algorithm's measurement distribution. -/
theorem measureProb_run_pairCtrlAlg {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₂] (T₁ T₂ : ℕ)
    (U₁ : ℕ → State N W₁ →ₗᵢ[ℂ] State N W₁)
    (U₂ : QueryBasis N W₁ → ℕ → State N W₂ →ₗᵢ[ℂ] State N W₂)
    (ψ₁ : State N W₁) (ψ₂ : State N W₂) (x : Fin N → Bool)
    (S₂ : QueryBasis N W₁ → Finset (Fin N × Bool × W₂)) :
    measureProb (run (pairCtrlAlg T₁ U₁ U₂) (pairCtrlInit ψ₁ ψ₂) x (T₁ + T₂))
        (univ.filter fun (i, b, w, q) =>
          (match w, q.work with
          | Sum.inr w₂, Sum.inl w₁ => decide ((i, b, w₂) ∈ S₂ ⟨q.index, q.ctrl, w₁⟩)
          | _, _ => false) = true) =
      ∑ q₁ : QueryBasis N W₁,
        ‖(run U₁ ψ₁ x T₁).ofLp (QueryBasis.equiv q₁)‖ ^ 2 *
          measureProb (run (U₂ q₁) ψ₂ x T₂) (S₂ q₁) := by
  classical
  rw [measureProb_eq_sum_slice]
  let eqQ : QueryBasis N (W₁ ⊕ W₂) ≃ QueryBasis N W₁ ⊕ QueryBasis N W₂ :=
    { toFun := fun q => match q.work with
        | Sum.inl w₁ => Sum.inl ⟨q.index, q.ctrl, w₁⟩
        | Sum.inr w₂ => Sum.inr ⟨q.index, q.ctrl, w₂⟩
      invFun := fun s => match s with
        | Sum.inl q₁ => ⟨q₁.index, q₁.ctrl, Sum.inl q₁.work⟩
        | Sum.inr q₂ => ⟨q₂.index, q₂.ctrl, Sum.inr q₂.work⟩
      left_inv := fun ⟨_, _, w⟩ => by cases w <;> rfl
      right_inv := fun s => by rcases s with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl }
  rw [Fintype.sum_equiv eqQ _ (fun s => measureProb (slice (eqQ.symm s)
    (run (pairCtrlAlg T₁ U₁ U₂) (pairCtrlInit ψ₁ ψ₂) x (T₁ + T₂)))
    (univ.filter fun (i, b, w) =>
      (match w, (eqQ.symm s).work with
      | Sum.inr w₂, Sum.inl w₁ =>
        decide ((i, b, w₂) ∈ S₂ ⟨(eqQ.symm s).index, (eqQ.symm s).ctrl, w₁⟩)
      | _, _ => false) = true)) (fun q => by
        simp only [Equiv.symm_apply_apply]
        congr 1; ext ⟨i, b, w⟩; simp only [mem_filter, mem_univ, true_and]; rfl)]
  rw [Fintype.sum_sum_type]
  have hright_zero : ∑ q₂ : QueryBasis N W₂, measureProb (slice (eqQ.symm (Sum.inr q₂))
      (run (pairCtrlAlg T₁ U₁ U₂) (pairCtrlInit ψ₁ ψ₂) x (T₁ + T₂)))
      (univ.filter fun (i, b, w) =>
        (match w, (eqQ.symm (Sum.inr q₂)).work with
        | Sum.inr w₂, Sum.inl w₁ =>
          decide ((i, b, w₂) ∈ S₂ ⟨(eqQ.symm (Sum.inr q₂)).index, (eqQ.symm (Sum.inr q₂)).ctrl, w₁⟩)
        | _, _ => false) = true) = 0 := by
    refine sum_eq_zero fun q₂ _ => ?_
    have hemp : (univ.filter fun ((i, b, w) : Fin N × Bool × (W₁ ⊕ W₂)) =>
        (match w, (eqQ.symm (Sum.inr q₂)).work with
        | Sum.inr w₂, Sum.inl w₁ =>
          decide ((i, b, w₂) ∈ S₂ ⟨(eqQ.symm (Sum.inr q₂)).index, (eqQ.symm (Sum.inr q₂)).ctrl, w₁⟩)
        | _, _ => false) = true) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ⟨i, b, w⟩ _ => by cases w <;> simp [eqQ]
    simp [hemp, measureProb]
  rw [hright_zero, add_zero]
  refine sum_congr rfl fun q₁ _ => ?_
  rw [measureProb, measureProb, mul_sum, sum_filter]
  conv_rhs => rw [← univ_inter (S₂ q₁), ← sum_ite_mem]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  have hleft0 : ∑ w₁ : W₁, (if (match (Sum.inl w₁ : W₁ ⊕ W₂), (eqQ.symm (Sum.inl q₁)).work with
        | Sum.inr w₂, Sum.inl w₁' =>
          decide ((i, b, w₂) ∈ S₂ ⟨(eqQ.symm (Sum.inl q₁)).index,
            (eqQ.symm (Sum.inl q₁)).ctrl, w₁'⟩)
        | _, _ => false) = true then
      ‖(slice (eqQ.symm (Sum.inl q₁))
        (run (pairCtrlAlg T₁ U₁ U₂) (pairCtrlInit ψ₁ ψ₂) x (T₁ + T₂))).ofLp
        (i, b, Sum.inl w₁)‖ ^ 2 else 0) = 0 := by
    simp
  rw [hleft0, zero_add]
  refine sum_congr rfl fun w₂ _ => ?_
  simp only [eqQ, Equiv.coe_fn_symm_mk, slice_apply, run_pairCtrlAlg, norm_mul, mul_pow,
    QueryBasis.equiv_apply, decide_eq_true_eq]
  split_ifs <;> ring

end CslibFrontier.QueryComplexity.Quantum

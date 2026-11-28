module

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import CslibFrontier.Foundations.Quantum.SymmetricSubspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Haar Random Pure States and Optimal Universal Quantum Cloning

This module constructs normalized Haar measure on `Matrix.unitaryGroup α ℂ`, the induced Haar
random pure-state probability measure on `EuclideanSpace ℂ α`, the exact symmetric-subspace
averaging identity for `ℓ`-fold tensor powers, and the optimal universal cloning fidelity bound.

## Main definitions

* `CslibFrontier.Quantum.HaarState.haarUnitary`: normalized Haar probability measure on
  `unitaryGroup α ℂ`.
* `CslibFrontier.Quantum.HaarState.haarState`: Haar random pure-state probability measure on
  `EuclideanSpace ℂ α`.
* `CslibFrontier.Quantum.HaarState.haarAvgState`: entrywise Haar average `E_ψ[(|ψ⟩⟨ψ|)^{⊗ ℓ}]`.

## Main results

* `CslibFrontier.Quantum.HaarState.haarState_map_unitaryEquiv`: unitary invariance of `haarState`.
* `CslibFrontier.Quantum.HaarState.haar_average_pureState_tensorPower`:
  `E_ψ[(|ψ⟩⟨ψ|)^{⊗ ℓ}] = (dim Sym^ℓ)⁻¹ • Π_{Sym^ℓ}`.
* `CslibFrontier.Quantum.HaarState.optimal_cloning_bound`: for any CPTP channel mapping `ℓ` copies
  of a Haar random pure state in `ℂ^α` to `ℓ + 1` copies, the average output fidelity with
  `|ψ⟩^{⊗ (ℓ + 1)}` is at most `(ℓ + 1) / (|α| + ℓ)`.
-/

public section

namespace CslibFrontier.Quantum.HaarState

open Cslib.Quantum CslibFrontier.Quantum.SymmetricSubspace Matrix Finset MeasureTheory
open scoped ComplexOrder

/-! ### Compact topological group structure on `unitaryGroup α ℂ` (local instances) -/

section UnitaryHaar

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `unitaryGroup α ℂ` is a topological group (named local instance to avoid global orphans). -/
private theorem isTopologicalGroup_unitaryGroup : IsTopologicalGroup (unitaryGroup α ℂ) := by
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  · refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.matrix_conjTranspose

/-- `unitaryGroup α ℂ` is compact (closed and bounded in finite-dimensional `Matrix α α ℂ`). -/
private theorem compactSpace_unitaryGroup : CompactSpace (unitaryGroup α ℂ) := by
  let _ : NormedAddCommGroup (Matrix α α ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix α α ℂ) := Matrix.normedSpace
  have hclosed : IsClosed {U : Matrix α α ℂ | U ∈ unitaryGroup α ℂ} := by
    have heq : {U : Matrix α α ℂ | U ∈ unitaryGroup α ℂ} =
        {U : Matrix α α ℂ | U * Uᴴ = 1} := by
      ext U; exact mem_unitaryGroup_iff
    rw [heq]
    exact isClosed_eq (continuous_id.mul continuous_id.matrix_conjTranspose) continuous_const
  have hbdd : Bornology.IsBounded {U : Matrix α α ℂ | U ∈ unitaryGroup α ℂ} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix α α ℂ)]
    refine ⟨1, fun U hU => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (by norm_num)]
    intro i j
    have hdiag := congrFun (congrFun (mem_unitaryGroup_iff.mp hU) i) i
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at hdiag
    have hsum : ∑ k : α, ‖U i k‖ ^ 2 = 1 := by
      have hc : ((∑ k : α, ‖U i k‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum]
        convert hdiag using 1
        refine sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact_mod_cast hc
    have hle : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact single_le_sum (f := fun k : α => ‖U i k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    nlinarith [norm_nonneg (U i j)]
  exact isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hclosed hbdd)

end UnitaryHaar

/-- Normalized probability Haar measure on `unitaryGroup α ℂ`. -/
noncomputable def haarUnitary (α : Type*) [Fintype α] [DecidableEq α] :
    Measure (unitaryGroup α ℂ) :=
  have := isTopologicalGroup_unitaryGroup (α := α)
  have := compactSpace_unitaryGroup (α := α)
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (unitaryGroup α ℂ))

/-- `haarUnitary α` is a probability measure. -/
theorem isProbabilityMeasure_haarUnitary (α : Type*) [Fintype α] [DecidableEq α] :
    IsProbabilityMeasure (haarUnitary α) := by
  have := isTopologicalGroup_unitaryGroup (α := α)
  have := compactSpace_unitaryGroup (α := α)
  refine ⟨?_⟩
  exact Measure.haarMeasure_self

/-- `haarUnitary α` is left-invariant under multiplication in `unitaryGroup α ℂ`. -/
theorem haarUnitary_isMulLeftInvariant (α : Type*) [Fintype α] [DecidableEq α] :
    Measure.IsMulLeftInvariant (haarUnitary α) := by
  have := isTopologicalGroup_unitaryGroup (α := α)
  have := compactSpace_unitaryGroup (α := α)
  unfold haarUnitary
  infer_instance

section UnitaryToState

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The first column map `U ↦ U *ᵥ |a₀⟩` sending a unitary matrix to a unit pure state. -/
noncomputable def unitaryToState [Nonempty α] (U : unitaryGroup α ℂ) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 ((U : Matrix α α ℂ) *ᵥ (ket (Classical.arbitrary α)).ofLp)

/-- `unitaryToState U` always has unit norm. -/
theorem norm_unitaryToState [Nonempty α] (U : unitaryGroup α ℂ) :
    ‖unitaryToState U‖ = 1 := by
  have h : unitaryToState U = unitaryEquiv U (ket (Classical.arbitrary α)) := rfl
  rw [h, (unitaryEquiv U).norm_map, norm_ket]

/-- `unitaryToState` is continuous. -/
theorem continuous_unitaryToState [Nonempty α] : Continuous (unitaryToState (α := α)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : α => ℂ)).comp ?_
  refine continuous_pi fun i => ?_
  simp only [mulVec, dotProduct]
  have hsum : ∀ s : Finset α, Continuous (fun U : unitaryGroup α ℂ =>
      ∑ j ∈ s, (U : Matrix α α ℂ) i j * (ket (Classical.arbitrary α)).ofLp j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hterm : Continuous (fun U : unitaryGroup α ℂ =>
          (U : Matrix α α ℂ) i a * (ket (Classical.arbitrary α)).ofLp a) :=
        Continuous.mul (f := fun U : unitaryGroup α ℂ => (U : Matrix α α ℂ) i a)
          (g := fun _ => (ket (Classical.arbitrary α)).ofLp a)
          ((continuous_apply a).comp ((continuous_apply i).comp continuous_subtype_val))
          continuous_const
      exact hterm.add ih
  exact hsum univ

end UnitaryToState

/-- The Haar random pure-state probability measure on `EuclideanSpace ℂ α`. -/
noncomputable def haarState (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    Measure (EuclideanSpace ℂ α) :=
  (haarUnitary α).map unitaryToState

/-- `haarState α` is a probability measure. -/
theorem isProbabilityMeasure_haarState (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    IsProbabilityMeasure (haarState α) := by
  have := isProbabilityMeasure_haarUnitary α
  refine ⟨?_⟩
  rw [haarState, Measure.map_apply_of_aemeasurable (continuous_unitaryToState (α := α)).aemeasurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

section HaarStateProps

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `unitaryToState (V * U) = unitaryEquiv V (unitaryToState U)`. -/
theorem unitaryToState_mul [Nonempty α] (V U : unitaryGroup α ℂ) :
    unitaryToState (V * U) = unitaryEquiv V (unitaryToState U) := by
  change unitaryEquiv (V * U) (ket (Classical.arbitrary α)) = _
  rw [unitaryEquiv_mul]
  rfl

/-- Almost surely under `haarState α`, every vector has unit norm. -/
theorem ae_norm_eq_one_haarState [Nonempty α] :
    ∀ᵐ ψ ∂(haarState α), ‖ψ‖ = 1 := by
  rw [haarState, ae_map_iff (continuous_unitaryToState (α := α)).aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  exact ae_of_all _ norm_unitaryToState

/-- `haarState α` is invariant under every unitary `V: unitaryGroup α ℂ`. -/
theorem haarState_map_unitaryEquiv [Nonempty α] (V : unitaryGroup α ℂ) :
    (haarState α).map (unitaryEquiv V) = haarState α := by
  have := isTopologicalGroup_unitaryGroup (α := α)
  have := compactSpace_unitaryGroup (α := α)
  have := isProbabilityMeasure_haarUnitary α
  have := haarUnitary_isMulLeftInvariant α
  rw [haarState, Measure.map_map (unitaryEquiv V).continuous.measurable
    (continuous_unitaryToState (α := α)).measurable]
  have hcomp : (unitaryEquiv V ∘ unitaryToState) = unitaryToState ∘ (V * ·) := by
    ext U i; exact congrArg (fun x => x.ofLp i) (unitaryToState_mul V U).symm
  have hmul : Continuous (fun x : unitaryGroup α ℂ => V * x) := continuous_const.mul continuous_id
  rw [hcomp, ← Measure.map_map (continuous_unitaryToState (α := α)).measurable hmul.measurable,
    map_mul_left_eq_self (haarUnitary α) V]

end HaarStateProps

/-! ### Exact Haar averaging on `Sym^ℓ (ℂ^α)` -/

/-- The `ℓ`-th tensor power of a unitary matrix `V: unitaryGroup α ℂ`. -/
noncomputable def tensorPowerMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (V : unitaryGroup α ℂ) (ℓ : ℕ) : Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ :=
  Matrix.of fun u v => ∏ i : Fin ℓ, (V : Matrix α α ℂ) (u i) (v i)

section TensorPowerProps

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `tensorPowerMatrix V ℓ` is unitary. -/
theorem tensorPowerMatrix_mem_unitaryGroup (V : unitaryGroup α ℂ) (ℓ : ℕ) :
    tensorPowerMatrix V ℓ ∈ unitaryGroup (Fin ℓ → α) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext u v
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    tensorPowerMatrix, Matrix.of_apply, Matrix.one_apply, star_prod]
  have hprod : ∀ w : Fin ℓ → α,
      (∏ i : Fin ℓ, (V : Matrix α α ℂ) (u i) (w i)) *
        (∏ i : Fin ℓ, star ((V : Matrix α α ℂ) (v i) (w i))) =
      ∏ i : Fin ℓ, ((V : Matrix α α ℂ) (u i) (w i) * star ((V : Matrix α α ℂ) (v i) (w i))) :=
    fun w => (Finset.prod_mul_distrib).symm
  simp_rw [hprod]
  rw [← Fintype.prod_sum
    (fun i a => (V : Matrix α α ℂ) (u i) a * star ((V : Matrix α α ℂ) (v i) a))]
  have hV := mem_unitaryGroup_iff.mp V.2
  have hfactor : ∀ i : Fin ℓ,
      (∑ a : α, (V : Matrix α α ℂ) (u i) a * star ((V : Matrix α α ℂ) (v i) a)) =
      if u i = v i then 1 else 0 := fun i => by
    have := congrFun (congrFun hV (u i)) (v i)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using this
  simp_rw [hfactor]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    have hex : ∃ i : Fin ℓ, u i ≠ v i := by
      by_contra h; push Not at h; exact huv (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (mem_univ i) (by simp only [hi, ↓reduceIte])

/-- `tensorPower (unitaryEquiv V ψ) ℓ = tensorPowerMatrix V ℓ *ᵥ tensorPower ψ ℓ`. -/
theorem tensorPower_unitaryEquiv (V : unitaryGroup α ℂ) (ψ : EuclideanSpace ℂ α) (ℓ : ℕ) :
    (tensorPower (unitaryEquiv V ψ) ℓ).ofLp =
      tensorPowerMatrix V ℓ *ᵥ (tensorPower ψ ℓ).ofLp := by
  ext u
  simp only [tensorPower_ofLp, unitaryEquiv_apply, mulVec, dotProduct,
    tensorPowerMatrix, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  exact Finset.prod_mul_distrib

/-- `pureState (tensorPower (unitaryEquiv V ψ) ℓ)` conjugates `pureState (tensorPower ψ ℓ)` by
`tensorPowerMatrix V ℓ`. -/
theorem pureState_tensorPower_unitaryEquiv (V : unitaryGroup α ℂ) (ψ : EuclideanSpace ℂ α) (ℓ : ℕ) :
    pureState (tensorPower (unitaryEquiv V ψ) ℓ) =
      tensorPowerMatrix V ℓ * pureState (tensorPower ψ ℓ) * (tensorPowerMatrix V ℓ)ᴴ := by
  ext u v
  simp only [pureState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [tensorPower_unitaryEquiv]
  simp only [mulVec, dotProduct, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => by ring

end TensorPowerProps

/-- Entrywise Haar average matrix `E_ψ[(|ψ⟩⟨ψ|)^{⊗ ℓ}]`. -/
noncomputable def haarAvgState (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (ℓ : ℕ) :
    Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ :=
  Matrix.of fun u v => ∫ ψ, pureState (tensorPower ψ ℓ) u v ∂(haarState α)

section HaarAvgProps

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Entrywise formula for `haarAvgState`. -/
theorem haarAvgState_apply [Nonempty α] (ℓ : ℕ) (u v : Fin ℓ → α) :
    haarAvgState α ℓ u v = ∫ ψ, pureState (tensorPower ψ ℓ) u v ∂(haarState α) := by
  rfl

private theorem integrable_finset_sum' {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem continuous_finset_prod' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

omit [Fintype α] [DecidableEq α] in
/-- Continuity of the `(u, v)` entry of `pureState (tensorPower ψ k)`. -/
theorem continuous_pureState_tensorPower (k : ℕ) (u v : Fin k → α) :
    Continuous (fun ψ : EuclideanSpace ℂ α => pureState (tensorPower ψ k) u v) := by
  simp only [pureState_apply, tensorPower_ofLp]
  exact (continuous_finset_prod' univ fun i _ => PiLp.continuous_apply 2 _ (u i)).mul
    (continuous_star.comp (continuous_finset_prod' univ fun i _ =>
      PiLp.continuous_apply 2 _ (v i)))

private theorem integrable_pureState_tensorPower [Nonempty α] (k : ℕ) (u v : Fin k → α) :
    Integrable (fun ψ : EuclideanSpace ℂ α => pureState (tensorPower ψ k) u v) (haarState α) := by
  have := isProbabilityMeasure_haarState α
  have hcont := continuous_pureState_tensorPower (α := α) k u v
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
  rw [haarState, ae_map_iff (continuous_unitaryToState (α := α)).aemeasurable
    (isClosed_le hcont.norm continuous_const).measurableSet]
  refine ae_of_all _ fun U => ?_
  have h1 : ∀ a : α, ‖(unitaryToState U).ofLp a‖ ≤ 1 := fun a =>
    (PiLp.norm_apply_le (unitaryToState U) a).trans_eq (norm_unitaryToState U)
  have hprod1 : ∀ w : Fin k → α, ∏ i : Fin k, ‖(unitaryToState U).ofLp (w i)‖ ≤ 1 := fun w => by
    have hrec : ∀ s : Finset (Fin k), ∏ i ∈ s, ‖(unitaryToState U).ofLp (w i)‖ ≤ 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        calc ‖(unitaryToState U).ofLp (w a)‖ * ∏ i ∈ s, ‖(unitaryToState U).ofLp (w i)‖
            ≤ 1 * 1 := mul_le_mul (h1 (w a)) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              zero_le_one
          _ = 1 := one_mul 1
    exact hrec univ
  simp only [pureState_apply, tensorPower_ofLp, norm_mul, norm_star, norm_prod]
  calc (∏ i : Fin k, ‖(unitaryToState U).ofLp (u i)‖) *
        (∏ i : Fin k, ‖(unitaryToState U).ofLp (v i)‖)
      ≤ 1 * 1 := mul_le_mul (hprod1 u) (hprod1 v) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        zero_le_one
    _ = 1 := one_mul 1

/-- `haarAvgState α ℓ` commutes with `tensorPowerMatrix V ℓ` for every unitary `V`. -/
theorem haarAvgState_comm [Nonempty α] (ℓ : ℕ) (V : unitaryGroup α ℂ) :
    tensorPowerMatrix V ℓ * haarAvgState α ℓ = haarAvgState α ℓ * tensorPowerMatrix V ℓ := by
  have hU := tensorPowerMatrix_mem_unitaryGroup V ℓ
 -- First prove `V^{⊗ ℓ} * haarAvgState * (V^{⊗ ℓ})ᴴ = haarAvgState`.
  have hconj : tensorPowerMatrix V ℓ * haarAvgState α ℓ * (tensorPowerMatrix V ℓ)ᴴ =
      haarAvgState α ℓ := by
    have := isProbabilityMeasure_haarState α
    have hint := integrable_pureState_tensorPower (α := α) ℓ
    ext u v
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, haarAvgState, Matrix.of_apply]
    have hlhs :
        (∑ w : Fin ℓ → α, (∑ z : Fin ℓ → α, tensorPowerMatrix V ℓ u z *
          ∫ ψ, pureState (tensorPower ψ ℓ) z w ∂(haarState α)) *
          star (tensorPowerMatrix V ℓ v w)) =
        ∫ ψ, (tensorPowerMatrix V ℓ * pureState (tensorPower ψ ℓ) *
          (tensorPowerMatrix V ℓ)ᴴ) u v ∂(haarState α) := by
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [integral_finsetSum univ fun w _ => ?_]
      · refine sum_congr rfl fun w _ => ?_
        rw [integral_mul_const]
        congr 1
        rw [integral_finsetSum univ fun z _ => (hint z w).const_mul _]
        exact sum_congr rfl fun z _ => (integral_const_mul _ _).symm
      · refine (Integrable.mul_const ?_ _)
        exact integrable_finset_sum' univ fun z _ => (hint z w).const_mul _
    rw [hlhs]
    simp_rw [← pureState_tensorPower_unitaryEquiv V _ ℓ]
    rw [← integral_map (unitaryEquiv V).continuous.aemeasurable
      (continuous_pureState_tensorPower (α := α) ℓ u v).aestronglyMeasurable,
      haarState_map_unitaryEquiv V]
  calc tensorPowerMatrix V ℓ * haarAvgState α ℓ
      = tensorPowerMatrix V ℓ * haarAvgState α ℓ * 1 := (Matrix.mul_one _).symm
    _ = tensorPowerMatrix V ℓ * haarAvgState α ℓ *
          ((tensorPowerMatrix V ℓ)ᴴ * tensorPowerMatrix V ℓ) := by
        rw [← Matrix.star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU]
    _ = (tensorPowerMatrix V ℓ * haarAvgState α ℓ * (tensorPowerMatrix V ℓ)ᴴ) *
          tensorPowerMatrix V ℓ := by simp only [Matrix.mul_assoc]
    _ = haarAvgState α ℓ * tensorPowerMatrix V ℓ := by rw [hconj]

/-- `haarAvgState α ℓ` is supported on `Sym^ℓ`:
`symProj α ℓ * haarAvgState α ℓ = haarAvgState α ℓ`. -/
theorem symProj_mul_haarAvgState [Nonempty α] (ℓ : ℕ) :
    symProj α ℓ * haarAvgState α ℓ = haarAvgState α ℓ := by
  have := isProbabilityMeasure_haarState α
  have hint := integrable_pureState_tensorPower (α := α) ℓ
  ext u v
  simp only [Matrix.mul_apply, haarAvgState, Matrix.of_apply]
  have hcm : (∑ w : Fin ℓ → α, symProj α ℓ u w *
        ∫ ψ, pureState (tensorPower ψ ℓ) w v ∂(haarState α)) =
      ∑ w : Fin ℓ → α, ∫ ψ, symProj α ℓ u w * pureState (tensorPower ψ ℓ) w v ∂(haarState α) :=
    sum_congr rfl fun w _ => (integral_const_mul _ _).symm
  rw [hcm, ← integral_finsetSum univ fun w _ => (hint w v).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun ψ => ?_)
  have hmul := congrFun (symProj_mulVec_tensorPower ψ ℓ) u
  simp only [mulVec, dotProduct] at hmul
  simp only [pureState_apply]
  calc ∑ w : Fin ℓ → α, symProj α ℓ u w * ((tensorPower ψ ℓ).ofLp w *
          star ((tensorPower ψ ℓ).ofLp v))
      = (∑ w : Fin ℓ → α, symProj α ℓ u w * (tensorPower ψ ℓ).ofLp w) *
          star ((tensorPower ψ ℓ).ofLp v) := by
        rw [Finset.sum_mul]; refine sum_congr rfl fun _ _ => by ring
    _ = (tensorPower ψ ℓ).ofLp u * star ((tensorPower ψ ℓ).ofLp v) := by rw [hmul]

/-- Trace of `haarAvgState α ℓ` equals `1`. -/
theorem trace_haarAvgState [Nonempty α] (ℓ : ℕ) :
    (haarAvgState α ℓ).trace = 1 := by
  have := isProbabilityMeasure_haarState α
  have hint := integrable_pureState_tensorPower (α := α) ℓ
  rw [Matrix.trace]
  simp only [Matrix.diag, haarAvgState, Matrix.of_apply]
  rw [← integral_finsetSum univ fun u _ => hint u u]
  have hcont_sum : Continuous (fun ψ : EuclideanSpace ℂ α =>
      ∑ u : Fin ℓ → α, pureState (tensorPower ψ ℓ) u u) := by
    have hrec : ∀ s : Finset (Fin ℓ → α),
        Continuous (fun ψ : EuclideanSpace ℂ α => ∑ u ∈ s, pureState (tensorPower ψ ℓ) u u) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_pureState_tensorPower (α := α) ℓ a a).add ih
    exact hrec univ
  have htr : ∀ᵐ ψ ∂(haarState α),
      (∑ u : Fin ℓ → α, pureState (tensorPower ψ ℓ) u u) = 1 := by
    rw [haarState, ae_map_iff (continuous_unitaryToState (α := α)).aemeasurable
      (isClosed_eq hcont_sum continuous_const).measurableSet]
    refine ae_of_all _ fun U => ?_
    change (pureState (tensorPower (unitaryToState U) ℓ)).trace = 1
    rw [trace_pureState, norm_tensorPower, norm_unitaryToState, one_pow, one_pow,
      Complex.ofReal_one]
  rw [integral_congr_ae htr, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul]

/-- Diagonal phase unitary `diag(e^{i θ a})`. -/
private noncomputable def diagPhaseUnitary (θ : α → ℝ) : unitaryGroup α ℂ :=
  ⟨Matrix.diagonal fun a => Complex.exp (Complex.I * θ a), by
    rw [mem_unitaryGroup_iff]
    ext a b
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    rw [sum_eq_single a]
    · by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, ← Complex.exp_add]
        have : Complex.I * (θ a : ℂ) + -Complex.I * (θ a : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      · simp [hab, Ne.symm hab]
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact absurd (mem_univ _) h⟩

/-- Two-coordinate real Givens rotation unitary `G(a, b, s)` (for `a ≠ b` and `|s| ≤ 1`),
rotating coordinates `a, b` with `cos = √(1 - s²)` and `sin = s`. -/
private noncomputable def givensUnitary {a b : α} (hab : a ≠ b) (s : ℝ)
    (hs : s ^ 2 ≤ 1) : unitaryGroup α ℂ :=
  let c : ℝ := Real.sqrt (1 - s ^ 2)
  ⟨Matrix.of fun i j =>
 if i = a ∧ j = a then (c: ℂ)
      else if i = a ∧ j = b then -(s : ℂ)
      else if i = b ∧ j = a then (s : ℂ)
      else if i = b ∧ j = b then (c : ℂ)
      else if i = j then 1 else 0, by
    have hc2 : c ^ 2 + s ^ 2 = 1 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hs)]; ring
    have hc2C : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
      exact_mod_cast (show c * c + s * s = 1 by linarith [sq c, sq s])
    rw [mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
 -- Split sum over `k ∈ {a, b}` and `k ∉ {a, b}`.
    have hsplit : ∀ f : α → ℂ, (∀ k, k ≠ a → k ≠ b → f k = 0) →
        ∑ k : α, f k = f a + f b := fun f hf => by
      rw [← Finset.sum_subset (show ({a, b} : Finset α) ⊆ univ from subset_univ _)]
      · rw [Finset.sum_pair hab]
      · intro k _ hk
        simp only [mem_insert, mem_singleton, not_or] at hk
        exact hf k hk.1 hk.2
    by_cases hia : i = a
    · rw [hia]
      by_cases hja : j = a
      · rw [hja]
        rw [hsplit _ (fun k hka hkb => by simp [hka, hka.symm, hkb, hab])]
        simpa [hab, hab.symm, Complex.conj_ofReal] using hc2C
      · by_cases hjb : j = b
        · rw [hjb]
          rw [hsplit _ (fun k hka hkb => by simp [hka, hka.symm, hkb, hab])]
          simp [hab, hab.symm, Complex.conj_ofReal]; ring
        · simp only [Ne.symm hja, ↓reduceIte]
          refine sum_eq_zero fun k _ => ?_
          by_cases hka : k = a
          · rw [hka]; simp [hab, hja, hjb]
          · by_cases hkb : k = b
            · rw [hkb]; simp [hab.symm, hja, hjb]
            · simp [hka, Ne.symm hka, hkb]
    · by_cases hib : i = b
      · rw [hib]
        by_cases hja : j = a
        · rw [hja]
          rw [hsplit _ (fun k hka hkb => by simp [hka, hkb, hkb.symm, hab.symm])]
          simp [hab, hab.symm, Complex.conj_ofReal]; ring
        · by_cases hjb : j = b
          · rw [hjb]
            rw [hsplit _ (fun k hka hkb => by simp [hka, hkb, hkb.symm, hab.symm])]
            have : (s : ℂ) * (s : ℂ) + (c : ℂ) * (c : ℂ) = 1 := by
              rw [add_comm]; exact hc2C
            simpa [hab, hab.symm, Complex.conj_ofReal] using this
          · simp only [Ne.symm hjb, ↓reduceIte]
            refine sum_eq_zero fun k _ => ?_
            by_cases hka : k = a
            · rw [hka]; simp [hab, hab.symm, hja, hjb]
            · by_cases hkb : k = b
              · rw [hkb]; simp [hab.symm, hja, hjb]
              · simp [hka, hkb, Ne.symm hkb]
      · rw [sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp [hia, hib]
          · simp [hia, hib, hij, Ne.symm hij]
        · intro k _ hk; simp [hia, hib, Ne.symm hk]
        · intro h; exact absurd (mem_univ _) h⟩

/-- Count profile (type) of a tuple `u: Fin ℓ → α`: how many times each `a: α` appears. -/
private def tupleCount {ℓ : ℕ} (u : Fin ℓ → α) (a : α) : ℕ :=
  #(univ.filter fun i : Fin ℓ => u i = a)

omit [Fintype α] in
/-- Two tuples have the same count profile iff one is a permutation of the other. -/
private theorem tupleCount_eq_iff_exists_perm {ℓ : ℕ} (u v : Fin ℓ → α) :
    tupleCount u = tupleCount v ↔ ∃ σ : Equiv.Perm (Fin ℓ), u = v ∘ σ := by
  constructor
  · intro h
    induction ℓ with
    | zero => exact ⟨Equiv.refl _, funext fun i => Fin.elim0 i⟩
    | succ m ih =>
 -- Since `tupleCount v (u 0) = tupleCount u (u 0) ≥ 1`, there exists `k` with `v k = u 0`.
      have hpos : 0 < tupleCount v (u 0) := by
        rw [← h]
        exact Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      have hvk : v k = u 0 := (mem_filter.mp hk).2
      let sw : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 k
      let v' : Fin (m + 1) → α := v ∘ sw
      have hv'0 : v' 0 = u 0 := by simp [v', sw, hvk]
      have htc' : tupleCount (fun j : Fin m => u j.succ) =
          tupleCount (fun j : Fin m => v' j.succ) := by
        ext a
        have hstep : ∀ f : Fin (m + 1) → α,
            tupleCount f a = (if f 0 = a then 1 else 0) +
              tupleCount (fun j : Fin m => f j.succ) a := by
          intro f
          have hcard0 : tupleCount f a = ∑ i : Fin (m + 1), if f i = a then 1 else 0 := by
            simp [tupleCount]
          have hcard1 : tupleCount (fun j : Fin m => f j.succ) a =
              ∑ j : Fin m, if f j.succ = a then 1 else 0 := by
            simp [tupleCount]
          rw [hcard0, hcard1, Fin.sum_univ_succ]
        have hvv' : tupleCount v' a = tupleCount v a := by
          simp only [tupleCount, v']
          refine Finset.card_bij (fun i _ => sw i)
            (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
            (fun _ _ _ _ heq => sw.injective heq)
            (fun j hj => ⟨sw j, mem_filter.mpr ⟨mem_univ _, by
              simpa [sw, Equiv.swap_apply_self] using (mem_filter.mp hj).2⟩, by simp [sw]⟩)
        have h1 := hstep u
        have h2 := hstep v'
        have h3 : tupleCount u a = tupleCount v' a := by rw [hvv', h]
        rw [hv'0] at h2
        omega
      obtain ⟨τ, hτ⟩ := ih (fun j => u j.succ) (fun j => v' j.succ) htc'
      let τ' : Equiv.Perm (Fin (m + 1)) :=
        { toFun := Fin.cases 0 (fun j => (τ j).succ)
          invFun := Fin.cases 0 (fun j => (τ⁻¹ j).succ)
          left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
          right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
      refine ⟨sw * τ', ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [τ', sw, hvk]
      · have hj := congrFun hτ j
        simpa [τ', v', sw, Function.comp_apply] using hj
  · rintro ⟨σ, rfl⟩
    ext a
    simp only [tupleCount]
    refine Finset.card_bij (fun i _ => σ i)
      (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun j hj => ⟨σ⁻¹ j, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hj).2⟩,
        by simp⟩)

/-- **Exact Haar averaging theorem**:
for any nonempty finite type `α` and `ℓ : ℕ`, the density matrix of `ℓ` copies of a Haar random
state over `ℂ^α` equals the totally mixed state on `Sym^ℓ (ℂ^α)`. -/
theorem haar_average_pureState_tensorPower [Nonempty α] (ℓ : ℕ) :
    haarAvgState α ℓ =
      ((((Fintype.card α + ℓ - 1).choose ℓ : ℝ)⁻¹ : ℝ) : ℂ) • symProj α ℓ := by
  classical
 -- Step 1: `(haarAvgState α ℓ) u v = 0` whenever `tupleCount u ≠ tupleCount v`,
 -- by commutation with `diagPhaseUnitary`.
  have hzero_off : ∀ u v : Fin ℓ → α, tupleCount u ≠ tupleCount v → haarAvgState α ℓ u v = 0 := by
    intro u v hne
    have hex : ∃ a : α, tupleCount u a ≠ tupleCount v a := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨a, ha⟩ := hex
    let θ : α → ℝ := fun b => if b = a then Real.pi / ((ℓ : ℝ) + 1) else 0
    have hcomm := congrFun (congrFun (haarAvgState_comm ℓ (diagPhaseUnitary θ)) u) v
    have hdiag : ∀ w z : Fin ℓ → α,
        tensorPowerMatrix (diagPhaseUnitary θ) ℓ w z =
        if w = z then
          Complex.exp (Complex.I * (((tupleCount w a : ℝ) * (Real.pi / ((ℓ : ℝ) + 1)) : ℝ) : ℂ))
        else 0 := fun w z => by
      simp only [tensorPowerMatrix, Matrix.of_apply, diagPhaseUnitary, Matrix.diagonal_apply]
      by_cases hwz : w = z
      · subst hwz
        simp only [↓reduceIte, ← Complex.exp_sum]
        congr 1
        have hsum : (∑ i : Fin ℓ, Complex.I * (θ (w i) : ℂ)) =
            Complex.I * (((tupleCount w a : ℝ) * (Real.pi / ((ℓ : ℝ) + 1)) : ℝ) : ℂ) := by
          simp only [θ, apply_ite, Complex.ofReal_zero, mul_zero, ← Finset.sum_filter,
            sum_const, nsmul_eq_mul, tupleCount]
          push_cast; ring
        exact hsum
      · simp only [hwz, ↓reduceIte]
        have hex' : ∃ i : Fin ℓ, w i ≠ z i := by
          by_contra h; push Not at h; exact hwz (funext h)
        obtain ⟨i, hi⟩ := hex'
        exact Finset.prod_eq_zero (mem_univ i) (by simp only [hi, ↓reduceIte])
    simp only [Matrix.mul_apply, hdiag, ite_mul, zero_mul, mul_ite, mul_zero,
      sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte] at hcomm
 -- `exp(i * c_u * π/(ℓ+1)) * A_{u,v} = A_{u,v} * exp(i * c_v * π/(ℓ+1))`
    have hexp_ne :
        Complex.exp (Complex.I * (((tupleCount u a : ℝ) * (Real.pi / ((ℓ : ℝ) + 1)) : ℝ) : ℂ)) ≠
        Complex.exp (Complex.I * (((tupleCount v a : ℝ) * (Real.pi / ((ℓ : ℝ) + 1)) : ℝ) : ℂ)) := by
      intro heq
      rw [Complex.exp_eq_exp_iff_exists_int] at heq
      obtain ⟨k, hk⟩ := heq
      have hre : ((tupleCount u a : ℝ) - (tupleCount v a : ℝ)) * (Real.pi / ((ℓ : ℝ) + 1)) =
          (k : ℝ) * (2 * Real.pi) := by
        have h1 := congrArg (fun z : ℂ => z.im) hk
        have h2pi : (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
          push_cast; rfl
        rw [h2pi] at h1
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          mul_zero, zero_mul, one_mul, zero_add, add_zero, mul_one] at h1
        linarith
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hdiv : ((tupleCount u a : ℝ) - (tupleCount v a : ℝ)) / ((ℓ : ℝ) + 1) = 2 * (k : ℝ) := by
        have h2 : (((tupleCount u a : ℝ) - (tupleCount v a : ℝ)) / ((ℓ : ℝ) + 1) - 2 * (k : ℝ)) *
            Real.pi = 0 := by linarith [show ((tupleCount u a : ℝ) - (tupleCount v a : ℝ)) *
              (Real.pi / ((ℓ : ℝ) + 1)) =
              (((tupleCount u a : ℝ) - (tupleCount v a : ℝ)) / ((ℓ : ℝ) + 1)) * Real.pi by ring]
        linarith [(mul_eq_zero.mp h2).resolve_right hpi]
      have hle_u : (tupleCount u a : ℝ) ≤ ℓ := by
        exact_mod_cast (card_filter_le univ (fun i : Fin ℓ => u i = a) |>.trans_eq (by simp))
      have hle_v : (tupleCount v a : ℝ) ≤ ℓ := by
        exact_mod_cast (card_filter_le univ (fun i : Fin ℓ => v i = a) |>.trans_eq (by simp))
      have habs : |(tupleCount u a : ℝ) - (tupleCount v a : ℝ)| ≤ ℓ := by
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (tupleCount u a),
          Nat.cast_nonneg (α := ℝ) (tupleCount v a)]
      have hlt1 : |2 * (k : ℝ)| < 1 := by
        rw [← hdiv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1)]
        rw [div_lt_one (by positivity)]
        linarith
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with hlt | rfl | hgt
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          rw [abs_of_neg (by linarith)] at hlt1; linarith
        · rfl
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)] at hlt1; linarith
      subst hk0
      simp only [Int.cast_zero, mul_zero, div_eq_zero_iff] at hdiv
      have hsub0 : (tupleCount u a : ℝ) = (tupleCount v a : ℝ) :=
        sub_eq_zero.mp (hdiv.resolve_right (by positivity))
      exact ha (by exact_mod_cast hsub0)
    have hmul0 : (Complex.exp (Complex.I * (((tupleCount u a : ℝ) * (Real.pi / ((ℓ : ℝ) +
      1)) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (((tupleCount v a : ℝ) * (Real.pi / ((ℓ : ℝ) + 1)) : ℝ) : ℂ))) *
        haarAvgState α ℓ u v = 0 := by
      rw [sub_mul, hcomm, mul_comm, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hexp_ne)
 -- Step 2: `haarAvgState α ℓ` is constant on each permutation orbit:
 -- since `symProj * haarAvgState = haarAvgState` and `haarAvgState` is Hermitian,
 -- `haarAvgState (u ∘ σ) v = haarAvgState u v` and `haarAvgState u (v ∘ τ) = haarAvgState u v`.
  have hperm_left : ∀ (u v : Fin ℓ → α) (σ : Equiv.Perm (Fin ℓ)),
      haarAvgState α ℓ (u ∘ σ) v = haarAvgState α ℓ u v := by
    intro u v σ
    have h1 := congrFun (congrFun (symProj_mul_haarAvgState ℓ) (u ∘ σ)) v
    have h2 := congrFun (congrFun (symProj_mul_haarAvgState ℓ) u) v
    rw [← h1, ← h2]
    simp only [Matrix.mul_apply]
    exact sum_congr rfl fun w _ => by rw [symProj_apply_comp_left]
  have havg_herm : (haarAvgState α ℓ)ᴴ = haarAvgState α ℓ := by
    ext u v
    simp only [Matrix.conjTranspose_apply, haarAvgState, Matrix.of_apply, Complex.star_def]
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun ψ => ?_)
    have hH := (posSemidef_pureState (tensorPower ψ ℓ)).isHermitian.eq
    exact congrFun (congrFun hH u) v
  have hperm_right : ∀ (u v : Fin ℓ → α) (σ : Equiv.Perm (Fin ℓ)),
      haarAvgState α ℓ u (v ∘ σ) = haarAvgState α ℓ u v := by
    intro u v σ
    have h1 := congrFun (congrFun havg_herm u) (v ∘ σ)
    have h2 := congrFun (congrFun havg_herm u) v
    simp only [Matrix.conjTranspose_apply] at h1 h2
    rw [← h1, ← h2, hperm_left]
 -- Step 3: For each tuple `u`, define its orbit value `λ u:= (#orbit(u)) * haarAvgState u u`.
 -- Show `λ u = λ v` for all `u, v: Fin ℓ → α` by one-coordinate Givens rotations!
  let orbCard : (Fin ℓ → α) → ℕ := fun u => #{w : Fin ℓ → α | tupleCount w = tupleCount u}
  have horb_pos : ∀ u : Fin ℓ → α, 0 < orbCard u := fun u =>
    card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let lam : (Fin ℓ → α) → ℂ := fun u => (orbCard u : ℂ) * haarAvgState α ℓ u u
  have hlam_perm : ∀ u v : Fin ℓ → α, tupleCount u = tupleCount v → lam u = lam v := by
    intro u v h
    obtain ⟨σ, rfl⟩ := (tupleCount_eq_iff_exists_perm u v).mp h
    simp only [lam, orbCard, h, hperm_left, hperm_right]
  have hmul_lam : ∀ (M : Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ) (u : Fin ℓ → α),
      (M * haarAvgState α ℓ) u = fun v =>
        (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount v), M u w) *
          haarAvgState α ℓ v v := by
    intro M u; ext v
    simp only [Matrix.mul_apply]
    rw [← Finset.sum_subset (filter_subset (fun w => tupleCount w = tupleCount v) univ)]
    · rw [Finset.sum_mul]
      refine sum_congr rfl fun w hw => ?_
      obtain ⟨σ, rfl⟩ := (tupleCount_eq_iff_exists_perm w v).mp (mem_filter.mp hw).2
      rw [hperm_left]
    · intro w _ hw
      have hne : tupleCount w ≠ tupleCount v := fun h => hw (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [hzero_off w v hne, mul_zero]
 -- Step 3b: Replacing one occurrence of `a` by `b` preserves `lam` via `givensUnitary`.
  have hlam_step : ∀ (u v : Fin ℓ → α) (a b : α) (i₀ : Fin ℓ),
      a ≠ b → u i₀ = a → v = Function.update u i₀ b → lam u = lam v := by
    intro u v a b i₀ hab hui₀ hv
 -- Let `S_u = orbit(u)` and `S_v = orbit(v)`.
 -- By commutation with `G(a, b, s)`:
 -- `(∑_{w ∈ S_u} ∑_{z ∈ S_v} G^{⊗ ℓ}_{w, z}) * (lam u / |S_u| - lam v / |S_v|) =...`
 -- Wait: compute `∑_{w ∈ S_u} (G^{⊗ ℓ} * A)_{w, v} = ∑_{w ∈ S_u} (A * G^{⊗ ℓ})_{w, v}`!
 -- LHS = `(∑_{w ∈ S_u} ∑_{z ∈ S_v} G^{⊗ ℓ}_{w, z}) * A_{v, v}`
 -- RHS = `∑_{w ∈ S_u} ∑_{z ∈ S_u} A_{w, z} * G^{⊗ ℓ}_{z, v}`
 -- = `A_{u, u} * (∑_{w ∈ S_u} ∑_{z ∈ S_u} G^{⊗ ℓ}_{z, v})`? Wait: `z ∈ S_u` gives `|S_u|`
 -- copies of
 -- `∑_{z ∈ S_u} G^{⊗ ℓ}_{z, v}`, and by permutation invariance of `G^{⊗ ℓ}`:
 -- `∑_{z ∈ S_u} G^{⊗ ℓ}_{z, v}` is independent of `v ∈ S_v`!
 -- So `∑_{w ∈ S_u} ∑_{z ∈ S_v} G^{⊗ ℓ}_{w, z} = |S_v| * ∑_{w ∈ S_u} G^{⊗ ℓ}_{w, v}`!
 -- Therefore:
 -- `LHS = (|S_v| * ∑_{w ∈ S_u} G^{⊗ ℓ}_{w, v}) * A_{v, v} = (∑_{w ∈ S_u} G^{⊗ ℓ}_{w, v}) *
 -- lam v`,
 -- `RHS = (|S_u| * ∑_{z ∈ S_u} G^{⊗ ℓ}_{z, v}) * A_{u, u} = (∑_{w ∈ S_u} G^{⊗ ℓ}_{w, v}) *
 -- lam u`!
 -- SO FOR EVERY `s` WITH `s² ≤ 1`:
 -- `(∑_{w ∈ S_u} G(a, b, s)^{⊗ ℓ}_{w, v}) * (lam u - lam v) = 0`!!
    have hcoeff : ∀ (s : ℝ) (hs : s ^ 2 ≤ 1),
        (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u),
          tensorPowerMatrix (givensUnitary hab s hs) ℓ w v) * (lam u - lam v) = 0 := by
      intro s hs
      let G := tensorPowerMatrix (givensUnitary hab s hs) ℓ
      have hcomm := haarAvgState_comm ℓ (givensUnitary hab s hs)
 -- Sum `(G * A)_{w, v} = (A * G)_{w, v}` over `w ∈ S_u`.
      have hsum_eq : (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u),
            (G * haarAvgState α ℓ) w v) =
          ∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u),
            (haarAvgState α ℓ * G) w v := by
        rw [hcomm]
 -- Compute LHS = `(∑_{w ∈ S_u} ∑_{z ∈ S_v} G_{w, z}) * A_{v, v}`
      have hGperm : ∀ (w z : Fin ℓ → α) (σ : Equiv.Perm (Fin ℓ)),
          G (w ∘ σ) (z ∘ σ) = G w z := fun w z σ => by
        simp only [G, tensorPowerMatrix, Matrix.of_apply]
        exact Equiv.prod_comp σ (fun i => (givensUnitary hab s hs : Matrix α α ℂ) (w i) (z i))
      have hsum_G_eq : ∀ z : Fin ℓ → α, tupleCount z = tupleCount v →
          (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u), G w z) =
          ∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u), G w v := by
        intro z hz
        obtain ⟨σ, rfl⟩ := (tupleCount_eq_iff_exists_perm z v).mp hz
        refine Finset.sum_bij (fun w _ => w ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ)))
          (fun w hw => mem_filter.mpr ⟨mem_univ _, by
            have := (tupleCount_eq_iff_exists_perm (w ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ))) w).mpr
              ⟨σ⁻¹, rfl⟩
            exact this.trans (mem_filter.mp hw).2⟩)
          (fun w₁ _ w₂ _ h => by
            ext i; have := congrFun h (σ i); simpa [Function.comp_apply] using this)
          (fun w hw => ⟨w ∘ ⇑σ, mem_filter.mpr ⟨mem_univ _, by
            have := (tupleCount_eq_iff_exists_perm (w ∘ ⇑σ) w).mpr ⟨σ, rfl⟩
            exact this.trans (mem_filter.mp hw).2⟩, by ext i; simp [Function.comp_apply]⟩)
          (fun w _ => by
            have hleft : (w ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ))) ∘ ⇑σ = w := by
              ext i; simp [Function.comp_apply]
            have h3 := hGperm (w ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ))) v σ
            rw [hleft] at h3
            exact h3)
      have hLHS : (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u),
            (G * haarAvgState α ℓ) w v) =
          (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u), G w v) * lam v := by
        have hstep : ∀ w : Fin ℓ → α, (G * haarAvgState α ℓ) w v =
            (∑ z ∈ univ.filter (fun z => tupleCount z = tupleCount v), G w z) *
              haarAvgState α ℓ v v := fun w => congrFun (hmul_lam G w) v
        simp_rw [hstep]
        rw [← Finset.sum_mul]
        have hcomm_sum :
            (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u),
              ∑ z ∈ univ.filter (fun z => tupleCount z = tupleCount v), G w z) =
            ∑ z ∈ univ.filter (fun z => tupleCount z = tupleCount v),
              ∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u), G w z :=
          Finset.sum_comm
        rw [hcomm_sum]
        have hinner : (∑ z ∈ univ.filter (fun z => tupleCount z = tupleCount v),
            ∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u), G w z) =
            (orbCard v : ℂ) * ∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u), G w v := by
          rw [sum_congr rfl fun z hz => hsum_G_eq z (mem_filter.mp hz).2, sum_const, nsmul_eq_mul]
        rw [hinner]
        simp only [lam]
        ring
      have hRHS : (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u),
            (haarAvgState α ℓ * G) w v) =
          (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u), G w v) * lam u := by
        have hstep : ∀ w : Fin ℓ → α, tupleCount w = tupleCount u →
            (haarAvgState α ℓ * G) w v =
            haarAvgState α ℓ u u *
              ∑ z ∈ univ.filter (fun z => tupleCount z = tupleCount u), G z v := by
          intro w hw
          simp only [Matrix.mul_apply]
          rw [← Finset.sum_subset (filter_subset (fun z => tupleCount z = tupleCount u) univ)]
          · rw [Finset.mul_sum]
            refine sum_congr rfl fun z hz => ?_
            obtain ⟨σ₁, rfl⟩ := (tupleCount_eq_iff_exists_perm w u).mp hw
            obtain ⟨σ₂, rfl⟩ := (tupleCount_eq_iff_exists_perm z u).mp (mem_filter.mp hz).2
            rw [hperm_left, hperm_right]
          · intro z _ hz
            have hne : tupleCount w ≠ tupleCount z := fun h =>
              hz (mem_filter.mpr ⟨mem_univ _, h.symm.trans hw⟩)
            rw [hzero_off w z hne, zero_mul]
        rw [sum_congr rfl fun w hw => hstep w (mem_filter.mp hw).2, sum_const, nsmul_eq_mul]
        simp only [lam, orbCard]
        ring
      rw [hLHS, hRHS] at hsum_eq
      linear_combination -hsum_eq
 -- Now show `∃ s ∈ (0, 1/2], ∑_{w ∈ S_u} G(a, b, s)^{⊗ ℓ}_{w, v} ≠ 0`!
 -- For every `w ∈ S_u`:
 -- - `w` agrees with `v` off `{a, b}` (else `G_{w, v} = 0`).
 -- - Let `d(w) = #{i | w i ≠ v i}`. Since `tupleCount w a = tupleCount v a + 1` and
 -- `tupleCount w b + 1 = tupleCount v b`, we have `d(w) ≥ 1`, and `d(w) = 1` iff
 -- `w i = a, v i = b` at a unique `i` and `w j = v j` elsewhere (in which case
 -- `G_{w, v} = -(s: ℂ) * c^{m}` where `m = #{j ≠ i | v j ∈ {a, b}}` and `c = √(1 - s²)`!).
 -- - Every `w ∈ S_u` with `d(w) ≥ 2` has `‖G_{w, v}‖ ≤ s ^ 2` (at least 2 flips!).
 -- - And `u ∈ S_u` has `d(u) = 1` (since `u i₀ = a` and `v = update u i₀ b`)!
    have hnonzero : ∃ (s : ℝ) (hs : s ^ 2 ≤ 1),
        (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u),
          tensorPowerMatrix (givensUnitary hab s hs) ℓ w v) ≠ 0 := by
 -- Count of `w ∈ S_u` is at most `N:= Fintype.card (Fin ℓ → α)`.
      let N : ℕ := Fintype.card (Fin ℓ → α)
      let s : ℝ := min (1 / 2) ((1 / 2 : ℝ) ^ ℓ / (2 * ((N : ℝ) + 1)))
      have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
      have hs_half : s ≤ 1 / 2 := min_le_left _ _
      have hs_le1 : s ^ 2 ≤ 1 := by nlinarith
      refine ⟨s, hs_le1, ?_⟩
      let c : ℝ := Real.sqrt (1 - s ^ 2)
      have hc_ge : (1 / 2 : ℝ) ≤ c := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hc_le1 : c ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by nlinarith)
 -- Split `S_u` into `d(w) = 1` (nonempty: contains `u`) and `d(w) ≥ 2`.
 -- Actually, every `w ∈ S_u` has real `G_{w, v}`!
      have hprod_le : ∀ (s : Finset (Fin ℓ)) (f g : Fin ℓ → ℝ),
          (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
        intro s f g hf hfg
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx, Finset.prod_insert hx]
          exact mul_le_mul (hfg x (mem_insert_self x s))
            (ih (fun i hi => hf i (mem_insert_of_mem hi))
              (fun i hi => hfg i (mem_insert_of_mem hi)))
            (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
            ((hf x (mem_insert_self x s)).trans (hfg x (mem_insert_self x s)))
      have hreal : ∀ w : Fin ℓ → α,
          ∃ r : ℝ, tensorPowerMatrix (givensUnitary hab s hs_le1) ℓ w v = (r : ℂ) ∧
            (w = u → r ≤ -((1 / 2 : ℝ) ^ ℓ * s)) ∧
            (w ∈ univ.filter (fun w => tupleCount w = tupleCount u) →
              r ≤ if #{i : Fin ℓ | w i ≠ v i} = 1 then 0 else s ^ 2) := by
        intro w
        let entry : Fin ℓ → ℝ := fun i =>
          if w i = a ∧ v i = a then c
          else if w i = a ∧ v i = b then -s
          else if w i = b ∧ v i = a then s
          else if w i = b ∧ v i = b then c
          else if w i = v i then 1 else 0
        have hent : tensorPowerMatrix (givensUnitary hab s hs_le1) ℓ w v =
            ((∏ i : Fin ℓ, entry i : ℝ) : ℂ) := by
          simp only [tensorPowerMatrix, Matrix.of_apply, givensUnitary]
          push_cast
          refine prod_congr rfl fun i _ => ?_
          simp only [entry, c]
          split_ifs <;> simp
        refine ⟨∏ i : Fin ℓ, entry i, hent, ?_, ?_⟩
        · intro hwu
          have hprod : ∏ i : Fin ℓ, entry i = -s * ∏ j ∈ univ.erase i₀, entry j := by
            rw [← Finset.mul_prod_erase univ entry (mem_univ i₀)]
            have hi0 : entry i₀ = -s := by
              simp [entry, hwu, hui₀, hv, hab.symm]
            rw [hi0]
          have hrest_ge : (1 / 2 : ℝ) ^ ℓ ≤ ∏ j ∈ univ.erase i₀, entry j := by
            have hge : ∀ j ∈ univ.erase i₀, (1 / 2 : ℝ) ≤ entry j := fun j hj => by
              have hne : j ≠ i₀ := (mem_erase.mp hj).1
              have hvj : v j = u j := by simp [hv, hne]
              simp only [entry, hwu, hvj]
              by_cases h1 : u j = a
              · simp only [h1, and_self, ↓reduceIte]; exact hc_ge
              · by_cases h2 : u j = b
                · simp only [h2, hab.symm, and_self, false_and, ↓reduceIte]; exact hc_ge
                · simp only [h1, h2, false_and, ↓reduceIte]; norm_num
            calc (1 / 2 : ℝ) ^ ℓ ≤ (1 / 2 : ℝ) ^ (univ.erase i₀).card := by
                  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
                  simp
              _ = ∏ _j ∈ univ.erase i₀, (1 / 2 : ℝ) := by simp
              _ ≤ ∏ j ∈ univ.erase i₀, entry j :=
                  hprod_le _ _ _ (fun _ _ => by norm_num) hge
          rw [hprod]
          nlinarith
        · intro hw
          have hw_tc : tupleCount w = tupleCount u := (mem_filter.mp hw).2
          have hdis : ∀ i : Fin ℓ, w i ≠ v i → |entry i| ≤ s := fun i hi => by
            simp only [entry]
            split_ifs with h1 h2 h3 h4
            · exact absurd (h1.1.trans h1.2.symm) hi
            · simp [abs_of_pos hs_pos]
            · simp [abs_of_pos hs_pos]
            · exact absurd (h4.1.trans h4.2.symm) hi
            · simp [hs_pos.le]
          have hsame : ∀ i : Fin ℓ, w i = v i → 0 ≤ entry i ∧ entry i ≤ 1 := fun i hi => by
            simp only [entry, hi]
            split_ifs with h1 h2 h3 h4
            · exact ⟨by linarith, hc_le1⟩
            · exact absurd (h2.1.symm.trans h2.2) hab
            · exact absurd (h3.1.symm.trans h3.2) hab.symm
            · exact ⟨by linarith, hc_le1⟩
            · exact ⟨by norm_num, le_rfl⟩
 -- Check the two cases on `#{i | w i ≠ v i}`:
          by_cases hd1 : #{i : Fin ℓ | w i ≠ v i} = 1
          · simp only [hd1, ↓reduceIte]
            obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp hd1
            have hmem1 : i₁ ∈ univ.filter (fun i : Fin ℓ => w i ≠ v i) := by
              rw [hi₁]; exact mem_singleton_self i₁
            have hneq1 : w i₁ ≠ v i₁ := (mem_filter.mp hmem1).2
 -- Since `w` and `v` differ only at `i₁` and `tupleCount w a = tupleCount v a + 1`:
            have hw_a : tupleCount w a = tupleCount v a + 1 := by
              rw [hw_tc]
              have hfa : (univ.filter fun i : Fin ℓ => u i = a) =
                  insert i₀ (univ.filter fun i : Fin ℓ => v i = a) := by
                ext i
                simp only [mem_filter, mem_univ, true_and, mem_insert, hv]
                by_cases hi : i = i₀
                · subst hi; simp [hui₀, hab.symm]
                · simp [hi]
              have hnot : i₀ ∉ univ.filter (fun i : Fin ℓ => v i = a) := by
                simp [hv, hab.symm]
              simp only [tupleCount, hfa, Finset.card_insert_of_notMem hnot]
            have hwa1 : w i₁ = a ∧ v i₁ = b := by
              by_contra hnot
 -- If `w i₁ ≠ a`, then `tupleCount w a ≤ tupleCount v a`, contradicting `hw_a`!
              have hwa_eq : w i₁ = a := by
                by_contra hna
                have hsub : (univ.filter fun i : Fin ℓ => w i = a) ⊆
                    (univ.filter fun i : Fin ℓ => v i = a) := by
                  intro j hj
                  have hwja : w j = a := (mem_filter.mp hj).2
                  have hji : j ≠ i₁ := fun h => hna (h ▸ hwja)
                  have heq : w j = v j := by
                    by_contra hne
                    have hjm : j ∈ univ.filter (fun i : Fin ℓ => w i ≠ v i) :=
                      mem_filter.mpr ⟨mem_univ _, hne⟩
                    rw [hi₁, mem_singleton] at hjm
                    exact hji hjm
                  exact mem_filter.mpr ⟨mem_univ _, heq ▸ hwja⟩
                have hle := Finset.card_le_card hsub
                change tupleCount w a ≤ tupleCount v a at hle
                omega
              have hvb_eq : v i₁ = b := by
                have hvb : tupleCount v b = tupleCount w b + 1 := by
                  rw [hw_tc]
                  have hfb : (univ.filter fun i : Fin ℓ => v i = b) =
                      insert i₀ (univ.filter fun i : Fin ℓ => u i = b) := by
                    ext i
                    simp only [mem_filter, mem_univ, true_and, mem_insert, hv]
                    by_cases hi : i = i₀
                    · subst hi; simp [hui₀, hab]
                    · simp [hi]
                  have hnotb : i₀ ∉ univ.filter (fun i : Fin ℓ => u i = b) := by
                    simp [hui₀, hab]
                  simp only [tupleCount, hfb, Finset.card_insert_of_notMem hnotb]
                by_contra hnb
                have hsub : (univ.filter fun i : Fin ℓ => v i = b) ⊆
                    (univ.filter fun i : Fin ℓ => w i = b) := by
                  intro j hj
                  have hvjb : v j = b := (mem_filter.mp hj).2
                  have hji : j ≠ i₁ := fun h => hnb (h ▸ hvjb)
                  have heq : w j = v j := by
                    by_contra hne
                    have hjm : j ∈ univ.filter (fun i : Fin ℓ => w i ≠ v i) :=
                      mem_filter.mpr ⟨mem_univ _, hne⟩
                    rw [hi₁, mem_singleton] at hjm
                    exact hji hjm
                  exact mem_filter.mpr ⟨mem_univ _, heq.symm ▸ hvjb⟩
                have hle := Finset.card_le_card hsub
                change tupleCount v b ≤ tupleCount w b at hle
                omega
              exact hnot ⟨hwa_eq, hvb_eq⟩
            rw [← Finset.mul_prod_erase univ entry (mem_univ i₁)]
            have he1 : entry i₁ = -s := by simp [entry, hwa1.1, hwa1.2, hab.symm]
            have hrest_nn : 0 ≤ ∏ j ∈ univ.erase i₁, entry j := by
              refine Finset.prod_nonneg fun j hj => ?_
              have hji : j ≠ i₁ := (mem_erase.mp hj).1
              have heq : w j = v j := by
                by_contra hne
                have hjm : j ∈ univ.filter (fun i : Fin ℓ => w i ≠ v i) :=
                  mem_filter.mpr ⟨mem_univ _, hne⟩
                rw [hi₁, mem_singleton] at hjm
                exact hji hjm
              exact (hsame j heq).1
            rw [he1]
            nlinarith
          · simp only [hd1, ↓reduceIte]
 -- Since `w ≠ v` (as `tupleCount w = tupleCount u ≠ tupleCount v`), `#{i | w i ≠ v i} ≥
 -- 2`!
            have hd0 : #{i : Fin ℓ | w i ≠ v i} ≠ 0 := by
              intro h0
              have hemp := Finset.card_eq_zero.mp h0
              have hwv : w = v := by
                ext i; by_contra hne
                have : i ∈ univ.filter (fun i : Fin ℓ => w i ≠ v i) :=
                  mem_filter.mpr ⟨mem_univ _, hne⟩
                simp [hemp] at this
              have h1 : tupleCount w a = tupleCount v a + 1 := by
                rw [hw_tc]
                have hfa : (univ.filter fun i : Fin ℓ => u i = a) =
                    insert i₀ (univ.filter fun i : Fin ℓ => v i = a) := by
                  ext i
                  simp only [mem_filter, mem_univ, true_and, mem_insert, hv]
                  by_cases hi : i = i₀
                  · subst hi; simp [hui₀, hab.symm]
                  · simp [hi]
                have hnot : i₀ ∉ univ.filter (fun i : Fin ℓ => v i = a) := by
                  simp [hv, hab.symm]
                simp only [tupleCount, hfa, Finset.card_insert_of_notMem hnot]
              rw [hwv] at h1
              omega
            have hd_ge2 : 2 ≤ #{i : Fin ℓ | w i ≠ v i} := by omega
            have hprod_le : |∏ i : Fin ℓ, entry i| ≤ s ^ 2 := by
              rw [Finset.abs_prod]
 -- Pick 2 distinct indices `i₁, i₂` with `w i ≠ v i`.
              obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ :=
                Finset.one_lt_card.mp (by omega : 1 < #{i : Fin ℓ | w i ≠ v i})
              have hpair : ({i₁, i₂} : Finset (Fin ℓ)) ⊆ univ := subset_univ _
              rw [← Finset.prod_sdiff hpair, Finset.prod_pair hne12, mul_comm]
              have h1 := hdis i₁ (mem_filter.mp hi₁).2
              have h2 := hdis i₂ (mem_filter.mp hi₂).2
              have hrest : ∏ i ∈ univ \ {i₁, i₂}, |entry i| ≤ 1 := by
                calc ∏ i ∈ univ \ {i₁, i₂}, |entry i|
                    ≤ ∏ _i ∈ univ \ {i₁, i₂}, (1 : ℝ) :=
                      hprod_le _ _ _ (fun _ _ => abs_nonneg _) fun i _ => by
                        by_cases hwi : w i = v i
                        · rw [abs_of_nonneg (hsame i hwi).1]; exact (hsame i hwi).2
                        · exact (hdis i hwi).trans (by linarith)
                  _ = 1 := by simp
              calc |entry i₁| * |entry i₂| * ∏ i ∈ univ \ {i₁, i₂}, |entry i|
                  ≤ s * s * 1 := by
                    refine mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hs_pos.le) hrest
                      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
                _ = s ^ 2 := by ring
            exact (le_abs_self _).trans hprod_le
      choose r hr_eq hr_u hr_bound using hreal
 -- Sum `r w` over `w ∈ S_u` is strictly negative!
      have hsum_neg : ∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u), r w < 0 := by
        have hu_mem : u ∈ univ.filter (fun w => tupleCount w = tupleCount u) :=
          mem_filter.mpr ⟨mem_univ _, rfl⟩
        rw [← Finset.add_sum_erase _ _ hu_mem]
        have hrest_le :
            ∑ w ∈ (univ.filter (fun w => tupleCount w = tupleCount u)).erase u, r w ≤
              (N : ℝ) * s ^ 2 := by
          calc ∑ w ∈ (univ.filter (fun w => tupleCount w = tupleCount u)).erase u, r w
              ≤ ∑ _w ∈ (univ.filter (fun w => tupleCount w = tupleCount u)).erase u, s ^ 2 := by
                refine sum_le_sum fun w hw => ?_
                have hle := hr_bound w (mem_erase.mp hw).2
                split_ifs at hle
                · exact hle.trans (sq_nonneg s)
                · exact hle
            _ = (((univ.filter (fun w => tupleCount w =
              tupleCount u)).erase u).card : ℝ) * s ^ 2 := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ (N : ℝ) * s ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
                exact_mod_cast (Finset.card_le_univ _ : _ ≤ Fintype.card (Fin ℓ → α))
        have hu_le : r u ≤ -((1 / 2 : ℝ) ^ ℓ * s) := hr_u u rfl
        have hs_small : (N : ℝ) * s ^ 2 < (1 / 2 : ℝ) ^ ℓ * s := by
          have hs_ub : s ≤ (1 / 2 : ℝ) ^ ℓ / (2 * ((N : ℝ) + 1)) := min_le_right _ _
          have hNs : (N : ℝ) * s < (1 / 2 : ℝ) ^ ℓ := by
            calc (N : ℝ) * s ≤ (N : ℝ) * ((1 / 2 : ℝ) ^ ℓ / (2 * ((N : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_left hs_ub (Nat.cast_nonneg N)
              _ = ((N : ℝ) / (2 * ((N : ℝ) + 1))) * (1 / 2 : ℝ) ^ ℓ := by ring
              _ < 1 * (1 / 2 : ℝ) ^ ℓ := by
                  refine mul_lt_mul_of_pos_right ?_ (by positivity)
                  rw [div_lt_one (by positivity)]
                  linarith [Nat.cast_nonneg (α := ℝ) N]
              _ = (1 / 2 : ℝ) ^ ℓ := one_mul _
          nlinarith
        linarith
      intro hzero
      have hsum_c : (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u),
          tensorPowerMatrix (givensUnitary hab s hs_le1) ℓ w v) =
          ((∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u), r w : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact sum_congr rfl fun w _ => hr_eq w
      rw [hsum_c] at hzero
      have h0 : (∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u), r w) = 0 := by
        exact_mod_cast hzero
      linarith
    obtain ⟨s, hs, hnz⟩ := hnonzero
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hcoeff s hs)).resolve_left hnz)
 -- Step 4: By induction on the Hamming distance `#{i | u i ≠ v i}`, `lam u = lam v` for ALL `u,
 -- v`!
  have hlam_all : ∀ u v : Fin ℓ → α, lam u = lam v := by
    suffices h : ∀ (d : ℕ) (u v : Fin ℓ → α), #{i : Fin ℓ | u i ≠ v i} ≤ d → lam u = lam v by
      intro u v
      have hcard := Finset.card_le_univ (univ.filter fun i : Fin ℓ => u i ≠ v i)
      rw [Fintype.card_fin] at hcard
      exact h ℓ u v hcard
    intro d
    induction d with
    | zero =>
      intro u v hd
      have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
      have huv : u = v := by
        ext i; by_contra hne
        have : i ∈ univ.filter (fun i : Fin ℓ => u i ≠ v i) := mem_filter.mpr ⟨mem_univ _, hne⟩
        simp [h0] at this
      rw [huv]
    | succ d ih =>
      intro u v hd
      by_cases huv : u = v
      · rw [huv]
      · have hex : ∃ i₀ : Fin ℓ, u i₀ ≠ v i₀ := by
          by_contra h; push Not at h; exact huv (funext h)
        obtain ⟨i₀, hi₀⟩ := hex
        let w : Fin ℓ → α := Function.update u i₀ (v i₀)
        have hstep1 : lam u = lam w := hlam_step u w (u i₀) (v i₀) i₀ hi₀ rfl rfl
        have hlt : #{i : Fin ℓ | w i ≠ v i} ≤ d := by
          have hsub : (univ.filter fun i : Fin ℓ => w i ≠ v i) =
              (univ.filter fun i : Fin ℓ => u i ≠ v i).erase i₀ := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_erase, w]
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [hi]
          have hmem : i₀ ∈ univ.filter (fun i : Fin ℓ => u i ≠ v i) :=
            mem_filter.mpr ⟨mem_univ _, hi₀⟩
          rw [hsub, Finset.card_erase_of_mem hmem]
          omega
        exact hstep1.trans (ih w v hlt)
 -- Step 5: Compute the constant `c₀ = lam u` from `trace = 1`.
  let u₀ : Fin ℓ → α := fun _ => Classical.arbitrary α
  have havg_eq : haarAvgState α ℓ = lam u₀ • symProj α ℓ := by
    ext u v
    simp only [Matrix.smul_apply, smul_eq_mul, symProj_apply]
    by_cases htc : tupleCount u = tupleCount v
    · -- `u` and `v` are in the same orbit of size `orbCard u`:
 -- `symProj α ℓ u v = (#{σ | u = v ∘ σ}) / ℓ! = 1 / orbCard u`!
      have hsym_val : (symProj α ℓ u v) = ((orbCard u : ℝ) : ℂ)⁻¹ := by
        obtain ⟨σ₀, hσ₀⟩ := (tupleCount_eq_iff_exists_perm u v).mp htc
        have hsum_sym : ∑ w ∈ univ.filter (fun w => tupleCount w = tupleCount u),
            symProj α ℓ w u = 1 := by
          have h1 : ∀ w, tupleCount w ≠ tupleCount u → symProj α ℓ w u = 0 := fun w hw => by
            simp only [symProj_apply]
            have h0 : ∑ σ : Equiv.Perm (Fin ℓ), (if w = u ∘ σ then (1 : ℂ) else 0) = 0 :=
              sum_eq_zero fun σ _ => by
                have hne : w ≠ u ∘ σ := fun h => hw ((tupleCount_eq_iff_exists_perm w u).mpr ⟨σ, h⟩)
                simp [hne]
            rw [h0, mul_zero]
          have hsum_all : ∑ w : Fin ℓ → α, symProj α ℓ w u = 1 := by
            simp only [symProj_apply, ← Finset.mul_sum]
            rw [Finset.sum_comm]
            have hper : ∀ σ : Equiv.Perm (Fin ℓ),
                (∑ w : Fin ℓ → α, if w = u ∘ σ then (1 : ℂ) else 0) = 1 := fun σ => by
              simp
            simp_rw [hper, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
              mul_one]
            have hfac : ((Nat.factorial ℓ : ℝ) : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
            have hcast : ((Nat.factorial ℓ : ℕ) : ℂ) = ((Nat.factorial ℓ : ℝ) : ℂ) := by norm_cast
            rw [hcast, inv_mul_cancel₀ hfac]
          rw [← hsum_all]
          exact Finset.sum_subset (filter_subset _ _) fun w _ hw =>
            h1 w (fun h => hw (mem_filter.mpr ⟨mem_univ _, h⟩))
        have hconst_sym : ∀ w ∈ univ.filter (fun w => tupleCount w = tupleCount u),
            symProj α ℓ w u = symProj α ℓ u v := by
          intro w hw
          obtain ⟨σ₁, rfl⟩ := (tupleCount_eq_iff_exists_perm w u).mp (mem_filter.mp hw).2
          rw [symProj_apply_comp_left]
          have hH := symProj_conjTranspose α ℓ
          have h1 := congrFun (congrFun hH u) v
          have h2 := congrFun (congrFun hH u) u
          simp only [Matrix.conjTranspose_apply] at h1 h2
          have hvu : symProj α ℓ v u = symProj α ℓ u u := by
            have hv_eq : v = u ∘ ⇑(σ₀⁻¹ : Equiv.Perm (Fin ℓ)) := by
              ext i; rw [hσ₀]; simp [Function.comp_apply]
            rw [hv_eq, symProj_apply_comp_left]
          have hstar_sym : ∀ x y : Fin ℓ → α, star (symProj α ℓ x y) = symProj α ℓ x y :=
            fun x y => by
            simp [symProj_apply]
          rw [← h1, hstar_sym, hvu]
        rw [sum_congr rfl hconst_sym, sum_const, nsmul_eq_mul] at hsum_sym
        have hcast : ((orbCard u : ℕ) : ℂ) = ((orbCard u : ℝ) : ℂ) := by norm_cast
        change (orbCard u : ℂ) * symProj α ℓ u v = 1 at hsum_sym
        rw [hcast] at hsum_sym
        exact eq_inv_of_mul_eq_one_right hsum_sym
      have huv_eq : haarAvgState α ℓ u v = haarAvgState α ℓ u u := by
        obtain ⟨σ, rfl⟩ := (tupleCount_eq_iff_exists_perm u v).mp htc
        rw [hperm_right]
      have hlam_eq : lam u₀ = (orbCard u : ℂ) * haarAvgState α ℓ u u := hlam_all u₀ u
      rw [huv_eq, hlam_eq]
      simp only [symProj_apply] at hsym_val
      rw [hsym_val]
      have horb_ne : ((orbCard u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (horb_pos u).ne'
      have hcast : ((orbCard u : ℕ) : ℂ) = ((orbCard u : ℝ) : ℂ) := by norm_cast
      rw [hcast]
      field_simp [horb_ne]
    · rw [hzero_off u v htc]
      have hsym0 : symProj α ℓ u v = 0 := by
        simp only [symProj_apply]
        have h0 : ∑ σ : Equiv.Perm (Fin ℓ), (if u = v ∘ σ then (1 : ℂ) else 0) = 0 :=
          sum_eq_zero fun σ _ => by
            have hne : u ≠ v ∘ σ := fun h => htc ((tupleCount_eq_iff_exists_perm u v).mpr ⟨σ, h⟩)
            simp [hne]
        rw [h0, mul_zero]
      simp only [symProj_apply] at hsym0
      rw [hsym0, mul_zero]
 -- Take trace of `haarAvgState α ℓ = lam u₀ • symProj α ℓ` to find `lam u₀ = (dim Sym^ℓ)⁻¹`.
  have htr := congrArg Matrix.trace havg_eq
  rw [trace_haarAvgState, trace_smul, trace_symProj α ℓ (Or.inl inferInstance), smul_eq_mul] at htr
  have hdim_pos : (0 : ℝ) < ((Fintype.card α + ℓ - 1).choose ℓ : ℝ) := by
    have hpos : 0 < (Fintype.card α + ℓ - 1).choose ℓ :=
      Nat.choose_pos (by have := Fintype.card_pos (α := α); omega)
    exact_mod_cast hpos
  have hdim_ne : (((Fintype.card α + ℓ - 1).choose ℓ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hdim_pos.ne'
  have hlam_val : lam u₀ = ((((Fintype.card α + ℓ - 1).choose ℓ : ℝ)⁻¹ : ℝ) : ℂ) := by
    have h1 : lam u₀ = (((Fintype.card α + ℓ - 1).choose ℓ : ℝ) : ℂ)⁻¹ :=
      eq_inv_of_mul_eq_one_left htr.symm
    simpa [Complex.ofReal_inv] using h1
  rw [havg_eq, hlam_val]

/-! ### Optimal No-Cloning Theorem -/

/-- **Optimal universal quantum cloning bound**:
for any CPTP Kraus channel `Φ` mapping `ℓ` copies of a Haar random state over `ℂ^α` (`D = |α|`)
to `ℓ + 1` copies, the expected cloning fidelity is at most
`dim(Sym^ℓ) / dim(Sym^{ℓ+1}) = (ℓ + 1) / (D + ℓ)`. -/
theorem optimal_cloning_bound [Nonempty α] (ℓ : ℕ) {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin (ℓ + 1) → α) (Fin ℓ → α) ℂ)
    (hK : ∑ a : ι, (K a)ᴴ * K a = 1) :
    ∫ ψ, ((pureState (tensorPower ψ (ℓ + 1))) *
      (∑ a : ι, K a * pureState (tensorPower ψ ℓ) * (K a)ᴴ)).trace.re ∂(haarState α) ≤
      ((ℓ : ℝ) + 1) / ((Fintype.card α : ℝ) + (ℓ : ℝ)) := by
  have := isProbabilityMeasure_haarState α
  let M : Matrix (Fin (ℓ + 1) → α) (Fin (ℓ + 1) → α) ℂ :=
    ∑ a : ι, K a * symProj α ℓ * (K a)ᴴ
  have hM_psd : M.PosSemidef := by
    refine Matrix.posSemidef_sum univ fun a _ => ?_
    simpa only [Matrix.mul_assoc] using (posSemidef_symProj α ℓ).mul_mul_conjTranspose_same (K a)
  have htrace_pure_psd : ∀ (v : EuclideanSpace ℂ (Fin (ℓ + 1) → α))
      {A : Matrix (Fin (ℓ + 1) → α) (Fin (ℓ + 1) → α) ℂ},
      A.PosSemidef → 0 ≤ (pureState v * A).trace.re := by
    intro v A hA
    have hnn := hA.2 (Finsupp.equivFunOnFinite.symm v.ofLp)
    have hinner : ∀ (i : Fin (ℓ + 1) → α) (xi : ℂ),
        (Finsupp.equivFunOnFinite.symm v.ofLp).sum (fun j xj => star xi * A i j * xj) =
          ∑ j : Fin (ℓ + 1) → α, star xi * A i j * v.ofLp j := fun i xi => by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp
    have houter : ∀ x : Fin (ℓ + 1) → α,
        (Finsupp.equivFunOnFinite.symm v.ofLp) x = v.ofLp x := fun _ => rfl
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hnn
    simp_rw [hinner, houter] at hnn
    have htr2 : (pureState v * A).trace =
        ∑ j : Fin (ℓ + 1) → α, ∑ i : Fin (ℓ + 1) → α, star (v.ofLp j) * A j i * v.ofLp i := by
      rw [Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, pureState_apply]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    rw [htr2]
    exact (Complex.nonneg_iff.mp hnn).1
 -- Step 1: Pointwise bound on unit vectors (a.e. under `haarState α`).
  have hae_unit : ∀ᵐ ψ ∂(haarState α), ‖ψ‖ = 1 := by
    rw [haarState, ae_map_iff (continuous_unitaryToState (α := α)).aemeasurable
      (isClosed_eq continuous_norm continuous_const).measurableSet]
    exact ae_of_all _ norm_unitaryToState
  have hpt : ∀ᵐ ψ ∂(haarState α),
      ((pureState (tensorPower ψ (ℓ + 1))) *
        (∑ a : ι, K a * pureState (tensorPower ψ ℓ) * (K a)ᴴ)).trace.re ≤
      ((pureState (tensorPower ψ (ℓ + 1))) * M).trace.re := by
    refine hae_unit.mono fun ψ hψ => ?_
    have hdiff_psd : (M - ∑ a : ι, K a * pureState (tensorPower ψ ℓ) * (K a)ᴴ).PosSemidef := by
      have heq : M - ∑ a : ι, K a * pureState (tensorPower ψ ℓ) * (K a)ᴴ =
          ∑ a : ι, K a * (symProj α ℓ - pureState (tensorPower ψ ℓ)) * (K a)ᴴ := by
        simp only [M, ← Finset.sum_sub_distrib, Matrix.mul_sub, Matrix.sub_mul]
      rw [heq]
      refine Matrix.posSemidef_sum univ fun a _ => ?_
      simpa only [Matrix.mul_assoc] using
        (posSemidef_symProj_sub_pureState_tensorPower hψ ℓ).mul_mul_conjTranspose_same (K a)
    have hnn := htrace_pure_psd (tensorPower ψ (ℓ + 1)) hdiff_psd
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hnn
    linarith
 -- Step 2: Integrability of LHS and RHS.
  have hint_pure := integrable_pureState_tensorPower (α := α)
  have hint_lhs : Integrable (fun ψ : EuclideanSpace ℂ α =>
      ((pureState (tensorPower ψ (ℓ + 1))) *
        (∑ a : ι, K a * pureState (tensorPower ψ ℓ) * (K a)ᴴ)).trace.re) (haarState α) := by
    have hcont : Continuous (fun ψ : EuclideanSpace ℂ α =>
        ((pureState (tensorPower ψ (ℓ + 1))) *
          (∑ a : ι, K a * pureState (tensorPower ψ ℓ) * (K a)ᴴ)).trace.re) := by
      refine Complex.continuous_re.comp ?_
      have hterm : ∀ (u v : Fin (ℓ + 1) → α) (a : ι) (w z : Fin ℓ → α),
          Continuous (fun ψ : EuclideanSpace ℂ α =>
            K a v z * pureState (tensorPower ψ ℓ) z w * (K a)ᴴ w u) := fun u v a w z =>
        (continuous_const.mul (continuous_pureState_tensorPower ℓ z w)).mul continuous_const
      rw [show (fun ψ : EuclideanSpace ℂ α => ((pureState (tensorPower ψ (ℓ + 1))) *
          (∑ a : ι, K a * pureState (tensorPower ψ ℓ) * (K a)ᴴ)).trace) =
        fun ψ => ∑ u : Fin (ℓ + 1) → α, ∑ v : Fin (ℓ + 1) → α,
          pureState (tensorPower ψ (ℓ + 1)) u v *
            ∑ a : ι, ∑ w : Fin ℓ → α, (∑ z : Fin ℓ → α,
              K a v z * pureState (tensorPower ψ ℓ) z w) * (K a)ᴴ w u by
          ext ψ; simp [Matrix.trace, Matrix.mul_apply, Matrix.sum_apply]]
      exact continuous_finset_sum' univ fun u _ => continuous_finset_sum' univ fun v _ =>
        (continuous_pureState_tensorPower (ℓ + 1) u v).mul
          (continuous_finset_sum' univ fun a _ => continuous_finset_sum' univ fun w _ =>
            (continuous_finset_sum' univ fun z _ =>
              continuous_const.mul (continuous_pureState_tensorPower ℓ z w)).mul continuous_const)
 -- Bound on unit sphere:
    have hp_le : ∀ (ψ : EuclideanSpace ℂ α), ‖ψ‖ = 1 →
        ∀ (k : ℕ) (u v : Fin k → α), ‖pureState (tensorPower ψ k) u v‖ ≤ 1 := by
      intro ψ hψ k u v
      have h1 : ∀ a : α, ‖ψ.ofLp a‖ ≤ 1 := fun a => (PiLp.norm_apply_le ψ a).trans_eq hψ
      have hprod1 : ∀ w : Fin k → α, ∏ i : Fin k, ‖ψ.ofLp (w i)‖ ≤ 1 := fun w => by
        have hrec : ∀ s : Finset (Fin k), ∏ i ∈ s, ‖ψ.ofLp (w i)‖ ≤ 1 := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha]
            calc ‖ψ.ofLp (w a)‖ * ∏ i ∈ s, ‖ψ.ofLp (w i)‖
                ≤ 1 * 1 := mul_le_mul (h1 (w a)) ih
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        exact hrec univ
      simp only [pureState_apply, tensorPower_ofLp, norm_mul, norm_star, norm_prod]
      calc (∏ i : Fin k, ‖ψ.ofLp (u i)‖) * (∏ i : Fin k, ‖ψ.ofLp (v i)‖)
          ≤ 1 * 1 := mul_le_mul (hprod1 u) (hprod1 v)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    let B₀ := ∑ u : Fin (ℓ + 1) → α, ∑ v : Fin (ℓ + 1) → α,
      ∑ a : ι, ∑ w : Fin ℓ → α, ∑ z : Fin ℓ → α, ‖K a v z‖ * ‖(K a)ᴴ w u‖
    refine Integrable.of_bound hcont.aestronglyMeasurable B₀ (hae_unit.mono fun ψ hψ => ?_)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
    rw [norm_mul]
    have hinner : ‖∑ a : ι, ∑ w : Fin ℓ → α, (∑ z : Fin ℓ → α,
          K a v z * pureState (tensorPower ψ ℓ) z w) * (K a)ᴴ w u‖ ≤
        ∑ a : ι, ∑ w : Fin ℓ → α, ∑ z : Fin ℓ → α, ‖K a v z‖ * ‖(K a)ᴴ w u‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
      rw [Finset.sum_mul]
      refine sum_le_sum fun z _ => ?_
      rw [norm_mul]
      have hle := mul_le_mul_of_nonneg_left (hp_le ψ hψ ℓ z w) (norm_nonneg (K a v z))
      rw [mul_one] at hle
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    calc ‖pureState (tensorPower ψ (ℓ + 1)) u v‖ *
            ‖∑ a : ι, ∑ w : Fin ℓ → α, (∑ z : Fin ℓ → α,
              K a v z * pureState (tensorPower ψ ℓ) z w) * (K a)ᴴ w u‖
        ≤ 1 * (∑ a : ι, ∑ w : Fin ℓ → α, ∑ z : Fin ℓ → α, ‖K a v z‖ * ‖(K a)ᴴ w u‖) :=
          mul_le_mul (hp_le ψ hψ (ℓ + 1) u v) hinner (norm_nonneg _) zero_le_one
      _ = ∑ a : ι, ∑ w : Fin ℓ → α, ∑ z : Fin ℓ → α, ‖K a v z‖ * ‖(K a)ᴴ w u‖ := one_mul _
  have hint_rhs : Integrable (fun ψ : EuclideanSpace ℂ α =>
      ((pureState (tensorPower ψ (ℓ + 1))) * M).trace.re) (haarState α) := by
    have heq : (fun ψ : EuclideanSpace ℂ α => ((pureState (tensorPower ψ (ℓ + 1))) * M).trace.re) =
        fun ψ => ∑ u : Fin (ℓ + 1) → α, ∑ v : Fin (ℓ + 1) → α,
          (pureState (tensorPower ψ (ℓ + 1)) u v * M v u).re := by
      ext ψ; simp [Matrix.trace, Matrix.mul_apply]
    rw [heq]
    refine integrable_finset_sum' univ fun u _ => integrable_finset_sum' univ fun v _ => ?_
    exact ((hint_pure (ℓ + 1) u v).mul_const (M v u)).re
 -- Step 3: Evaluate RHS integral via `haar_average_pureState_tensorPower`.
  have hRHS_eq : ∫ ψ, ((pureState (tensorPower ψ (ℓ + 1))) * M).trace.re ∂(haarState α) =
      (haarAvgState α (ℓ + 1) * M).trace.re := by
    have heq : (fun ψ : EuclideanSpace ℂ α => ((pureState (tensorPower ψ (ℓ + 1))) * M).trace.re) =
        fun ψ => ∑ u : Fin (ℓ + 1) → α, ∑ v : Fin (ℓ + 1) → α,
          (pureState (tensorPower ψ (ℓ + 1)) u v * M v u).re := by
      ext ψ; simp [Matrix.trace, Matrix.mul_apply]
    have hint_uv : ∀ u v : Fin (ℓ + 1) → α,
        Integrable (fun ψ : EuclideanSpace ℂ α =>
          (pureState (tensorPower ψ (ℓ + 1)) u v * M v u).re) (haarState α) := fun u v =>
      ((hint_pure (ℓ + 1) u v).mul_const (M v u)).re
    rw [heq, integral_finsetSum univ fun u _ => integrable_finset_sum' univ fun v _ => hint_uv u v]
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum univ fun v _ => hint_uv u v]
    refine sum_congr rfl fun v _ => ?_
    have hre : (fun a : EuclideanSpace ℂ α =>
          (pureState (tensorPower a (ℓ + 1)) u v * M v u).re) =
        fun a => Complex.reCLM (pureState (tensorPower a (ℓ + 1)) u v * M v u) := rfl
    rw [hre, ContinuousLinearMap.integral_comp_comm _
      ((hint_pure (ℓ + 1) u v).mul_const (M v u)), integral_mul_const]
    rfl
 -- Step 4: Bound `(haarAvgState α (ℓ + 1) * M).trace.re ≤ dim(Sym^ℓ) / dim(Sym^{ℓ+1})`.
  have hbound : (haarAvgState α (ℓ + 1) * M).trace.re ≤
      ((ℓ : ℝ) + 1) / ((Fintype.card α : ℝ) + (ℓ : ℝ)) := by
    rw [haar_average_pureState_tensorPower (ℓ + 1), Matrix.smul_mul, trace_smul, smul_eq_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have htr_le : (symProj α (ℓ + 1) * M).trace.re ≤ M.trace.re := by
      have hid : (1 - symProj α (ℓ + 1))ᴴ * (1 - symProj α (ℓ + 1)) = 1 - symProj α (ℓ + 1) := by
        rw [conjTranspose_sub, conjTranspose_one, symProj_conjTranspose, sub_mul, mul_sub,
          mul_sub, Matrix.one_mul, Matrix.mul_one, symProj_mul_self, Matrix.one_mul]
        abel
      have hcyc : ((1 - symProj α (ℓ + 1)) * M).trace =
          ((1 - symProj α (ℓ + 1)) * M * (1 - symProj α (ℓ + 1))ᴴ).trace := by
        rw [Matrix.trace_mul_cycle (1 - symProj α (ℓ + 1)) M (1 - symProj α (ℓ + 1))ᴴ, hid]
      have hpsd_prod : ((1 - symProj α (ℓ + 1)) * M * (1 - symProj α (ℓ + 1))ᴴ).PosSemidef := by
        simpa only [Matrix.mul_assoc] using hM_psd.mul_mul_conjTranspose_same (1 - symProj α (ℓ +
          1))
      have hnn := (Complex.nonneg_iff.mp hpsd_prod.trace_nonneg).1
      rw [← hcyc, sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at hnn
      linarith
    have hM_tr : M.trace.re = ((Fintype.card α + ℓ - 1).choose ℓ : ℝ) := by
      have htr : M.trace = (symProj α ℓ).trace := by
        simp only [M, trace_sum]
        have hstep : ∀ a : ι, (K a * symProj α ℓ * (K a)ᴴ).trace =
            ((K a)ᴴ * K a * symProj α ℓ).trace := fun a => by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
        simp_rw [hstep, ← trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]
      rw [htr, trace_symProj α ℓ (Or.inl inferInstance), Complex.ofReal_re]
    have hdim_nn : (0 : ℝ) ≤ (((Fintype.card α + (ℓ + 1) - 1).choose (ℓ + 1) : ℝ))⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    calc (((Fintype.card α + (ℓ + 1) - 1).choose (ℓ + 1) : ℝ))⁻¹ * (symProj α (ℓ + 1) * M).trace.re
        ≤ (((Fintype.card α + (ℓ + 1) - 1).choose (ℓ + 1) : ℝ))⁻¹ *
            ((Fintype.card α + ℓ - 1).choose ℓ : ℝ) := by
          rw [← hM_tr]
          exact mul_le_mul_of_nonneg_left htr_le hdim_nn
      _ = ((ℓ : ℝ) + 1) / ((Fintype.card α : ℝ) + (ℓ : ℝ)) := by
          have hcard : 1 ≤ Fintype.card α := Fintype.card_pos
          have hnat : (Fintype.card α + ℓ) * (Fintype.card α + ℓ - 1).choose ℓ =
              (ℓ + 1) * (Fintype.card α + ℓ).choose (ℓ + 1) := by
            have h := Nat.add_one_mul_choose_eq (Fintype.card α + ℓ - 1) ℓ
            rw [show Fintype.card α + ℓ - 1 + 1 = Fintype.card α + ℓ by omega] at h
            rw [mul_comm (ℓ + 1)]
            exact h
          have hreal : ((Fintype.card α : ℝ) + (ℓ : ℝ)) * ((Fintype.card α + ℓ - 1).choose ℓ : ℝ) =
              ((ℓ : ℝ) + 1) * ((Fintype.card α + ℓ).choose (ℓ + 1) : ℝ) := by
            exact_mod_cast hnat
          have h1 : Fintype.card α + (ℓ + 1) - 1 = Fintype.card α + ℓ := by omega
          rw [h1]
          have hDpos : (0 : ℝ) < (Fintype.card α : ℝ) + (ℓ : ℝ) := by
            have : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
            linarith [Nat.cast_nonneg (α := ℝ) ℓ]
          have hCpos : (0 : ℝ) < ((Fintype.card α + ℓ).choose (ℓ + 1) : ℝ) := by
            exact_mod_cast (Nat.choose_pos (by omega : ℓ + 1 ≤ Fintype.card α + ℓ))
          field_simp [hDpos.ne', hCpos.ne']
          linarith
  exact (integral_mono_ae hint_lhs hint_rhs hpt).trans (hRHS_eq.le.trans hbound)

end HaarAvgProps

end CslibFrontier.Quantum.HaarState

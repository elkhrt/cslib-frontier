module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diamond Norm (Completely Bounded Trace Norm) for Matrix Super-Operators

Defines the diamond norm `‖Φ‖_◇ = sup_{d ≥ 1} sup_{X ≠ 0} ‖(Φ ⊗ id_d)(X)‖₁ / ‖X‖₁` on linear
super-operators `Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ` over finite index types `ι`, and establishes
its core analytic properties:

* `CslibFrontier.Quantum.diamondNorm`: completely bounded trace norm of a super-operator.
* `CslibFrontier.Quantum.re_trace_proj_mul_le_traceNorm`: `Re Tr(Q A) ≤ ‖A‖₁` for every orthogonal
  projection matrix `Q` (`Qᴴ = Q`, `Q * Q = Q`).
* `CslibFrontier.Quantum.diamondNorm_bddAbove`: boundedness above of the defining supremum set for
  every linear super-operator `Φ`.
* `CslibFrontier.Quantum.traceNorm_apply_le_diamondNorm_mul`: `‖Φ(ρ)‖₁ ≤ ‖Φ‖_◇ · ‖ρ‖₁`.
* `CslibFrontier.Quantum.diamondNorm_zero` and `CslibFrontier.Quantum.diamondNorm_nonneg`:
  vanishing on the zero super-operator and non-negativity.
-/

public section

namespace CslibFrontier.Quantum

open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder

/-- The diamond norm `‖Φ‖_◇ = sup_{d ≥ 1} sup_{X ≠ 0} ‖(Φ ⊗ id_d)(X)‖₁ / ‖X‖₁` of a linear
super-operator `Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ`. -/
noncomputable def diamondNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (d : ℕ) (_ : 0 < d) (X : Matrix (ι × Fin d) (ι × Fin d) ℂ),
    X ≠ 0 ∧
    let ΦX : Matrix (ι × Fin d) (ι × Fin d) ℂ :=
      Matrix.of fun p q =>
        Φ (Matrix.of fun i j => X (i, p.2) (j, q.2)) p.1 q.1
    r = ΦX.traceNorm / X.traceNorm}

/-- For an orthogonal projection matrix `Q` (`Qᴴ = Q`, `Q * Q = Q`), `Re Tr(Q A) ≤ ‖A‖₁`. -/
theorem re_trace_proj_mul_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQh : Qᴴ = Q) (hQp : Q * Q = Q) (A : Matrix ι ι ℂ) :
    (Q * A).trace.re ≤ A.traceNorm := by
  let U : Matrix ι ι ℂ := (2 : ℂ) • Q - 1
  have hUh : Uᴴ = U := by
    simp only [U, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hQh,
      Complex.star_def, map_ofNat]
  have hUmem : U ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hUh]
    have h1 : ((2 : ℂ) • Q - 1) * ((2 : ℂ) • Q - 1) =
        (4 : ℂ) • (Q * Q) - (4 : ℂ) • Q + 1 := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul, Matrix.mul_one]
      norm_num
      ext i j; simp; ring
    rw [h1, hQp, sub_self, zero_add]
  have h1mem : (1 : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := (unitaryGroup ι ℂ).one_mem
  have hQeq : Q = ((2 : ℝ)⁻¹) • (1 + U) := by
    ext i j
    simp only [U, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring
  have hA1 : (1 * A).trace.re ≤ A.traceNorm := by
    have h := Matrix.re_trace_conjTranspose_mul_le_traceNorm A 1 h1mem
    simpa only [conjTranspose_one] using h
  have hAU : (U * A).trace.re ≤ A.traceNorm := by
    have h := Matrix.re_trace_conjTranspose_mul_le_traceNorm A U hUmem
    rwa [hUh] at h
  have htr : (Q * A).trace.re = (1 / 2 : ℝ) * ((1 * A).trace.re + (U * A).trace.re) := by
    rw [hQeq, Matrix.smul_mul, add_mul, Matrix.trace_smul, Matrix.trace_add,
      Complex.smul_re, Complex.add_re]
    norm_num
  linarith

private lemma permMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    (Matrix.of fun i j : ι => if i = σ j then (1 : ℂ) else 0) ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ.symm i)]
  · simp only [of_apply, conjTranspose_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases h : i = j
    · subst h; simp
    · have hne : j ≠ i := Ne.symm h
      simp [h, hne]
  · intro k _ hk
    have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
    simp [of_apply, hne]
  · simp

private lemma diagSignMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    (Matrix.of fun i j : ι => if i = j then (if i = a then (1 : ℂ) else ε) else 0) ∈
      unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [of_apply, conjTranspose_apply, ↓reduceIte]
      by_cases hia : i = a
      · simp [hia]
      · rcases hε with rfl | rfl <;> simp [hia]
    · intro k _ hk; simp [of_apply, hk.symm]
    · simp
  · refine (Finset.sum_eq_zero fun k _ => ?_).trans (by simp [hij])
    by_cases hik : i = k
    · subst hik; simp [of_apply, conjTranspose_apply, Ne.symm hij]
    · simp [of_apply, hik]

private lemma kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (hV : V ∈ unitaryGroup κ ℂ) :
    (U ⊗ₖ V) ∈ unitaryGroup (ι × κ) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hU1 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  have hV1 : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hV
  have hKconj : (U ⊗ₖ V)ᴴ = Uᴴ ⊗ₖ Vᴴ := by ext ⟨_, _⟩ ⟨_, _⟩; simp [kroneckerMap_apply]
  rw [hKconj, ← mul_kronecker_mul, hU1, hV1, one_kronecker_one]

private theorem traceNorm_block_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (X : Matrix (ι × Fin d) (ι × Fin d) ℂ) (a b : ι) :
    (Matrix.of fun p q : Fin d => X (a, p) (b, q)).traceNorm ≤ X.traceNorm := by
  let Xab : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun p q => X (a, p) (b, q)
  obtain ⟨U, hU, hUmax, _⟩ := Matrix.traceNorm_eq_max_re_trace Xab
  let P : Matrix ι ι ℂ := Matrix.of fun i j => if i = Equiv.swap a b j then 1 else 0
  let D1 : Matrix ι ι ℂ := Matrix.of fun i j => if i = j then (if i = a then 1 else 1) else 0
  let Dm : Matrix ι ι ℂ := Matrix.of fun i j => if i = j then (if i = a then 1 else -1) else 0
  have hP : P ∈ unitaryGroup ι ℂ := permMatrix_mem_unitaryGroup (Equiv.swap a b)
  have hD1 : D1 ∈ unitaryGroup ι ℂ := diagSignMatrix_mem_unitaryGroup a 1 (Or.inl rfl)
  have hDm : Dm ∈ unitaryGroup ι ℂ := diagSignMatrix_mem_unitaryGroup a (-1) (Or.inr rfl)
  let V1 : Matrix (ι × Fin d) (ι × Fin d) ℂ := (D1 * P) ⊗ₖ U
  let V2 : Matrix (ι × Fin d) (ι × Fin d) ℂ := (Dm * P) ⊗ₖ U
  have hV1 : V1 ∈ unitaryGroup (ι × Fin d) ℂ :=
    kronecker_mem_unitaryGroup ((unitaryGroup ι ℂ).mul_mem hD1 hP) hU
  have hV2 : V2 ∈ unitaryGroup (ι × Fin d) ℂ :=
    kronecker_mem_unitaryGroup ((unitaryGroup ι ℂ).mul_mem hDm hP) hU
  have hEab : ((2 : ℝ)⁻¹) • (D1 * P + Dm * P) = Matrix.single a b (1 : ℂ) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp only [D1, Dm, P, of_apply, ↓reduceIte, Matrix.single, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_ofNat]
      by_cases hia : i = a
      · rw [hia]
        have hsw : (a = Equiv.swap a b j) ↔ j = b := by
          constructor
          · intro h; have := congrArg (Equiv.swap a b) h; simpa using this.symm
          · intro h; subst h; simp
        by_cases hjb : j = b
        · subst hjb; simp only [Equiv.swap_apply_right, ↓reduceIte, and_self, mul_one]; norm_num
        · have hne : a ≠ Equiv.swap a b j := fun h => hjb (hsw.mp h)
          have hjb' : b ≠ j := Ne.symm hjb
          simp [hne, hjb']
      · have hia' : a ≠ i := Ne.symm hia
        simp only [hia, hia', ↓reduceIte, false_and]
        split_ifs <;> ring
    · intro k _ hk; simp [Dm, of_apply, hk.symm]
    · simp
    · intro k _ hk; simp [D1, of_apply, hk.symm]
    · simp
  have havg : ((2 : ℝ)⁻¹) • (V1 + V2) = (Matrix.single a b (1 : ℂ)) ⊗ₖ U := by
    ext ⟨i, p⟩ ⟨j, q⟩
    have hEij := congrFun (congrFun hEab i) j
    simp only [V1, V2, Matrix.smul_apply, Matrix.add_apply, kroneckerMap_apply,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat] at hEij ⊢
    linear_combination U p q * hEij
  have htr_eq : (((Matrix.single a b (1 : ℂ)) ⊗ₖ U)ᴴ * X).trace = (Uᴴ * Xab).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp [conjTranspose_apply, kroneckerMap_apply, Matrix.single, Xab]
      · intro i _ hia
        refine Finset.sum_eq_zero fun p _ => ?_
        simp [conjTranspose_apply, kroneckerMap_apply, Matrix.single, Ne.symm hia]
      · simp
    · intro j _ hjb
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun p _ => ?_
      simp [conjTranspose_apply, kroneckerMap_apply, Matrix.single, Ne.symm hjb]
    · simp
  have h1 := Matrix.re_trace_conjTranspose_mul_le_traceNorm X V1 hV1
  have h2 := Matrix.re_trace_conjTranspose_mul_le_traceNorm X V2 hV2
  have hcomb : (Uᴴ * Xab).trace.re =
      (1 / 2 : ℝ) * ((V1ᴴ * X).trace.re + (V2ᴴ * X).trace.re) := by
    rw [← htr_eq, ← havg, conjTranspose_smul, conjTranspose_add, Matrix.smul_mul, add_mul,
      Matrix.trace_smul, Matrix.trace_add, star_trivial, Complex.smul_re, Complex.add_re]
    norm_num
  rw [← hUmax, hcomb]
  linarith

private theorem traceNorm_single_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (c e : ι) (B : Matrix κ κ ℂ) :
    ((Matrix.single c e (1 : ℂ)) ⊗ₖ B).traceNorm = B.traceNorm := by
  let A : Matrix (ι × κ) (ι × κ) ℂ := (Matrix.single c e (1 : ℂ)) ⊗ₖ B
  have hgram : Aᴴ * A = (Matrix.single e e (1 : ℂ)) ⊗ₖ (Bᴴ * B) := by
    ext ⟨i, p⟩ ⟨j, q⟩
    simp only [A, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
      kroneckerMap_apply, Matrix.single]
    by_cases hie : i = e
    · rw [hie]
      by_cases hje : j = e
      · rw [hje]
        rw [Finset.sum_eq_single c]
        · simp
        · intro k _ hkc
          refine Finset.sum_eq_zero fun r _ => ?_
          simp [Ne.symm hkc]
        · simp
      · refine (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun r _ => ?_).trans
          (by simp [Ne.symm hje])
        simp [Ne.symm hje]
    · refine (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun r _ => ?_).trans
        (by simp [Ne.symm hie])
      simp [Ne.symm hie]
  let H : Matrix κ κ ℂ := CFC.sqrt (Bᴴ * B)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B))
  have hH_sq : H * H = Bᴴ * B :=
    CFC.sqrt_mul_sqrt_self (Bᴴ * B) (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
  let S : Matrix (ι × κ) (ι × κ) ℂ := (Matrix.single e e (1 : ℂ)) ⊗ₖ H
  have hS_psd : S.PosSemidef := by
    have hE_psd : (Matrix.single e e (1 : ℂ) : Matrix ι ι ℂ).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · ext i j; simp only [conjTranspose_apply, Matrix.single]
        by_cases hi : i = e <;> by_cases hj : j = e <;> simp [hi, hj, Ne.symm]
      · intro v
        have hdot : star v ⬝ᵥ (Matrix.single e e (1 : ℂ)).mulVec v =
            star (v e) * v e := by
          simp only [dotProduct, mulVec, Matrix.single]
          rw [Finset.sum_eq_single e]
          · rw [Finset.sum_eq_single e]
            · simp
            · intro j _ hje; simp [Ne.symm hje]
            · simp
          · intro i _ hie; simp [Ne.symm hie]
          · simp
        rw [hdot, mul_comm, Complex.star_def, Complex.mul_conj]
        exact_mod_cast Complex.normSq_nonneg (v e)
    exact hE_psd.kronecker hH_psd
  have hS_sq : S * S = Aᴴ * A := by
    rw [hgram, ← mul_kronecker_mul, hH_sq]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single e]
    · simp only [Matrix.single, of_apply, and_true, true_and]
      by_cases hi : e = i <;> by_cases hj : e = j <;> simp [hi, hj]
    · intro k _ hke; simp [Matrix.single, Ne.symm hke]
    · simp
  have hsqrt : CFC.sqrt (Aᴴ * A) = S :=
    CFC.sqrt_unique hS_sq hS_psd.nonneg
  change (CFC.sqrt (Aᴴ * A)).trace.re = H.trace.re
  rw [hsqrt]
  congr 1
  simp only [S, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.single]
  rw [Finset.sum_eq_single e]
  · simp
  · intro i _ hie; simp [Ne.symm hie]
  · simp

private lemma traceNorm_sum_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    (∑ k ∈ s, f k).traceNorm ≤ ∑ k ∈ s, (f k).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- The set defining `diamondNorm Φ` is bounded above for every linear super-operator `Φ`. -/
theorem diamondNorm_bddAbove {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    BddAbove {r : ℝ | ∃ (d : ℕ) (_ : 0 < d) (X : Matrix (ι × Fin d) (ι × Fin d) ℂ),
      X ≠ 0 ∧
      let ΦX : Matrix (ι × Fin d) (ι × Fin d) ℂ :=
        Matrix.of fun p q => Φ (Matrix.of fun i j => X (i, p.2) (j, q.2)) p.1 q.1
      r = ΦX.traceNorm / X.traceNorm} := by
  let B : ℝ := ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ e : ι, ‖Φ (Matrix.single a b 1) c e‖
  refine ⟨B, ?_⟩
  rintro r ⟨d, _, X, hXne, rfl⟩
  have hXpos : 0 < X.traceNorm :=
    lt_of_le_of_ne (Matrix.traceNorm_nonneg X)
      (Ne.symm fun h => hXne ((Matrix.traceNorm_eq_zero_iff X).mp h))
  rw [div_le_iff₀ hXpos]
  let ΦX : Matrix (ι × Fin d) (ι × Fin d) ℂ :=
    Matrix.of fun p q => Φ (Matrix.of fun i j => X (i, p.2) (j, q.2)) p.1 q.1
  let term : ι → ι → ι → ι → Matrix (ι × Fin d) (ι × Fin d) ℂ := fun a b c e =>
    (Φ (Matrix.single a b 1) c e) •
      ((Matrix.single c e (1 : ℂ)) ⊗ₖ (Matrix.of fun p q : Fin d => X (a, p) (b, q)))
  have hdecomp : ΦX = ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ e : ι, term a b c e := by
    ext ⟨i, p⟩ ⟨j, q⟩
    have hmat : (Matrix.of fun u v : ι => X (u, p) (v, q)) =
        ∑ a : ι, ∑ b : ι, X (a, p) (b, q) • Matrix.single a b (1 : ℂ) := by
      ext u v
      simp only [of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro b _ hbv; simp [hbv]
        · simp
      · intro a _ hau; exact Finset.sum_eq_zero fun b _ => by simp [hau]
      · simp
    simp only [ΦX, term, of_apply, hmat, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, kroneckerMap_apply, Matrix.single]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro e _ hej; simp [hej]
      · simp
    · intro c _ hci; exact Finset.sum_eq_zero fun e _ => by simp [hci]
    · simp
  have htri : ΦX.traceNorm ≤ ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ e : ι, (term a b c e).traceNorm := by
    rw [hdecomp]
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    exact traceNorm_sum_le _ _
  have hterm : ∀ a b c e : ι,
      (term a b c e).traceNorm ≤ ‖Φ (Matrix.single a b 1) c e‖ * X.traceNorm := fun a b c e => by
    simp only [term, Matrix.traceNorm_smul, traceNorm_single_kronecker]
    exact mul_le_mul_of_nonneg_left (traceNorm_block_le X a b) (norm_nonneg _)
  calc ΦX.traceNorm
      ≤ ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ e : ι, (term a b c e).traceNorm := htri
    _ ≤ ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ e : ι,
          ‖Φ (Matrix.single a b 1) c e‖ * X.traceNorm :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ => hterm a b c e
    _ = B * X.traceNorm := by
        simp only [B, Finset.sum_mul]

/-- Trace-norm bound from the diamond norm (`d = 1` specialization):
`‖Φ(ρ)‖₁ ≤ ‖Φ‖_◇ · ‖ρ‖₁`. -/
theorem traceNorm_apply_le_diamondNorm_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (Φ ρ).traceNorm ≤ diamondNorm Φ * ρ.traceNorm := by
  by_cases hρ : ρ = 0
  · subst hρ; simp
  let X : Matrix (ι × Fin 1) (ι × Fin 1) ℂ := Matrix.of fun p q => ρ p.1 q.1
  have hXne : X ≠ 0 := by
    intro h0; apply hρ; ext i j
    have := congrFun (congrFun h0 (i, 0)) (j, 0)
    simpa [X] using this
  have hXnorm : X.traceNorm = ρ.traceNorm := by
    let U : Matrix (ι × Fin 1) (Fin 1 × ι) ℂ :=
      Matrix.of fun p q => if p = (q.2, q.1) then 1 else 0
    have hUiso : Uᴴ * U = 1 := by
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, a)]
      · simp only [U, of_apply, conjTranspose_apply, ↓reduceIte]
        by_cases h : (a, i) = (b, j)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
        · have hne : (i, a) ≠ (j, b) := fun h' => by
            apply h; exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
          simp [h, hne]
      · intro k _ hk; simp [U, of_apply, conjTranspose_apply, hk]
      · simp
    have hXconj : X = U * ((Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℂ)) ⊗ₖ ρ) * Uᴴ := by
      ext ⟨i, p⟩ ⟨j, q⟩
      fin_cases p; fin_cases q
      rw [Matrix.mul_apply, Finset.sum_eq_single (0, j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (0, i)]
        · simp [X, U, kroneckerMap_apply, Matrix.single]
        · intro k _ hk; simp [U, of_apply, show (i, (0 : Fin 1)) ≠ (k.2, k.1) by
            intro h; apply hk; exact Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm]
        · simp
      · intro k _ hk; simp [U, of_apply, conjTranspose_apply,
          show (j, (0 : Fin 1)) ≠ (k.2, k.1) by
            intro h; apply hk; exact Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm]
      · simp
    rw [hXconj, Matrix.traceNorm_isometry_conj hUiso, traceNorm_single_kronecker]
  let ΦX : Matrix (ι × Fin 1) (ι × Fin 1) ℂ :=
    Matrix.of fun p q => Φ (Matrix.of fun i j => X (i, p.2) (j, q.2)) p.1 q.1
  have hΦXnorm : ΦX.traceNorm = (Φ ρ).traceNorm := by
    have hΦXeq : ΦX = Matrix.of fun p q : ι × Fin 1 => (Φ ρ) p.1 q.1 := by
      ext ⟨i, p⟩ ⟨j, q⟩; rfl
    let U : Matrix (ι × Fin 1) (Fin 1 × ι) ℂ :=
      Matrix.of fun p q => if p = (q.2, q.1) then 1 else 0
    have hUiso : Uᴴ * U = 1 := by
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, a)]
      · simp only [U, of_apply, conjTranspose_apply, ↓reduceIte]
        by_cases h : (a, i) = (b, j)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
        · have hne : (i, a) ≠ (j, b) := fun h' => by
            apply h; exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
          simp [h, hne]
      · intro k _ hk; simp [U, of_apply, conjTranspose_apply, hk]
      · simp
    have hconj : ΦX = U * ((Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℂ)) ⊗ₖ Φ ρ) * Uᴴ := by
      rw [hΦXeq]
      ext ⟨i, p⟩ ⟨j, q⟩
      fin_cases p; fin_cases q
      rw [Matrix.mul_apply, Finset.sum_eq_single (0, j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (0, i)]
        · simp [U, kroneckerMap_apply, Matrix.single]
        · intro k _ hk; simp [U, of_apply, show (i, (0 : Fin 1)) ≠ (k.2, k.1) by
            intro h; apply hk; exact Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm]
        · simp
      · intro k _ hk; simp [U, of_apply, conjTranspose_apply,
          show (j, (0 : Fin 1)) ≠ (k.2, k.1) by
            intro h; apply hk; exact Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm]
      · simp
    rw [hconj, Matrix.traceNorm_isometry_conj hUiso, traceNorm_single_kronecker]
  have hmem : ΦX.traceNorm / X.traceNorm ∈
      {r : ℝ | ∃ (d : ℕ) (_ : 0 < d) (Y : Matrix (ι × Fin d) (ι × Fin d) ℂ),
        Y ≠ 0 ∧
        let ΦY : Matrix (ι × Fin d) (ι × Fin d) ℂ :=
          Matrix.of fun p q => Φ (Matrix.of fun i j => Y (i, p.2) (j, q.2)) p.1 q.1
        r = ΦY.traceNorm / Y.traceNorm} :=
    ⟨1, zero_lt_one, X, hXne, rfl⟩
  have hle : ΦX.traceNorm / X.traceNorm ≤ diamondNorm Φ := by
    unfold diamondNorm
    exact le_csSup (diamondNorm_bddAbove Φ) hmem
  rw [hΦXnorm, hXnorm] at hle
  have hρpos : 0 < ρ.traceNorm :=
    lt_of_le_of_ne (Matrix.traceNorm_nonneg ρ)
      (Ne.symm fun h => hρ ((Matrix.traceNorm_eq_zero_iff ρ).mp h))
  exact (div_le_iff₀ hρpos).mp hle

/-- The zero super-operator has diamond norm `0`. -/
theorem diamondNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    diamondNorm (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = 0 := by
  unfold diamondNorm
  have hset : {r : ℝ | ∃ (d : ℕ) (_ : 0 < d) (X : Matrix (ι × Fin d) (ι × Fin d) ℂ),
      X ≠ 0 ∧
      let ΦX : Matrix (ι × Fin d) (ι × Fin d) ℂ :=
        Matrix.of fun p q => (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
          (Matrix.of fun i j => X (i, p.2) (j, q.2)) p.1 q.1
      r = ΦX.traceNorm / X.traceNorm} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, _, X, _, rfl⟩
      have h0 : (Matrix.of fun (p q : ι × Fin d) => (0 : ℂ)) = (0 : Matrix _ _ ℂ) := by
        ext p q; rfl
      change (Matrix.of fun (p q : ι × Fin d) => (0 : ℂ)).traceNorm / X.traceNorm = 0
      rw [h0, Matrix.traceNorm_zero, zero_div]
    · rintro rfl
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      let X : Matrix (ι × Fin 1) (ι × Fin 1) ℂ := Matrix.single (i₀, 0) (i₀, 0) 1
      have hXne : X ≠ 0 := by
        intro h0
        have := congrFun (congrFun h0 (i₀, 0)) (i₀, 0)
        simp [X] at this
      refine ⟨1, zero_lt_one, X, hXne, ?_⟩
      have h0 : (Matrix.of fun (p q : ι × Fin 1) => (0 : ℂ)) = (0 : Matrix _ _ ℂ) := by
        ext p q; rfl
      change (0 : ℝ) = (Matrix.of fun (p q : ι × Fin 1) => (0 : ℂ)).traceNorm / X.traceNorm
      rw [h0, Matrix.traceNorm_zero, zero_div]
  rw [hset, csSup_singleton]

/-- The diamond norm of any linear super-operator on a nonempty index type is non-negative. -/
theorem diamondNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : 0 ≤ diamondNorm Φ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let ρ : Matrix ι ι ℂ := Matrix.single i₀ i₀ 1
  have hρne : ρ ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 i₀) i₀
    simp [ρ] at this
  have hρpos : 0 < ρ.traceNorm :=
    lt_of_le_of_ne (Matrix.traceNorm_nonneg ρ)
      (Ne.symm fun h => hρne ((Matrix.traceNorm_eq_zero_iff ρ).mp h))
  have h1 := traceNorm_apply_le_diamondNorm_mul Φ ρ
  have h2 : 0 ≤ (Φ ρ).traceNorm := Matrix.traceNorm_nonneg _
  nlinarith

end CslibFrontier.Quantum

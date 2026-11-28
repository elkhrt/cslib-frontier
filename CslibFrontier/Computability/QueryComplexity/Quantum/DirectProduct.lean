module
public import CslibFrontier.Foundations.Analysis.VAMarkovInequality
public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Data.Nat.Choose.Basic

/-!
# Quantum Query Direct Product Theorem and Composable Query Unitaries

Symmetrized degree bounds for quantum query algorithms, a composable library of `T`-query
quantum unitaries (`QuantumQueryUnitary`) over `Cslib.Quantum.run`, and the quantum search
direct product theorem bounding the probability of finding `K` marked indices in `T` queries.

## Main definitions

* `QuantumQueryUnitary`: composable `T`-query unitaries with `0`-query isometries, `1`-query
  phase/controlled-XOR queries, sequential composition, adjoint uncomputation, reindexing, and
  controlled execution.

## Main results

* `exists_poly_layerAverage_measureProb`: symmetrized univariate degree-`2T` polynomial for layer
  averages of `T`-query quantum acceptance probabilities.
* `directProduct_verified`: verified `T`-query search direct product bound `δ ≤ (16 T² / N)^K`.
* `directProduct_unverified`, `directProduct_unverified_of_le`: unverified `T`-query search direct
  product bounds `δ ≤ (16 (T + K)² / N)^K` and `δ ≤ (64 T² / N)^K` (for `K ≤ T`).
-/

public section

namespace CslibFrontier.Computability.QueryComplexity.Quantum

open Cslib Cslib.Quantum Cslib.BitString Polynomial Finset CslibFrontier.Foundations.Analysis

/-! ### Symmetrized Query Polynomial -/

/-- Symmetrized query polynomial:
For any `T`-query quantum algorithm `(U, ψ₀)` on `N`-bit inputs and outcome set `S`, there exists
a univariate real polynomial `p` of degree at most `2 * T` such that for every `0 ≤ i ≤ N`,
`p.eval (i : ℝ)` equals the average acceptance probability over all `x : Fin N → Bool` of Hamming
weight `i`. -/
theorem exists_poly_layerAverage_measureProb {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) :
    ∃ p : ℝ[X], p.natDegree ≤ 2 * T ∧
      ∀ i ≤ N, p.eval (i : ℝ) = layerAverage (fun x => measureProb (run U ψ₀ x T) S) i := by
  have hdeg := measureProb_run_mem_lowDegree U ψ₀ T S
  obtain ⟨p, hp, hev⟩ := exists_natDegree_le_eval_eq_layerAverage hdeg
  exact ⟨p, hp, fun i hi => by simpa [Fintype.card_fin] using hev i (by simpa using hi)⟩

/-! ### Composable Quantum Query Unitaries -/

/-- Embed `EuclideanSpace ℂ S` into `State N S` on the `(0, false, ·)` subspace (for `0 < N`). -/
noncomputable def embedQueryZero {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S] :
    EuclideanSpace ℂ S →ₗᵢ[ℂ] State N S where
  toFun ψ := WithLp.toLp 2 fun p => if p.1 = ⟨0, hN⟩ ∧ p.2.1 = false then ψ.ofLp p.2.2 else 0
  map_add' ψ φ := by
    ext ⟨i, b, s⟩; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by
    ext ⟨i, b, s⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun p : Fin N × Bool × S =>
          if p.1 = ⟨0, hN⟩ ∧ p.2.1 = false then ψ.ofLp p.2.2 else 0 : State N S)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single false]
        · simp
        · intro b _ hb; exact Finset.sum_eq_zero fun _ _ => by simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate formula for `embedQueryZero`. -/
theorem embedQueryZero_apply {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (ψ : EuclideanSpace ℂ S) (i : Fin N) (b : Bool) (s : S) :
    (embedQueryZero hN ψ).ofLp (i, b, s) =
      if i = ⟨0, hN⟩ ∧ b = false then ψ.ofLp s else 0 := by
  unfold embedQueryZero; rfl

/-- Measurement probability on the `(0, false, ·)` image equals the probability in `S`. -/
theorem measureProb_embedQueryZero {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S] [DecidableEq S]
    (ψ : EuclideanSpace ℂ S) (A : Finset S) :
    measureProb (embedQueryZero hN ψ)
      (A.image fun s => ((⟨0, hN⟩ : Fin N), false, s)) = measureProb ψ A := by
  have hinj : Function.Injective (fun s : S => ((⟨0, hN⟩ : Fin N), false, s)) :=
    fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2
  rw [measureProb, measureProb, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [embedQueryZero_apply]
  simp

/-- Unitary `T`-query operator on `EuclideanSpace ℂ S`, realized inside `State N S` by a sequence
of `x`-independent unitaries `U_0, …, U_T` interleaved with `phaseOracle x`, preserving the
`(0, false, ·)` ancilla subspace. -/
structure QuantumQueryUnitary (N : ℕ) (hN : 0 < N) (S : Type*) [Fintype S] where
  /-- Number of oracle queries used. -/
  queries : ℕ
  /-- The implemented unitary on `EuclideanSpace ℂ S` as a function of oracle `x`. -/
  eval : (Fin N → Bool) → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S
  /-- Sequence of `x`-independent unitaries realizing `eval x` in `queries` queries. -/
  step : ℕ → State N S ≃ₗᵢ[ℂ] State N S
  /-- Exact agreement with `Cslib.Quantum.run` on the `(0, false, ·)` subspace. -/
  run_embed : ∀ (x : Fin N → Bool) (ψ : EuclideanSpace ℂ S),
    run (fun t => (step t).toLinearIsometry) (embedQueryZero hN ψ) x queries =
      embedQueryZero hN (eval x ψ)

/-- Controlled Hadamard gate acting on the query control bit `b : Bool` of `State N S` whenever
`ctrl s = true`, and as the identity whenever `ctrl s = false`. -/
private noncomputable def condHadamard {N : ℕ} {S : Type*} [Fintype S] (ctrl : S → Bool) :
    State N S ≃ₗᵢ[ℂ] State N S :=
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let fn : State N S → State N S := fun ψ => WithLp.toLp 2 fun p =>
    if ctrl p.2.2 then
      c * (ψ.ofLp (p.1, false, p.2.2) + (if p.2.1 then -1 else 1) * ψ.ofLp (p.1, true, p.2.2))
    else ψ.ofLp p
  have hc2 : c * c = (2 : ℂ)⁻¹ := by
    simp only [c, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  have hinv : ∀ ψ : State N S, fn (fn ψ) = ψ := fun ψ => by
    ext ⟨i, b, s⟩
    by_cases hc : ctrl s
    · simp only [fn, hc, ↓reduceIte, Bool.false_eq_true]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : c * (c * (ψ.ofLp (i, false, s) + 1 * ψ.ofLp (i, true, s)) +
            1 * (c * (ψ.ofLp (i, false, s) + (-1) * ψ.ofLp (i, true, s)))) =
            (c * c) * (2 * ψ.ofLp (i, false, s)) := by ring
        rw [h1, hc2]; ring
      · simp only [↓reduceIte]
        have h1 : c * (c * (ψ.ofLp (i, false, s) + 1 * ψ.ofLp (i, true, s)) +
            (-1) * (c * (ψ.ofLp (i, false, s) + (-1) * ψ.ofLp (i, true, s)))) =
            (c * c) * (2 * ψ.ofLp (i, true, s)) := by ring
        rw [h1, hc2]; ring
    · simp only [fn, hc, Bool.false_eq_true, ↓reduceIte]
  have hnorm : ∀ ψ : State N S, ‖fn ψ‖ = ‖ψ‖ := fun ψ => by
    have hsq : ‖fn ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
        show ∑ x : Bool, ∑ y : S, ‖ψ.ofLp (i, x, y)‖ ^ 2 =
          ∑ y : S, ∑ x : Bool, ‖ψ.ofLp (i, x, y)‖ ^ 2 from Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hc : ctrl s
      · rw [Fintype.sum_bool, Fintype.sum_bool]
        simp only [fn, hc, Bool.false_eq_true, ↓reduceIte,
          norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), c]
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
          Complex.one_im]
        ring
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp only [fn, hc, Bool.false_eq_true, ↓reduceIte]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  { toFun := fn
    invFun := fn
    left_inv := hinv
    right_inv := hinv
    map_add' := fun ψ φ => by
      ext ⟨i, b, s⟩
      by_cases hc : ctrl s
      · simp only [fn, hc, ↓reduceIte, PiLp.add_apply]; ring
      · simp only [fn, hc, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply]
    map_smul' := fun a ψ => by
      ext ⟨i, b, s⟩
      by_cases hc : ctrl s
      · simp only [fn, hc, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      · simp only [fn, hc, Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]
    norm_map' := hnorm }

private theorem condHadamard_phaseOracle_true {N : ℕ} {S : Type*} [Fintype S]
    (ctrl : S → Bool) (x : Fin N → Bool) (ψ : State N S) (i : Fin N) (b : Bool) (s : S)
    (hc : ctrl s = true) :
    (condHadamard ctrl (phaseOracle x (condHadamard ctrl ψ))).ofLp (i, b, s) =
      ψ.ofLp (i, b ^^ x i, s) := by
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hc2 : c * c = (2 : ℂ)⁻¹ := by
    simp only [c, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  change (if ctrl s then c * ((if false && x i then -1 else 1) *
        (if ctrl s then c * (ψ.ofLp (i, false, s) + (if false then -1 else 1) * ψ.ofLp (i, true, s))
          else ψ.ofLp (i, false, s)) +
      (if b then -1 else 1) * ((if true && x i then -1 else 1) *
        (if ctrl s then c * (ψ.ofLp (i, false, s) + (if true then -1 else 1) * ψ.ofLp (i, true, s))
          else ψ.ofLp (i, true, s))))
    else _) = _
  simp only [hc, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_mul]
  cases hb : b <;> cases hx : x i <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.xor_false,
    Bool.xor_true, Bool.not_false, Bool.not_true]
  · calc c * (c * (ψ.ofLp (i, false, s) + ψ.ofLp (i, true, s)) +
          1 * (1 * (c * (ψ.ofLp (i, false, s) + (-1) * ψ.ofLp (i, true, s)))))
        = (c * c) * (2 * ψ.ofLp (i, false, s)) := by ring
      _ = ψ.ofLp (i, false, s) := by rw [hc2]; ring
  · calc c * (c * (ψ.ofLp (i, false, s) + ψ.ofLp (i, true, s)) +
          1 * ((-1) * (c * (ψ.ofLp (i, false, s) + (-1) * ψ.ofLp (i, true, s)))))
        = (c * c) * (2 * ψ.ofLp (i, true, s)) := by ring
      _ = ψ.ofLp (i, true, s) := by rw [hc2]; ring
  · calc c * (c * (ψ.ofLp (i, false, s) + ψ.ofLp (i, true, s)) +
          (-1) * (1 * (c * (ψ.ofLp (i, false, s) + (-1) * ψ.ofLp (i, true, s)))))
        = (c * c) * (2 * ψ.ofLp (i, true, s)) := by ring
      _ = ψ.ofLp (i, true, s) := by rw [hc2]; ring
  · calc c * (c * (ψ.ofLp (i, false, s) + ψ.ofLp (i, true, s)) +
          (-1) * ((-1) * (c * (ψ.ofLp (i, false, s) + (-1) * ψ.ofLp (i, true, s)))))
        = (c * c) * (2 * ψ.ofLp (i, false, s)) := by ring
      _ = ψ.ofLp (i, false, s) := by rw [hc2]; ring

private theorem condHadamard_phaseOracle_false {N : ℕ} {S : Type*} [Fintype S]
    (ctrl : S → Bool) (x : Fin N → Bool) (ψ : State N S) (i : Fin N) (b : Bool) (s : S)
    (hc : ctrl s = false) :
    (condHadamard ctrl (phaseOracle x (condHadamard ctrl ψ))).ofLp (i, b, s) =
      (if b && x i then -1 else 1) * ψ.ofLp (i, b, s) := by
  change (if ctrl s then _ else (if b && x i then -1 else 1) *
    (if ctrl s then _ else ψ.ofLp (i, b, s))) = _
  simp only [hc, Bool.false_eq_true, ↓reduceIte]

private noncomputable abbrev ctrlHadamard {N : ℕ} {S : Type*} [Fintype S] :
    State N S ≃ₗᵢ[ℂ] State N S :=
  condHadamard (fun _ => true)

private theorem ctrlHadamard_phaseOracle_ctrlHadamard {N : ℕ} {S : Type*} [Fintype S]
    (x : Fin N → Bool) (ψ : State N S) (i : Fin N) (b : Bool) (s : S) :
    (ctrlHadamard (phaseOracle x (ctrlHadamard ψ))).ofLp (i, b, s) =
      ψ.ofLp (i, b ^^ x i, s) :=
  condHadamard_phaseOracle_true (fun _ => true) x ψ i b s rfl

/-- Lift a unitary on `EuclideanSpace ℂ S` to `State N S` acting on the `S` register alone. -/
private noncomputable def liftToState {N : ℕ} {S : Type*} [Fintype S]
    (V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) : State N S ≃ₗᵢ[ℂ] State N S where
  toFun ψ := WithLp.toLp 2 fun p =>
    (V (WithLp.toLp 2 fun s => ψ.ofLp (p.1, p.2.1, s))).ofLp p.2.2
  invFun ψ := WithLp.toLp 2 fun p =>
    (V.symm (WithLp.toLp 2 fun s => ψ.ofLp (p.1, p.2.1, s))).ofLp p.2.2
  left_inv ψ := by
    ext ⟨i, b, s⟩
    simp only [WithLp.toLp_ofLp, LinearIsometryEquiv.symm_apply_apply]
  right_inv ψ := by
    ext ⟨i, b, s⟩
    simp only [WithLp.toLp_ofLp, LinearIsometryEquiv.apply_symm_apply]
  map_add' ψ φ := by
    ext ⟨i, b, s⟩
    have h : (WithLp.toLp 2 fun s' => (ψ + φ).ofLp (i, b, s')) =
        WithLp.toLp 2 (fun s' => ψ.ofLp (i, b, s')) +
        WithLp.toLp 2 (fun s' => φ.ofLp (i, b, s')) := by ext; rfl
    change (V (WithLp.toLp 2 fun s' => (ψ + φ).ofLp (i, b, s'))).ofLp s = _
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨i, b, s⟩
    have h : (WithLp.toLp 2 fun s' => (c • ψ).ofLp (i, b, s')) =
        c • WithLp.toLp 2 (fun s' => ψ.ofLp (i, b, s')) := by ext; rfl
    change (V (WithLp.toLp 2 fun s' => (c • ψ).ofLp (i, b, s'))).ofLp s = _
    rw [h, map_smul]; rfl
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun p : Fin N × Bool × S =>
          (V (WithLp.toLp 2 fun s => ψ.ofLp (p.1, p.2.1, s))).ofLp p.2.2 : State N S)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hV := V.norm_map (WithLp.toLp 2 fun s => ψ.ofLp (i, b, s))
      have hsqV := congrArg (· ^ 2) hV
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsqV
      exact hsqV
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem liftToState_embedQueryZero {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (ψ : EuclideanSpace ℂ S) :
    liftToState V (embedQueryZero hN ψ) = embedQueryZero hN (V ψ) := by
  ext ⟨i, b, s⟩
  change (V (WithLp.toLp 2 fun s' => (embedQueryZero hN ψ).ofLp (i, b, s'))).ofLp s = _
  rw [embedQueryZero_apply]
  by_cases h : i = ⟨0, hN⟩ ∧ b = false
  · have heq : (WithLp.toLp 2 fun s' => (embedQueryZero hN ψ).ofLp (i, b, s')) = ψ := by
      ext s'; rw [embedQueryZero_apply]; simp [h]
    rw [heq]; simp [h]
  · have h0 : (WithLp.toLp 2 fun s' => (embedQueryZero hN ψ).ofLp (i, b, s')) = 0 := by
      ext s'; rw [embedQueryZero_apply]; simp [h]
    rw [h0, map_zero]; simp [h]

namespace QuantumQueryUnitary

/-- A `0`-query unitary directly lifts any `x`-independent unitary `V`. -/
noncomputable def ofUnitary {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) : QuantumQueryUnitary N hN S where
  queries := 0
  eval _ := V
  step _ := liftToState V
  run_embed _ ψ := liftToState_embedQueryZero hN V ψ

/-- `ofUnitary` uses `0` queries. -/
@[simp] theorem ofUnitary_queries {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    (ofUnitary hN V).queries = 0 := by unfold ofUnitary; rfl

/-- `ofUnitary` evaluates to `V` on every oracle input. -/
@[simp] theorem ofUnitary_eval {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (x : Fin N → Bool) :
    (ofUnitary hN V).eval x = V := by unfold ofUnitary; rfl

/-- A `0`-query unitary induced by a permutation of basis elements `p : Equiv.Perm S`. -/
noncomputable def ofPerm {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (p : Equiv.Perm S) : QuantumQueryUnitary N hN S :=
  ofUnitary hN (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p)

/-- `ofPerm` uses `0` queries. -/
@[simp] theorem ofPerm_queries {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (p : Equiv.Perm S) : (ofPerm hN p).queries = 0 := by unfold ofPerm ofUnitary; rfl

/-- `ofPerm` evaluates to the basis-permutation isometry `piLpCongrLeft 2 ℂ ℂ p`. -/
@[simp] theorem ofPerm_eval {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (p : Equiv.Perm S) (x : Fin N → Bool) :
    (ofPerm hN p).eval x = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p := by
  unfold ofPerm ofUnitary; rfl

/-- A `1`-query diagonal phase oracle `|s⟩ ↦ (-1)^{ctrl s && x (idx s)} |s⟩`. -/
noncomputable def singlePhase {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (idx : S → Fin N) (ctrl : S → Bool) : QuantumQueryUnitary N hN S :=
  let _ : NeZero N := ⟨hN.ne'⟩
  let route : Equiv.Perm (Fin N × Bool × S) :=
    { toFun p := (p.1 + idx p.2.2, p.2.1 ^^ ctrl p.2.2, p.2.2)
      invFun p := (p.1 - idx p.2.2, p.2.1 ^^ ctrl p.2.2, p.2.2)
      left_inv := fun ⟨i, b, s⟩ => by simp
      right_inv := fun ⟨i, b, s⟩ => by simp }
  let R : State N S ≃ₗᵢ[ℂ] State N S := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ route
  let diag (x : Fin N → Bool) : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S :=
    { toFun ψ := WithLp.toLp 2 fun s => (if ctrl s && x (idx s) then -1 else 1) * ψ.ofLp s
      invFun ψ := WithLp.toLp 2 fun s => (if ctrl s && x (idx s) then -1 else 1) * ψ.ofLp s
      left_inv := fun ψ => by ext s; dsimp only; split_ifs <;> ring
      right_inv := fun ψ => by ext s; dsimp only; split_ifs <;> ring
      map_add' := fun ψ φ => by ext s; simp [mul_add]
      map_smul' := fun c ψ => by ext s; simp [mul_left_comm]
      norm_map' := fun ψ => by
        have hsq : ‖(WithLp.toLp 2 fun s =>
              (if ctrl s && x (idx s) then -1 else 1) * ψ.ofLp s : EuclideanSpace ℂ S)‖ ^ 2 =
            ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [PiLp.toLp_apply, norm_mul]
          split_ifs <;> simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  { queries := 1
    eval := diag
    step t := match t with
      | 0 => R
      | _ => R.symm
    run_embed := fun x ψ => by
      ext ⟨i, b, s⟩
      simp only [run, LinearIsometryEquiv.coe_toLinearIsometry, R,
        LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft'_apply, Equiv.symm_symm, route, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        phaseOracle_apply, add_sub_cancel_right, Bool.xor_assoc, Bool.xor_self, Bool.xor_false,
        embedQueryZero_apply]
      by_cases h : i = ⟨0, hN⟩ ∧ b = false
      · obtain ⟨rfl, rfl⟩ := h
        have h0 : (⟨0, hN⟩ : Fin N) + idx s = idx s := Fin.ext (by simp)
        simp only [h0, Bool.false_xor, and_self, ↓reduceIte]
        rfl
      · simp only [h, ↓reduceIte, mul_zero] }

/-- `singlePhase` uses `1` query. -/
@[simp] theorem singlePhase_queries {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (idx : S → Fin N) (ctrl : S → Bool) :
    (singlePhase hN idx ctrl).queries = 1 := by unfold singlePhase; rfl

/-- Coordinate formula for `singlePhase`. -/
theorem singlePhase_eval_apply {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (idx : S → Fin N) (ctrl : S → Bool) (x : Fin N → Bool) (ψ : EuclideanSpace ℂ S) (s : S) :
    ((singlePhase hN idx ctrl).eval x ψ).ofLp s =
      (if ctrl s && x (idx s) then -1 else 1) * ψ.ofLp s := by
  unfold singlePhase; rfl

/-- A `1`-query controlled bit-XOR oracle on `S`: flips the target bit whenever
`ctrl s && x (idx s)` is `true`, leaving states with `ctrl s = false` unchanged. -/
noncomputable def singleBitXor {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (idx : S → Fin N) (ctrl : S → Bool) (bit : S → Bool) (setBit : S → Bool → S)
    (hbit : ∀ s b, bit (setBit s b) = b)
    (hset_id : ∀ s, setBit s (bit s) = s)
    (hset_set : ∀ s b c, setBit (setBit s b) c = setBit s c)
    (hidx : ∀ s b, idx (setBit s b) = idx s)
    (hctrl : ∀ s b, ctrl (setBit s b) = ctrl s) :
    QuantumQueryUnitary N hN S :=
  let _ : NeZero N := ⟨hN.ne'⟩
  let route : Equiv.Perm (Fin N × Bool × S) :=
    { toFun p := if ctrl p.2.2 then (p.1 + idx p.2.2, bit p.2.2, setBit p.2.2 p.2.1) else p
      invFun p := if ctrl p.2.2 then (p.1 - idx p.2.2, bit p.2.2, setBit p.2.2 p.2.1) else p
      left_inv := fun ⟨i, b, s⟩ => by
        by_cases hc : ctrl s <;> simp [hc, hctrl, hidx, hbit, hset_set, hset_id]
      right_inv := fun ⟨i, b, s⟩ => by
        by_cases hc : ctrl s <;> simp [hc, hctrl, hidx, hbit, hset_set, hset_id] }
  let R : State N S ≃ₗᵢ[ℂ] State N S := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ route
  let xorPerm (x : Fin N → Bool) : Equiv.Perm S :=
    { toFun s := setBit s (bit s ^^ (ctrl s && x (idx s)))
      invFun s := setBit s (bit s ^^ (ctrl s && x (idx s)))
      left_inv := fun s => by simp [hctrl, hbit, hidx, hset_set, hset_id]
      right_inv := fun s => by simp [hctrl, hbit, hidx, hset_set, hset_id] }
  { queries := 1
    eval x := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (xorPerm x)
    step t := match t with
      | 0 => R.trans (condHadamard ctrl)
      | _ => (condHadamard ctrl).trans R.symm
    run_embed := fun x ψ => by
      ext ⟨i, b, s⟩
      simp only [run, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply,
        R, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft'_apply, Equiv.symm_symm, route, Equiv.coe_fn_mk]
      by_cases hc : ctrl s
      · simp only [hc, ↓reduceIte]
        rw [condHadamard_phaseOracle_true ctrl x _ _ _ _ (by rw [hctrl, hc])]
        simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          Equiv.coe_fn_symm_mk, hctrl, hc, ↓reduceIte, hidx, add_sub_cancel_right, hbit, hset_set,
          embedQueryZero_apply]
        by_cases h : i = ⟨0, hN⟩ ∧ b = false
        · obtain ⟨rfl, rfl⟩ := h
          have h0 : (⟨0, hN⟩ : Fin N) + idx s = idx s := Fin.ext (by simp)
          simp only [h0, and_self, ↓reduceIte, xorPerm, Equiv.coe_fn_symm_mk, hc, Bool.true_and]
        · simp only [h, ↓reduceIte]
      · have hcf : ctrl s = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        rw [condHadamard_phaseOracle_false ctrl x _ _ _ _ hcf]
        simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          Equiv.coe_fn_symm_mk, hcf, Bool.false_eq_true, ↓reduceIte, embedQueryZero_apply]
        by_cases h : i = ⟨0, hN⟩ ∧ b = false
        · obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, and_self,
            xorPerm, Equiv.coe_fn_symm_mk, hcf, Bool.xor_false, hset_id]
        · simp only [h, ↓reduceIte, mul_zero] }

/-- `singleBitXor` uses `1` query. -/
@[simp] theorem singleBitXor_queries {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (idx : S → Fin N) (ctrl : S → Bool) (bit : S → Bool) (setBit : S → Bool → S)
    (hbit : ∀ s b, bit (setBit s b) = b) (hset_id : ∀ s, setBit s (bit s) = s)
    (hset_set : ∀ s b c, setBit (setBit s b) c = setBit s c)
    (hidx : ∀ s b, idx (setBit s b) = idx s) (hctrl : ∀ s b, ctrl (setBit s b) = ctrl s) :
    (singleBitXor hN idx ctrl bit setBit hbit hset_id hset_set hidx hctrl).queries = 1 := by
  unfold singleBitXor; rfl

/-- Coordinate formula for `singleBitXor`. -/
theorem singleBitXor_eval_apply {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    (idx : S → Fin N) (ctrl : S → Bool) (bit : S → Bool) (setBit : S → Bool → S)
    (hbit : ∀ s b, bit (setBit s b) = b) (hset_id : ∀ s, setBit s (bit s) = s)
    (hset_set : ∀ s b c, setBit (setBit s b) c = setBit s c)
    (hidx : ∀ s b, idx (setBit s b) = idx s) (hctrl : ∀ s b, ctrl (setBit s b) = ctrl s)
    (x : Fin N → Bool) (ψ : EuclideanSpace ℂ S) (s : S) :
    ((singleBitXor hN idx ctrl bit setBit hbit hset_id hset_set hidx hctrl).eval x ψ).ofLp s =
      ψ.ofLp (setBit s (bit s ^^ (ctrl s && x (idx s)))) := by
  unfold singleBitXor; rfl

/-- Sequential composition of `A` followed by `B`: uses `A.queries + B.queries` queries. -/
noncomputable def comp {N : ℕ} {hN : 0 < N} {S : Type*} [Fintype S]
    (B A : QuantumQueryUnitary N hN S) : QuantumQueryUnitary N hN S where
  queries := A.queries + B.queries
  eval x := (A.eval x).trans (B.eval x)
  step t :=
    if t < A.queries then A.step t
    else if t = A.queries then (A.step A.queries).trans (B.step 0)
    else B.step (t - A.queries)
  run_embed := fun x ψ => by
    set U : ℕ → State N S →ₗᵢ[ℂ] State N S := fun t =>
      (if t < A.queries then A.step t
       else if t = A.queries then (A.step A.queries).trans (B.step 0)
       else B.step (t - A.queries)).toLinearIsometry
    have hpre : ∀ t < A.queries,
        run U (embedQueryZero hN ψ) x t =
          run (fun k => (A.step k).toLinearIsometry) (embedQueryZero hN ψ) x t := by
      intro t ht
      induction t with
      | zero => simp only [run, U, ht, ↓reduceIte]
      | succ t ih =>
        simp only [run, U, ht, ↓reduceIte, ih (by omega)]
    have hmid : run U (embedQueryZero hN ψ) x A.queries =
        B.step 0 (embedQueryZero hN (A.eval x ψ)) := by
      cases hq : A.queries with
      | zero =>
        have hA0 := A.run_embed x ψ
        rw [hq, run] at hA0
        simp only [run, U, hq, lt_irrefl, ↓reduceIte, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.trans_apply]
        exact congrArg (B.step 0) hA0
      | succ q =>
        have hA := A.run_embed x ψ
        rw [hq, run] at hA
        have hprev := hpre q (by omega)
        rw [run, hprev]
        simp only [U, hq, lt_irrefl, ↓reduceIte, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.trans_apply]
        exact congrArg (B.step 0) hA
    have hpost : ∀ k, run U (embedQueryZero hN ψ) x (A.queries + k) =
        run (fun t => (B.step t).toLinearIsometry) (embedQueryZero hN (A.eval x ψ)) x k := by
      intro k
      induction k with
      | zero => simpa [run] using hmid
      | succ k ih =>
        rw [← Nat.add_assoc, run, run, ih]
        have hnotlt : ¬ A.queries + k + 1 < A.queries := by omega
        have hne : A.queries + k + 1 ≠ A.queries := by omega
        have hsub : A.queries + k + 1 - A.queries = k + 1 := by omega
        simp only [U, hnotlt, hne, ↓reduceIte, hsub]
    rw [hpost B.queries, B.run_embed]
    rfl

/-- Query count of sequential composition `B.comp A`. -/
@[simp] theorem comp_queries {N : ℕ} {hN : 0 < N} {S : Type*} [Fintype S]
    (B A : QuantumQueryUnitary N hN S) :
    (B.comp A).queries = A.queries + B.queries := by unfold comp; rfl

/-- Evaluation of sequential composition `B.comp A` (`A` followed by `B`). -/
@[simp] theorem comp_eval {N : ℕ} {hN : 0 < N} {S : Type*} [Fintype S]
    (B A : QuantumQueryUnitary N hN S) (x : Fin N → Bool) :
    (B.comp A).eval x = (A.eval x).trans (B.eval x) := by unfold comp; rfl

private theorem phaseOracle_involutive {N : ℕ} {S : Type*}
    (x : Fin N → Bool) (ψ : State N S) :
    phaseOracle x (phaseOracle x ψ) = ψ := by
  ext ⟨i, b, s⟩
  simp only [phaseOracle_apply]
  split_ifs <;> ring

/-- Inverse (uncomputation) of a `T`-query unitary, using the same `T` queries. -/
noncomputable def symm {N : ℕ} {hN : 0 < N} {S : Type*} [Fintype S]
    (A : QuantumQueryUnitary N hN S) : QuantumQueryUnitary N hN S where
  queries := A.queries
  eval x := (A.eval x).symm
  step t := (A.step (A.queries - t)).symm
  run_embed := fun x ψ => by
    set V : ℕ → State N S ≃ₗᵢ[ℂ] State N S := A.step
    have hrun_inv : ∀ (k : ℕ) (φ : State N S),
        run (fun t => (V (k - t)).symm.toLinearIsometry)
          (run (fun t => (V t).toLinearIsometry) φ x k) x k = φ := by
      intro k
      induction k with
      | zero =>
        intro φ
        simp [run]
      | succ k ih =>
        intro φ
        have hshift : ∀ (m : ℕ) (χ : State N S), m ≤ k →
            run (fun t => (V (k + 1 - t)).symm.toLinearIsometry) χ x (m + 1) =
              run (fun t => (V (k - t)).symm.toLinearIsometry)
                (phaseOracle x ((V (k + 1)).symm χ)) x m := by
          intro m χ hm
          induction m with
          | zero => simp [run]
          | succ m ihm =>
            conv_lhs => rw [run]
            rw [ihm (by omega)]
            conv_rhs => rw [run]
            have hsub : k + 1 - (m + 1 + 1) = k - (m + 1) := by omega
            simp [hsub]
        rw [hshift k _ le_rfl]
        rw [run, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply,
          phaseOracle_involutive]
        exact ih φ
    have hA := A.run_embed x ((A.eval x).symm ψ)
    rw [LinearIsometryEquiv.apply_symm_apply] at hA
    have hinv := hrun_inv A.queries (embedQueryZero hN ((A.eval x).symm ψ))
    rw [hA] at hinv
    exact hinv

/-- Query count of adjoint uncomputation `A.symm`. -/
@[simp] theorem symm_queries {N : ℕ} {hN : 0 < N} {S : Type*} [Fintype S]
    (A : QuantumQueryUnitary N hN S) : A.symm.queries = A.queries := by unfold symm; rfl

/-- Evaluation of adjoint uncomputation `A.symm`. -/
@[simp] theorem symm_eval {N : ℕ} {hN : 0 < N} {S : Type*} [Fintype S]
    (A : QuantumQueryUnitary N hN S) (x : Fin N → Bool) :
    A.symm.eval x = (A.eval x).symm := by unfold symm; rfl

/-- Reindex a `QuantumQueryUnitary` along a bijection `e : S ≃ S'`. -/
noncomputable def congr {N : ℕ} {hN : 0 < N} {S S' : Type*} [Fintype S] [Fintype S']
    (e : S ≃ S') (A : QuantumQueryUnitary N hN S) : QuantumQueryUnitary N hN S' :=
  let E : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let eState : (Fin N × Bool × S) ≃ (Fin N × Bool × S') :=
    { toFun := fun (i, b, s) => (i, b, e s)
      invFun := fun (i, b, s') => (i, b, e.symm s')
      left_inv := fun ⟨i, b, s⟩ => by simp
      right_inv := fun ⟨i, b, s'⟩ => by simp }
  let EState : State N S ≃ₗᵢ[ℂ] State N S' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
  have hE_embed : ∀ ψ : EuclideanSpace ℂ S,
      EState (embedQueryZero hN ψ) = embedQueryZero hN (E ψ) := fun ψ => by
    ext ⟨i, b, s'⟩
    simp only [EState, E, eState, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, Equiv.coe_fn_symm_mk, embedQueryZero_apply]
  have hE_oracle : ∀ (x : Fin N → Bool) (φ : State N S),
      phaseOracle x (EState φ) = EState (phaseOracle x φ) := fun x φ => by
    ext ⟨i, b, s'⟩
    simp [EState, eState, phaseOracle_apply]
  { queries := A.queries
    eval x := E.symm.trans ((A.eval x).trans E)
    step t := EState.symm.trans ((A.step t).trans EState)
    run_embed := fun x ψ => by
      have hrun : ∀ t (φ : State N S),
          run (fun k => (EState.symm.trans ((A.step k).trans EState)).toLinearIsometry)
            (EState φ) x t =
          EState (run (fun k => (A.step k).toLinearIsometry) φ x t) := by
        intro t φ
        induction t with
        | zero => simp [run]
        | succ t ih =>
          rw [run, run, ih, hE_oracle]
          simp
      have h1 := hrun A.queries (embedQueryZero hN (E.symm ψ))
      rw [hE_embed, LinearIsometryEquiv.apply_symm_apply, A.run_embed, hE_embed] at h1
      simpa using h1 }

/-- Query count of `congr e A`. -/
@[simp] theorem congr_queries {N : ℕ} {hN : 0 < N} {S S' : Type*} [Fintype S] [Fintype S']
    (e : S ≃ S') (A : QuantumQueryUnitary N hN S) :
    (congr e A).queries = A.queries := by unfold congr; rfl

/-- Evaluation of `congr e A`. -/
@[simp] theorem congr_eval {N : ℕ} {hN : 0 < N} {S S' : Type*} [Fintype S] [Fintype S']
    (e : S ≃ S') (A : QuantumQueryUnitary N hN S) (x : Fin N → Bool) :
    (congr e A).eval x =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).symm.trans
        ((A.eval x).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e)) := by unfold congr; rfl

/-- Coordinate formula for `congr e A`. -/
theorem congr_eval_apply {N : ℕ} {hN : 0 < N} {S S' : Type*} [Fintype S] [Fintype S']
    (e : S ≃ S') (A : QuantumQueryUnitary N hN S) (x : Fin N → Bool)
    (ψ : EuclideanSpace ℂ S') (s' : S') :
    ((congr e A).eval x ψ).ofLp s' =
      (A.eval x (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm ψ)).ofLp (e.symm s') := by
  simp only [congr_eval, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- Helper: lift a `C`-indexed family of unitaries on `EuclideanSpace ℂ ι` fiberwise. -/
private noncomputable def liftFiber {C ι : Type*} [Fintype C] [Fintype ι]
    (G : C → EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (C × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (C × ι) where
  toFun ψ := WithLp.toLp 2 fun p => (G p.1 (WithLp.toLp 2 fun s => ψ.ofLp (p.1, s))).ofLp p.2
  invFun ψ := WithLp.toLp 2 fun p =>
    ((G p.1).symm (WithLp.toLp 2 fun s => ψ.ofLp (p.1, s))).ofLp p.2
  left_inv ψ := by
    ext ⟨c, s⟩
    simp only [WithLp.toLp_ofLp, LinearIsometryEquiv.symm_apply_apply]
  right_inv ψ := by
    ext ⟨c, s⟩
    simp only [WithLp.toLp_ofLp, LinearIsometryEquiv.apply_symm_apply]
  map_add' ψ φ := by
    ext ⟨c, s⟩
    have h : (WithLp.toLp 2 fun s' => (ψ + φ).ofLp (c, s')) =
        WithLp.toLp 2 (fun s' => ψ.ofLp (c, s')) +
        WithLp.toLp 2 (fun s' => φ.ofLp (c, s')) := by ext; rfl
    change ((G c) (WithLp.toLp 2 fun s' => (ψ + φ).ofLp (c, s'))).ofLp s = _
    rw [h, map_add]; rfl
  map_smul' a ψ := by
    ext ⟨c, s⟩
    have h : (WithLp.toLp 2 fun s' => (a • ψ).ofLp (c, s')) =
        a • WithLp.toLp 2 (fun s' => ψ.ofLp (c, s')) := by ext; rfl
    change ((G c) (WithLp.toLp 2 fun s' => (a • ψ).ofLp (c, s'))).ofLp s = _
    rw [h, map_smul]; rfl
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun p : C × ι =>
          (G p.1 (WithLp.toLp 2 fun s => ψ.ofLp (p.1, s))).ofLp p.2 :
          EuclideanSpace ℂ (C × ι))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hG := (G c).norm_map (WithLp.toLp 2 fun s => ψ.ofLp (c, s))
      have hsqG := congrArg (· ^ 2) hG
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsqG
      exact hsqG
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Controlled / fiberwise execution of a family `F : C → QuantumQueryUnitary N hN S` whose
components all make the same number of queries `q`. -/
noncomputable def controlled {N : ℕ} {hN : 0 < N} {C S : Type*} [Fintype C] [Fintype S]
    (q : ℕ) (F : C → QuantumQueryUnitary N hN S) (hq : ∀ c, (F c).queries = q) :
    QuantumQueryUnitary N hN (C × S) :=
  let swapState : State N (C × S) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (C × (Fin N × Bool × S)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      { toFun := fun (i, b, c, s) => (c, i, b, s)
        invFun := fun (c, i, b, s) => (i, b, c, s)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
  let stepU (t : ℕ) : State N (C × S) ≃ₗᵢ[ℂ] State N (C × S) :=
    swapState.trans ((liftFiber fun c => (F c).step t).trans swapState.symm)
  { queries := q
    eval x := liftFiber fun c => (F c).eval x
    step := stepU
    run_embed := fun x ψ => by
      have hfib : ∀ (t : ℕ) (φ : State N (C × S)) (c : C),
          (WithLp.toLp 2 fun p : Fin N × Bool × S =>
              (run (fun k => (stepU k).toLinearIsometry) φ x t).ofLp (p.1, p.2.1, c, p.2.2)) =
            run (fun k => ((F c).step k).toLinearIsometry)
              (WithLp.toLp 2 fun p : Fin N × Bool × S => φ.ofLp (p.1, p.2.1, c, p.2.2)) x t := by
        intro t φ c
        induction t with
        | zero =>
          ext ⟨i, b, s⟩
          rfl
        | succ t ih =>
          ext ⟨i, b, s⟩
          change (((F c).step (t + 1)) (WithLp.toLp 2 fun p : Fin N × Bool × S =>
              (phaseOracle x (run (fun k => (stepU k).toLinearIsometry) φ x t)).ofLp
                (p.1, p.2.1, c, p.2.2))).ofLp (i, b, s) = _
          have hph : (WithLp.toLp 2 fun p : Fin N × Bool × S =>
                (phaseOracle x (run (fun k => (stepU k).toLinearIsometry) φ x t)).ofLp
                  (p.1, p.2.1, c, p.2.2)) =
              phaseOracle x (run (fun k => ((F c).step k).toLinearIsometry)
                (WithLp.toLp 2 fun p : Fin N × Bool × S => φ.ofLp (p.1, p.2.1, c, p.2.2)) x t) := by
            ext ⟨i', b', s'⟩
            simp only [phaseOracle_apply]
            rw [← ih]
          rw [hph]; rfl
      ext ⟨i, b, c, s⟩
      have h1 := congrArg (fun χ : State N S => χ.ofLp (i, b, s))
        (hfib q (embedQueryZero hN ψ) c)
      dsimp only [PiLp.toLp_apply] at h1
      rw [h1]
      have hemb : (WithLp.toLp 2 fun p : Fin N × Bool × S =>
            (embedQueryZero hN ψ).ofLp (p.1, p.2.1, c, p.2.2)) =
          embedQueryZero hN (WithLp.toLp 2 fun s' => ψ.ofLp (c, s')) := by
        ext ⟨i', b', s'⟩; simp [embedQueryZero_apply]
      rw [hemb, ← hq c, (F c).run_embed x, embedQueryZero_apply, embedQueryZero_apply]
      split_ifs <;> rfl }

/-- Query count of `controlled q F hq`. -/
@[simp] theorem controlled_queries {N : ℕ} {hN : 0 < N} {C S : Type*} [Fintype C] [Fintype S]
    (q : ℕ) (F : C → QuantumQueryUnitary N hN S) (hq : ∀ c, (F c).queries = q) :
    (controlled q F hq).queries = q := by unfold controlled; rfl

/-- Coordinate formula for `controlled`. -/
theorem controlled_eval_apply {N : ℕ} {hN : 0 < N} {C S : Type*} [Fintype C] [Fintype S]
    (q : ℕ) (F : C → QuantumQueryUnitary N hN S) (hq : ∀ c, (F c).queries = q)
    (x : Fin N → Bool) (ψ : EuclideanSpace ℂ (C × S)) (c : C) (s : S) :
    ((controlled q F hq).eval x ψ).ofLp (c, s) =
      ((F c).eval x (WithLp.toLp 2 fun s' => ψ.ofLp (c, s'))).ofLp s := by
  unfold controlled; rfl

end QuantumQueryUnitary

/-! ### Quantum Search Direct Product Theorem -/

/-- Zero-query guessing optimality boundary: without verifying the `K` candidate items (or
assuming `K ≤ T`), a `0`-query quantum algorithm guessing a uniformly random `K`-subset finds all
`K` marked bits with probability `δ = (N.choose K)⁻¹ > 0`, exceeding `(c * 0^2 / N)^K = 0`. -/
theorem directProduct_unverified_counterexample {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) (c : ℝ) :
    ∃ (W : Type) (_ : Fintype W) (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
      (decode : Fin N × Bool × W → Finset (Fin N)) (δ : ℝ),
      ‖ψ₀‖ = 1 ∧
      0 < δ ∧
      (∀ x : Fin N → Bool, weight x = K →
        δ ≤ measureProb (run U ψ₀ x 0)
          (Finset.univ.filter fun p => decode p = Finset.univ.filter fun i => x i = true)) ∧
      (c * (0 : ℝ) ^ 2 / (N : ℝ)) ^ K < δ := by
  have hN : 0 < N := by omega
  have hch_pos : 0 < N.choose K := Nat.choose_pos hKN
  have hch_posR : (0 : ℝ) < N.choose K := by exact_mod_cast hch_pos
  set α : ℂ := (((Real.sqrt (N.choose K))⁻¹ : ℝ) : ℂ)
  let ψ₀ : State N (Finset (Fin N)) := WithLp.toLp 2 fun p =>
    if p.1 = ⟨0, hN⟩ ∧ p.2.1 = false ∧ p.2.2.card = K then α else 0
  have hα2 : ‖α‖ ^ 2 = ((N.choose K : ℝ))⁻¹ := by
    simp only [α, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hch_posR.le]
  have hψ₀ : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single false]
        · simp only [ψ₀, true_and]
          have hsum : (∑ s : Finset (Fin N), ‖if s.card = K then α else 0‖ ^ 2) =
              ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard K, ((N.choose K : ℝ))⁻¹ := by
            have hfilt : (Finset.univ.filter fun s : Finset (Fin N) => s.card = K) =
                (Finset.univ : Finset (Fin N)).powersetCard K := by
              ext s; simp [Finset.mem_powersetCard]
            rw [← hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hs : s.card = K <;> simp [hs, hα2]
          rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hch_posR.ne']
        · intro b _ hb; refine Finset.sum_eq_zero fun s _ => by simp [ψ₀, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun s _ => by simp [ψ₀, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq
  refine ⟨Finset (Fin N), inferInstance, fun _ => .id, ψ₀, fun p => p.2.2,
    ((N.choose K : ℝ))⁻¹, hψ₀, inv_pos.mpr hch_posR, ?_, ?_⟩
  · intro x hx
    let Sx : Finset (Fin N) := Finset.univ.filter fun i => x i = true
    have hSx : Sx.card = K := hx
    have hmem : ((⟨0, hN⟩ : Fin N), false, Sx) ∈
        Finset.univ.filter (fun p : Fin N × Bool × Finset (Fin N) => p.2.2 = Sx) := by
      simp
    have hle := Finset.single_le_sum
      (f := fun p : Fin N × Bool × Finset (Fin N) => ‖ψ₀.ofLp p‖ ^ 2)
      (fun _ _ => sq_nonneg _) hmem
    simpa [run, measureProb, ψ₀, hSx, hα2] using hle
  · have hzero : (c * (0 : ℝ) ^ 2 / (N : ℝ)) ^ K = 0 := by
      simp [zero_pow (by omega : K ≠ 0)]
    rw [hzero]
    exact inv_pos.mpr hch_posR

/-- Quantum search direct product theorem (verified form):
Suppose a `T`-query quantum algorithm `(U, ψ₀)` (`‖ψ₀‖ = 1`) on `N`-bit inputs accepts with
probability `0` whenever `weight x < K` and with probability at least `δ` whenever `weight x = K`
(with `1 ≤ K ≤ N`). Then `δ ≤ (16 * T^2 / N)^K`. -/
theorem directProduct_verified {N K T : ℕ} {W : Type*} [Fintype W]
    (hK : 1 ≤ K) (hKN : K ≤ N)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (S : Finset (Fin N × Bool × W)) {δ : ℝ}
    (hzero : ∀ x : Fin N → Bool, weight x < K → measureProb (run U ψ₀ x T) S = 0)
    (hsucc : ∀ x : Fin N → Bool, weight x = K → δ ≤ measureProb (run U ψ₀ x T) S) :
    δ ≤ (16 * (T : ℝ) ^ 2 / (N : ℝ)) ^ K := by
  by_cases hδ : δ ≤ 0
  · exact hδ.trans (by positivity)
  push Not at hδ
  obtain ⟨p, hpdeg, hpeval⟩ := exists_poly_layerAverage_measureProb U ψ₀ T S
  have hprob_Icc : ∀ x : Fin N → Bool, measureProb (run U ψ₀ x T) S ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    refine ⟨measureProb_nonneg _ _, ?_⟩
    have hle := measureProb_le_measureProb_univ (run U ψ₀ x T) S
    rwa [measureProb_univ, norm_run, hψ₀, one_pow] at hle
  have hlayer_ne : ∀ i ≤ N, (Finset.univ.filter fun x : Fin N → Bool => weight x = i).Nonempty := by
    intro i hi
    refine ⟨fun j => decide (j.1 < i), ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold weight
    have hfilt : (Finset.univ.filter fun j : Fin N => decide (j.1 < i) = true) =
        (Finset.range i).attach.image fun j =>
          ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hi⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h => ⟨j.1, h, Fin.ext rfl⟩, fun ⟨a, ha, hja⟩ => by simpa [← hja] using ha⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have hbd : ∀ i : ℕ, i ≤ N → p.eval (i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    rw [hpeval i hi, layerAverage]
    have hne := hlayer_ne i hi
    refine ⟨Finset.expect_nonneg fun x _ => (hprob_Icc x).1, ?_⟩
    exact (Finset.expect_le_expect fun x _ => (hprob_Icc x).2).trans_eq
      (Finset.expect_const hne (1 : ℝ))
  have h0 : ∀ i < K, p.eval (i : ℝ) = 0 := by
    intro i hi
    rw [hpeval i (by omega), layerAverage]
    have hne := hlayer_ne i (by omega)
    exact (Finset.expect_congr rfl fun x hx =>
      hzero x (by rw [(Finset.mem_filter.mp hx).2]; exact hi)).trans
      (Finset.expect_const hne (0 : ℝ))
  have hKval : δ ≤ p.eval (K : ℝ) := by
    rw [hpeval K hKN, layerAverage]
    have hne := hlayer_ne K hKN
    rw [← Finset.expect_const hne δ]
    exact Finset.expect_le_expect fun x hx => hsucc x (Finset.mem_filter.mp hx).2
  have hpow := eval_K_le_pow_of_roots_nat hpdeg hK hKN hδ.le hbd h0 hKval
  convert hpow using 2
  push_cast; ring

/-- Quantum search direct product theorem (unverified search form):
Suppose a `T`-query quantum algorithm `(U, ψ₀)` (`‖ψ₀‖ = 1`) on `N`-bit inputs outputs (via
`decode`) a `K`-tuple of indices such that on every input `x` of weight `K`, with probability at
least `δ`, the `K` indices are distinct and all satisfy `x (decode p j) = true` (with `1 ≤ K ≤ N`).
Then `δ ≤ (16 * (T + K)^2 / N)^K`. -/
theorem directProduct_unverified {N K T : ℕ} {W : Type*} [Fintype W]
    (hK : 1 ≤ K) (hKN : K ≤ N)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (decode : Fin N × Bool × W → Fin K → Fin N) {δ : ℝ}
    (hsucc : ∀ x : Fin N → Bool, weight x = K →
      δ ≤ measureProb (run U ψ₀ x T)
        (Finset.univ.filter fun p =>
          Function.Injective (decode p) ∧ ∀ j : Fin K, x (decode p j) = true)) :
    δ ≤ (16 * ((T + K : ℕ) : ℝ) ^ 2 / (N : ℝ)) ^ K := by
  classical
  have hN : 0 < N := by omega
  let : NeZero N := ⟨hN.ne'⟩
  -- Extend workspace by a frozen copy of the `T`-query output and `K` verification bits.
  let W' := W × (Fin N × Bool × W) × (Fin K → Bool)
  -- Pick a canonical dummy element in `Fin N × Bool × W` (since `‖ψ₀‖ = 1`, `W` is nonempty).
  have hW_ne : Nonempty W := by
    by_contra h
    have : IsEmpty W := not_nonempty_iff.mp h
    have : ψ₀ = 0 := Subsingleton.elim _ _
    rw [this, norm_zero] at hψ₀
    norm_num at hψ₀
  let p₀ : Fin N × Bool × W := (⟨0, hN⟩, false, Classical.arbitrary W)
  let b₀ : Fin K → Bool := fun _ => false
  -- Isometric lift of `V : State N W →ₗᵢ[ℂ] State N W` onto the first slot of `State N W'`.
  let liftSlot (V : State N W →ₗᵢ[ℂ] State N W) : State N W' →ₗᵢ[ℂ] State N W' :=
    let toF : State N W' →ₗ[ℂ] State N W' :=
      { toFun ψ := WithLp.toLp 2 fun ⟨i, b, w, ps, v⟩ =>
          (V (WithLp.toLp 2 fun p : Fin N × Bool × W =>
            ψ.ofLp (p.1, p.2.1, p.2.2, ps, v))).ofLp (i, b, w)
        map_add' ψ φ := by
          ext ⟨i, b, w, ps, v⟩
          have h : (WithLp.toLp 2 fun p : Fin N × Bool × W =>
                (ψ + φ).ofLp (p.1, p.2.1, p.2.2, ps, v)) =
              WithLp.toLp 2 (fun p : Fin N × Bool × W => ψ.ofLp (p.1, p.2.1, p.2.2, ps, v)) +
              WithLp.toLp 2 (fun p : Fin N × Bool × W => φ.ofLp (p.1, p.2.1, p.2.2, ps, v)) := by
            ext; rfl
          change (V (WithLp.toLp 2 fun p : Fin N × Bool × W =>
            (ψ + φ).ofLp (p.1, p.2.1, p.2.2, ps, v))).ofLp _ = _
          rw [h, map_add]; rfl
        map_smul' c ψ := by
          ext ⟨i, b, w, ps, v⟩
          have h : (WithLp.toLp 2 fun p : Fin N × Bool × W =>
                (c • ψ).ofLp (p.1, p.2.1, p.2.2, ps, v)) =
              c • WithLp.toLp 2 (fun p : Fin N × Bool × W =>
                ψ.ofLp (p.1, p.2.1, p.2.2, ps, v)) := by
            ext; rfl
          change (V (WithLp.toLp 2 fun p : Fin N × Bool × W =>
            (c • ψ).ofLp (p.1, p.2.1, p.2.2, ps, v))).ofLp _ = _
          rw [h, map_smul]; rfl }
    have hnorm : ∀ ψ : State N W', ‖toF ψ‖ = ‖ψ‖ := fun ψ => by
      have hsq : ‖toF ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
        let e : (Fin N × Bool × W') ≃
            (((Fin N × Bool × W) × (Fin K → Bool)) × (Fin N × Bool × W)) :=
          { toFun := fun ⟨i, b, w, ps, v⟩ => ((ps, v), (i, b, w))
            invFun := fun ⟨⟨ps, v⟩, ⟨i, b, w⟩⟩ => (i, b, w, ps, v)
            left_inv := fun ⟨_, _, _, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl }
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl),
          ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl),
          Fintype.sum_prod_type
            (f := fun q : ((Fin N × Bool × W) × (Fin K → Bool)) × (Fin N × Bool × W) =>
              ‖(toF ψ).ofLp (e.symm q)‖ ^ 2),
          Fintype.sum_prod_type
            (f := fun q : ((Fin N × Bool × W) × (Fin K → Bool)) × (Fin N × Bool × W) =>
              ‖ψ.ofLp (e.symm q)‖ ^ 2)]
        refine Finset.sum_congr rfl fun ⟨ps, v⟩ _ => ?_
        have hV := V.norm_map
          (WithLp.toLp 2 fun p : Fin N × Bool × W => ψ.ofLp (p.1, p.2.1, p.2.2, ps, v))
        have hsqV := congrArg (· ^ 2) hV
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsqV
        exact hsqV
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    { toLinearMap := toF, norm_map' := hnorm }
  -- Swap the active `(i, b, w)` register with the saved slot `ps`.
  let swapSaved : Equiv.Perm (Fin N × Bool × W') :=
    { toFun := fun ⟨i, b, w, ps, v⟩ => (ps.1, ps.2.1, ps.2.2, (i, b, w), v)
      invFun := fun ⟨i, b, w, ps, v⟩ => (ps.1, ps.2.1, ps.2.2, (i, b, w), v)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  -- Single verification query `j : Fin K` on `((i, b, w), ps, v)` with `i = 0, b = false`:
  -- routes `decode ps j` into query register and `v j` into control bit, then `ctrlHadamard`.
  let routeVer (j : Fin K) : Equiv.Perm (Fin N × Bool × W') :=
    { toFun := fun ⟨i, b, w, ps, v⟩ => (i + decode ps j, v j, w, ps, Function.update v j b)
      invFun := fun ⟨i, b, w, ps, v⟩ => (i - decode ps j, v j, w, ps, Function.update v j b)
      left_inv := fun ⟨i, b, w, ps, v⟩ => by
        simp [Function.update_eq_self]
      right_inv := fun ⟨i, b, w, ps, v⟩ => by
        simp [Function.update_eq_self] }
  let Rver (j : Fin K) : State N W' ≃ₗᵢ[ℂ] State N W' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (routeVer j)
  let preVer (j : Fin K) : State N W' ≃ₗᵢ[ℂ] State N W' := (Rver j).trans ctrlHadamard
  let postVer (j : Fin K) : State N W' ≃ₗᵢ[ℂ] State N W' := ctrlHadamard.trans (Rver j).symm
  let Uver : ℕ → State N W' →ₗᵢ[ℂ] State N W' := fun t =>
    if t < T then liftSlot (U t)
    else if t = T then
      (preVer ⟨0, hK⟩).toLinearIsometry.comp
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapSaved).toLinearIsometry.comp
          (liftSlot (U T)))
    else if h : t < T + K then
      (preVer ⟨t - T, by omega⟩).toLinearIsometry.comp
        (postVer ⟨t - T - 1, by omega⟩).toLinearIsometry
    else
      (postVer ⟨K - 1, by omega⟩).toLinearIsometry
  let embInit : State N W →ₗᵢ[ℂ] State N W' :=
    { toFun φ := WithLp.toLp 2 fun ⟨i, b, w, ps, v⟩ =>
        if ps = p₀ ∧ v = b₀ then φ.ofLp (i, b, w) else 0
      map_add' φ₁ φ₂ := by ext ⟨i, b, w, ps, v⟩; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' c φ := by
        ext ⟨i, b, w, ps, v⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp
      norm_map' φ := by
        have hsq : ‖(WithLp.toLp 2 fun ⟨i, b, w, ps, v⟩ =>
              if ps = p₀ ∧ v = b₀ then φ.ofLp (i, b, w) else 0 : State N W')‖ ^ 2 = ‖φ‖ ^ 2 := by
          let e : (Fin N × Bool × W') ≃
              ((Fin N × Bool × W) × (Fin N × Bool × W) × (Fin K → Bool)) :=
            { toFun := fun ⟨i, b, w, ps, v⟩ => ((i, b, w), ps, v)
              invFun := fun ⟨⟨i, b, w⟩, ps, v⟩ => (i, b, w, ps, v)
              left_inv := fun ⟨_, _, _, _, _⟩ => rfl
              right_inv := fun ⟨⟨_, _, _⟩, _, _⟩ => rfl }
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ⟨i, b, w⟩ _ => ?_
          rw [Finset.sum_eq_single (p₀, b₀)]
          · simp [e]
          · intro q _ hq
            have hne : ¬ (q.1 = p₀ ∧ q.2 = b₀) := fun h => hq (Prod.ext h.1 h.2)
            simp [e, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hemb_apply : ∀ (φ : State N W) (i : Fin N) (b : Bool) (w : W)
      (ps : Fin N × Bool × W) (v : Fin K → Bool),
      (embInit φ).ofLp (i, b, w, ps, v) = if ps = p₀ ∧ v = b₀ then φ.ofLp (i, b, w) else 0 :=
    fun _ _ _ _ _ _ => rfl
  -- Verify `‖embInit ψ₀‖ = 1`.
  have hψ₀' : ‖embInit ψ₀‖ = 1 := by rw [embInit.norm_map, hψ₀]
  have hlift_emb : ∀ (V : State N W →ₗᵢ[ℂ] State N W) (φ : State N W),
      liftSlot V (embInit φ) = embInit (V φ) := fun V φ => by
    ext ⟨i, b, w, ps, v⟩
    change (V (WithLp.toLp 2 fun p : Fin N × Bool × W =>
      (embInit φ).ofLp (p.1, p.2.1, p.2.2, ps, v))).ofLp (i, b, w) = _
    rw [hemb_apply]
    by_cases h : ps = p₀ ∧ v = b₀
    · have heq : (WithLp.toLp 2 fun p : Fin N × Bool × W =>
          (embInit φ).ofLp (p.1, p.2.1, p.2.2, ps, v)) = φ := by
        ext ⟨i', b', w'⟩; simp [hemb_apply, h]
      rw [heq]; simp [h]
    · have h0 : (WithLp.toLp 2 fun p : Fin N × Bool × W =>
          (embInit φ).ofLp (p.1, p.2.1, p.2.2, ps, v)) = 0 := by
        ext ⟨i', b', w'⟩; simp [hemb_apply, h]
      rw [h0, map_zero]; simp [h]
  have hphase_emb : ∀ (x : Fin N → Bool) (φ : State N W),
      phaseOracle x (embInit φ) = embInit (phaseOracle x φ) := fun x φ => by
    ext ⟨i, b, w, ps, v⟩
    simp only [phaseOracle_apply, hemb_apply]
    split_ifs <;> simp
  -- Track the exact state after `T + k` queries for all `k ≤ K`!
  have hprefix : ∀ (x : Fin N → Bool) (t : ℕ), t < T →
      run Uver (embInit ψ₀) x t = embInit (run U ψ₀ x t) := by
    intro x t ht
    induction t with
    | zero =>
      simp only [run, Uver, ht, ↓reduceIte]
      exact hlift_emb (U 0) ψ₀
    | succ t ih =>
      rw [run, ih (by omega), hphase_emb]
      simp only [Uver, ht, ↓reduceIte]
      exact hlift_emb (U (t + 1)) (phaseOracle x (run U ψ₀ x t))
  -- State just after `swapSaved` (before `preVer 0`):
  let savedState (x : Fin N → Bool) (k : ℕ) : State N W' :=
    WithLp.toLp 2 fun ⟨i, b, w, ps, v⟩ =>
      if (i, b, w) = p₀ ∧ v = (fun j : Fin K => if j.1 < k then x (decode ps j) else false) then
        (run U ψ₀ x T).ofLp ps
      else 0
  have hstep_ver : ∀ (x : Fin N → Bool) (k : ℕ) (hk : k < K),
      postVer ⟨k, hk⟩ (phaseOracle x (preVer ⟨k, hk⟩ (savedState x k))) =
        savedState x (k + 1) := by
    intro x k hk
    ext ⟨i, b, w, ps, v⟩
    simp only [postVer, preVer, LinearIsometryEquiv.trans_apply, Rver,
      LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, Equiv.symm_symm, routeVer, Equiv.coe_fn_mk]
    rw [ctrlHadamard_phaseOracle_ctrlHadamard]
    simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.coe_fn_symm_mk, add_sub_cancel_right, Function.update_self, Function.update_idem,
      savedState]
    have hcond : ((i, b, w) = p₀ ∧
        Function.update v ⟨k, hk⟩ (v ⟨k, hk⟩ ^^ x (i + decode ps ⟨k, hk⟩)) =
          fun j : Fin K => if j.1 < k then x (decode ps j) else false) ↔
        ((i, b, w) = p₀ ∧
          v = fun j : Fin K => if j.1 < k + 1 then x (decode ps j) else false) := by
      constructor
      · rintro ⟨hp, hv⟩
        refine ⟨hp, funext fun j => ?_⟩
        have hi0 : i = ⟨0, hN⟩ := (Prod.mk.inj hp).1
        have hadd : i + decode ps ⟨k, hk⟩ = decode ps ⟨k, hk⟩ := by
          rw [hi0]; exact Fin.ext (by simp)
        have hvj := congrFun hv j
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk
          simp only [Function.update_self, lt_irrefl, ↓reduceIte, hadd] at hvj
          have hveq : v ⟨k, hk⟩ = x (decode ps ⟨k, hk⟩) := by
            cases h1 : v ⟨k, hk⟩ <;> cases h2 : x (decode ps ⟨k, hk⟩) <;> simp [h1, h2] at hvj ⊢
          simp [hveq]
        · have hjne : j.1 ≠ k := fun h => hjk (Fin.ext h)
          rw [Function.update_of_ne hjk] at hvj
          rw [hvj]
          by_cases hlt : j.1 < k
          · simp [hlt, show j.1 < k + 1 by omega]
          · simp [hlt, show ¬ j.1 < k + 1 by omega]
      · rintro ⟨hp, rfl⟩
        refine ⟨hp, funext fun j => ?_⟩
        have hi0 : i = ⟨0, hN⟩ := (Prod.mk.inj hp).1
        have hadd : i + decode ps ⟨k, hk⟩ = decode ps ⟨k, hk⟩ := by
          rw [hi0]; exact Fin.ext (by simp)
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk
          simp [hadd]
        · have hjne : j.1 ≠ k := fun h => hjk (Fin.ext h)
          rw [Function.update_of_ne hjk]
          by_cases hlt : j.1 < k
          · simp [hlt, show j.1 < k + 1 by omega]
          · simp [hlt, show ¬ j.1 < k + 1 by omega]
    exact ite_congr (propext hcond) (fun _ => rfl) (fun _ => rfl)
  have hmid_T : ∀ x : Fin N → Bool,
      run Uver (embInit ψ₀) x T = preVer ⟨0, hK⟩ (savedState x 0) := by
    intro x
    have hswap : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapSaved (embInit (run U ψ₀ x T)) =
        savedState x 0 := by
      ext ⟨i, b, w, ps, v⟩
      simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, swapSaved,
        Equiv.coe_fn_symm_mk, hemb_apply, savedState, Nat.not_lt_zero, ↓reduceIte]
      rfl
    cases T with
    | zero =>
      simp only [run, Uver, lt_irrefl, ↓reduceIte]
      change (preVer ⟨0, hK⟩) ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapSaved)
        (liftSlot (U 0) (embInit ψ₀))) = _
      rw [hlift_emb]
      exact congrArg (preVer ⟨0, hK⟩) hswap
    | succ t =>
      rw [run, hprefix x t (by omega), hphase_emb]
      simp only [Uver, lt_irrefl, ↓reduceIte]
      change (preVer ⟨0, hK⟩) ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapSaved)
        (liftSlot (U (t + 1)) (embInit (phaseOracle x (run U ψ₀ x t))))) = _
      rw [hlift_emb]
      exact congrArg (preVer ⟨0, hK⟩) hswap
  have hloop : ∀ (x : Fin N → Bool) (k : ℕ) (hk : k < K),
      run Uver (embInit ψ₀) x (T + k) = preVer ⟨k, hk⟩ (savedState x k) := by
    intro x k
    induction k with
    | zero => intro _; simpa using hmid_T x
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, run, ih (by omega)]
      have h1 : ¬ T + k + 1 < T := by omega
      have h2 : T + k + 1 ≠ T := by omega
      have h3 : T + k + 1 < T + K := by omega
      have h4 : T + k + 1 - T = k + 1 := by omega
      simp only [Uver, h1, h2, h3, ↓reduceIte, ↓reduceDIte, h4, Nat.add_sub_cancel]
      change (preVer ⟨k + 1, hk⟩)
        (postVer ⟨k, by omega⟩ (phaseOracle x (preVer ⟨k, by omega⟩ (savedState x k)))) = _
      rw [hstep_ver x k (by omega)]
  have hfinal : ∀ x : Fin N → Bool,
      run Uver (embInit ψ₀) x (T + K) = savedState x K := by
    intro x
    have hTK : T + K = T + (K - 1) + 1 := by omega
    rw [hTK, run, hloop x (K - 1) (by omega)]
    have h1 : ¬ T + (K - 1) + 1 < T := by omega
    have h2 : T + (K - 1) + 1 ≠ T := by omega
    have h3 : ¬ T + (K - 1) + 1 < T + K := by omega
    simp only [Uver, h1, h2, h3, ↓reduceIte, ↓reduceDIte,
      LinearIsometryEquiv.coe_toLinearIsometry]
    have hs := hstep_ver x (K - 1) (by omega)
    have hK1 : K - 1 + 1 = K := by omega
    simpa [hK1] using hs
  -- Accept iff `decode ps` is injective and all `K` verification bits are `true`.
  let Sacc : Finset (Fin N × Bool × W') :=
    Finset.univ.filter fun p =>
      Function.Injective (decode p.2.2.2.1) ∧ ∀ j : Fin K, p.2.2.2.2 j = true
  refine directProduct_verified hK hKN Uver hψ₀' Sacc ?_ ?_
  · intro x hx
    rw [hfinal x, measureProb]
    refine Finset.sum_eq_zero fun ⟨i, b, w, ps, v⟩ hp => ?_
    obtain ⟨hinj, hall⟩ := (Finset.mem_filter.mp hp).2
    simp only [savedState]
    split_ifs with h
    · exfalso
      have hv_all : ∀ j : Fin K, x (decode ps j) = true := fun j => by
        have := hall j; rw [h.2] at this; simpa [j.2] using this
      have hsub : Finset.univ.image (decode ps) ⊆ Finset.univ.filter fun idx => x idx = true := by
        intro idx hidx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hidx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_all j⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
      change K ≤ weight x at hcard
      omega
    · simp
  · intro x hx
    rw [hfinal x]
    set G : Finset (Fin N × Bool × W) := Finset.univ.filter fun ps =>
      Function.Injective (decode ps) ∧ ∀ j : Fin K, x (decode ps j) = true
    let embG : (Fin N × Bool × W) ↪ (Fin N × Bool × W') :=
      ⟨fun ps => (p₀.1, p₀.2.1, p₀.2.2, ps, fun _ => true), fun _ _ h => by cases h; rfl⟩
    have hsub : G.map embG ⊆ Sacc := by
      intro p hp
      obtain ⟨ps, hps, rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hps).2.1, fun _ => rfl⟩
    calc δ ≤ measureProb (run U ψ₀ x T) G := hsucc x hx
      _ = ∑ p ∈ G.map embG, ‖(savedState x K).ofLp p‖ ^ 2 := by
          rw [measureProb, Finset.sum_map]
          refine Finset.sum_congr rfl fun ps hps => ?_
          have hall := (Finset.mem_filter.mp hps).2.2
          have hv : (fun _ : Fin K => true) =
              fun j : Fin K => if j.1 < K then x (decode ps j) else false := by
            ext j; simp [j.2, hall j]
          simp [embG, savedState, hv]
      _ ≤ measureProb (savedState x K) Sacc :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

/-- Quantum search direct product theorem (unverified search form when `K ≤ T`):
Under the hypotheses of `directProduct_unverified` with `K ≤ T`, `δ ≤ (64 * T^2 / N)^K`. -/
theorem directProduct_unverified_of_le {N K T : ℕ} {W : Type*} [Fintype W]
    (hK : 1 ≤ K) (hKN : K ≤ N) (hKT : K ≤ T)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (decode : Fin N × Bool × W → Fin K → Fin N) {δ : ℝ}
    (hsucc : ∀ x : Fin N → Bool, weight x = K →
      δ ≤ measureProb (run U ψ₀ x T)
        (Finset.univ.filter fun p =>
          Function.Injective (decode p) ∧ ∀ j : Fin K, x (decode p j) = true)) :
    δ ≤ (64 * (T : ℝ) ^ 2 / (N : ℝ)) ^ K := by
  refine (directProduct_unverified hK hKN U hψ₀ decode hsucc).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ K
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  have hKTr : (K : ℝ) ≤ T := by exact_mod_cast hKT
  push_cast
  nlinarith

end CslibFrontier.Computability.QueryComplexity.Quantum

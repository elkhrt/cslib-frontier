module

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entanglement-Assisted Quantum Communication and the Generalized Discrepancy Bound

Formalization of two-party entanglement-assisted interactive quantum communication protocols in
the one-qubit channel model, together with the Yao–Kremer state decomposition and the generalized
discrepancy lower bound.

A `t`-round protocol `QuantumProtocol U V t` starts from a shared normalized entangled state
`∑_w α_w |u, w⟩ |0⟩ |v, w⟩` on `H_A ⊗ C ⊗ H_B`, alternates Alice unitaries on `H_A ⊗ C` and Bob
unitaries on `C ⊗ H_B`, and measures the channel qubit in the computational basis to output `±1`.
Decomposing the final state over all `2^t` channel histories yields a rank-factorized matrix
representation whose correlation with any real witness matrix `Ψ` is bounded by
`3 · 2^t · ‖Ψ‖ · √(|U| · |V|)`, giving the logarithmic lower bound on entanglement-assisted
quantum communication complexity `entangledQCC`.

## Main definitions

* `CslibFrontier.Communication.Quantum.QuantumProtocol`: `t`-round entanglement-assisted quantum
  communication protocol in the one-qubit channel model.
* `CslibFrontier.Communication.Quantum.QuantumProtocol.Computes`: bounded-error computation of a
  `{±1}`-valued two-party function.
* `CslibFrontier.Communication.Quantum.QuantumProtocol.entangledQCC`: minimum number of rounds of
  an entanglement-assisted quantum protocol achieving error `ε`.

## Main results

* `CslibFrontier.Communication.Quantum.QuantumProtocol.discrepancy_bound_mul`: multiplicative
  generalized discrepancy lower bound `⟨F, Ψ⟩ - 2 ε ‖Ψ‖₁ ≤ 3 · 2^t · ‖Ψ‖ · √(|U| · |V|)`.
* `CslibFrontier.Communication.Quantum.QuantumProtocol.discrepancy_bound`: logarithmic
  generalized discrepancy lower bound on `entangledQCC F ε`.
-/

public section

namespace CslibFrontier.Communication.Quantum

open Cslib Cslib.BitString Finset Matrix
open scoped Matrix.Norms.L2Operator

/-- A `t`-round entanglement-assisted quantum communication protocol between Alice (`U`) and Bob
(`V`) over a 1-qubit channel `C = ℂ²`, following Yao and Lee–Shraibman
in the one-qubit channel model.

Alice's workspace is `H_A = ℂ^{U × Fin dim}` and Bob's is `H_B = ℂ^{V × Fin dim}`. Starting from
the shared entangled state `∑_w α_w |u, w⟩_{H_A} |0⟩_C |v, w⟩_{H_B}` (`∑_w |α_w|² = 1`), Alice and
Bob alternate applying unitary transformations on `H_A ⊗ C` (even 0-indexed rounds) and `C ⊗ H_B`
(odd 0-indexed rounds). At the end, projecting onto `H_A ⊗ |1⟩_C ⊗ H_B` outputs `-1` with
probability `p²` and `+1` with probability `1 - p²`.
-/
structure QuantumProtocol (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (t : ℕ) where
  /-- Dimension of each party's private workspace register (including prior entanglement). -/
  dim : ℕ
  /-- Amplitudes `α_w` of the prior entangled state `∑_w α_w |u, w⟩ |0⟩ |v, w⟩`. -/
  ent : Fin dim → ℂ
  /-- Normalization `∑_w |α_w|² = 1`. -/
  ent_norm : ∑ w : Fin dim, ‖ent w‖ ^ 2 = 1
  /-- Alice's unitary `U_r` on `H_A ⊗ C` for each round `r` (used when `r.1 % 2 = 0`). -/
  aliceU : Fin t → Matrix ((U × Fin dim) × Bool) ((U × Fin dim) × Bool) ℂ
  /-- Unitarity of Alice's transformations (`U_r U_rᴴ = I`). -/
  aliceU_unitary : ∀ r, aliceU r * (aliceU r)ᴴ = 1
  /-- Bob's unitary `V_r` on `C ⊗ H_B` for each round `r` (used when `r.1 % 2 = 1`). -/
  bobU : Fin t → Matrix (Bool × (V × Fin dim)) (Bool × (V × Fin dim)) ℂ
  /-- Unitarity of Bob's transformations (`V_r V_rᴴ = I`). -/
  bobU_unitary : ∀ r, bobU r * (bobU r)ᴴ = 1

namespace QuantumProtocol

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- Apply a unitary matrix on `H_A ⊗ C` tensored with `I_{H_B}` to a joint state vector. -/
@[expose] def applyAlice {d : ℕ} (M : Matrix ((U × Fin d) × Bool) ((U × Fin d) × Bool) ℂ)
    (ψ : (U × Fin d) × Bool × (V × Fin d) → ℂ) : (U × Fin d) × Bool × (V × Fin d) → ℂ :=
  fun (a, c, b) => ∑ a' : U × Fin d, ∑ c' : Bool, M (a, c) (a', c') * ψ (a', c', b)

/-- Apply `I_{H_A}` tensored with a unitary matrix on `C ⊗ H_B` to a joint state vector. -/
@[expose] def applyBob {d : ℕ} (M : Matrix (Bool × (V × Fin d)) (Bool × (V × Fin d)) ℂ)
    (ψ : (U × Fin d) × Bool × (V × Fin d) → ℂ) : (U × Fin d) × Bool × (V × Fin d) → ℂ :=
  fun (a, c, b) => ∑ c' : Bool, ∑ b' : V × Fin d, M (c, b) (c', b') * ψ (a, c', b')

/-- Initial entangled state `∑_w α_w |u, w⟩_{H_A} |0⟩_C |v, w⟩_{H_B}` on input `(u, v)`. -/
@[expose] def initState {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    (U × Fin P.dim) × Bool × (V × Fin P.dim) → ℂ :=
  fun (a, c, b) => if a.1 = u ∧ b.1 = v ∧ a.2 = b.2 ∧ c = false then P.ent a.2 else 0

/-- Joint state after the first `r` rounds (`r ≤ t`) on input `(u, v)`. -/
@[expose] def stateAfter {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    (r : ℕ) → r ≤ t → ((U × Fin P.dim) × Bool × (V × Fin P.dim) → ℂ)
  | 0, _ => P.initState u v
  | r + 1, hr =>
    let prev := P.stateAfter u v r (Nat.le_of_succ_le hr)
    if r % 2 = 0 then applyAlice (P.aliceU ⟨r, hr⟩) prev
    else applyBob (P.bobU ⟨r, hr⟩) prev

/-- Final state after all `t` rounds on input `(u, v)`. -/
@[expose] def finalState {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    (U × Fin P.dim) × Bool × (V × Fin P.dim) → ℂ :=
  P.stateAfter u v t le_rfl

/-- Probability `p²` of outputting `-1` (projecting the final state onto `H_A ⊗ |1⟩_C ⊗ H_B`). -/
@[expose] noncomputable def negProb {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) : ℝ :=
  ∑ a : U × Fin P.dim, ∑ b : V × Fin P.dim, ‖P.finalState u v (a, true, b)‖ ^ 2

theorem negProb_nonneg {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    0 ≤ P.negProb u v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sum_norm_sq_applyAlice {U' V' : Type*} [Fintype U'] [Fintype V']
    [DecidableEq U'] {d : ℕ}
    {M : Matrix ((U' × Fin d) × Bool) ((U' × Fin d) × Bool) ℂ} (hM : M * Mᴴ = 1)
    (ψ : (U' × Fin d) × Bool × (V' × Fin d) → ℂ) :
    ∑ p, ‖applyAlice M ψ p‖ ^ 2 = ∑ p, ‖ψ p‖ ^ 2 := by
  have hM' : Mᴴ * M = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hM
  have hC : (∑ p, starRingEnd ℂ (applyAlice M ψ p) * applyAlice M ψ p) =
      ∑ p, starRingEnd ℂ (ψ p) * ψ p := by
    have hfix (b : V' × Fin d) :
        (∑ a : U' × Fin d, ∑ c : Bool,
          starRingEnd ℂ (applyAlice M ψ (a, c, b)) * applyAlice M ψ (a, c, b)) =
        ∑ a : U' × Fin d, ∑ c : Bool, starRingEnd ℂ (ψ (a, c, b)) * ψ (a, c, b) := by
      let z : (U' × Fin d) × Bool → ℂ := fun ac => ψ (ac.1, ac.2, b)
      have hlhs : (∑ a : U' × Fin d, ∑ c : Bool,
            starRingEnd ℂ (applyAlice M ψ (a, c, b)) * applyAlice M ψ (a, c, b)) =
          ∑ ac : (U' × Fin d) × Bool, starRingEnd ℂ ((M *ᵥ z) ac) * (M *ᵥ z) ac := by
        symm
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        have hmv : applyAlice M ψ (a, c, b) = (M *ᵥ z) (a, c) := by
          rw [applyAlice, Matrix.mulVec, dotProduct,
            Fintype.sum_prod_type (f := fun i : (U' × Fin d) × Bool => M (a, c) i * z i)]
        rw [hmv]
      have hrhs : (∑ a : U' × Fin d, ∑ c : Bool, starRingEnd ℂ (ψ (a, c, b)) * ψ (a, c, b)) =
          ∑ ac : (U' × Fin d) × Bool, starRingEnd ℂ (z ac) * z ac :=
        (Fintype.sum_prod_type (fun ac : (U' × Fin d) × Bool => starRingEnd ℂ (z ac) * z ac)).symm
      rw [hlhs, hrhs]
      calc ∑ ac, starRingEnd ℂ ((M *ᵥ z) ac) * (M *ᵥ z) ac
          = ∑ ac, (∑ x, starRingEnd ℂ (z x) * Mᴴ x ac) * (∑ y, M ac y * z y) := by
            refine Finset.sum_congr rfl fun ac _ => ?_
            simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply,
              Complex.star_def, mul_comm]
        _ = ∑ x, ∑ y, starRingEnd ℂ (z x) * (∑ ac, Mᴴ x ac * M ac y) * z y := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            simp only [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ac _ => by ring
        _ = ∑ x, starRingEnd ℂ (z x) * z x := by
            simp only [← Matrix.mul_apply, hM', Matrix.one_apply, mul_ite, mul_one, mul_zero,
              ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hreord (f : (U' × Fin d) × Bool × (V' × Fin d) → ℂ) :
        ∑ p, f p = ∑ b : V' × Fin d, ∑ a : U' × Fin d, ∑ c : Bool, f (a, c, b) := by
      rw [Fintype.sum_prod_type]
      conv_lhs => enter [2, a]; rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hreord, hreord]
    exact Finset.sum_congr rfl fun b _ => hfix b
  have hre := congrArg Complex.re hC
  have hterm (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [Complex.re_sum, hterm] using hre

private theorem sum_norm_sq_applyBob {U' V' : Type*} [Fintype U'] [Fintype V']
    [DecidableEq V'] {d : ℕ}
    {M : Matrix (Bool × (V' × Fin d)) (Bool × (V' × Fin d)) ℂ} (hM : M * Mᴴ = 1)
    (ψ : (U' × Fin d) × Bool × (V' × Fin d) → ℂ) :
    ∑ p, ‖applyBob M ψ p‖ ^ 2 = ∑ p, ‖ψ p‖ ^ 2 := by
  have hM' : Mᴴ * M = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hM
  have hC : (∑ p, starRingEnd ℂ (applyBob M ψ p) * applyBob M ψ p) =
      ∑ p, starRingEnd ℂ (ψ p) * ψ p := by
    rw [Fintype.sum_prod_type (f := fun p => starRingEnd ℂ (applyBob M ψ p) * applyBob M ψ p),
      Fintype.sum_prod_type (f := fun p => starRingEnd ℂ (ψ p) * ψ p)]
    refine Finset.sum_congr rfl fun a _ => ?_
    let z : Bool × (V' × Fin d) → ℂ := fun cb => ψ (a, cb)
    have hmv (cb : Bool × (V' × Fin d)) : applyBob M ψ (a, cb) = (M *ᵥ z) cb := by
      rw [applyBob, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [hmv]
    calc ∑ cb, starRingEnd ℂ ((M *ᵥ z) cb) * (M *ᵥ z) cb
        = ∑ cb, (∑ x, starRingEnd ℂ (z x) * Mᴴ x cb) * (∑ y, M cb y * z y) := by
          refine Finset.sum_congr rfl fun cb _ => ?_
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply,
            Complex.star_def, mul_comm]
      _ = ∑ x, ∑ y, starRingEnd ℂ (z x) * (∑ cb, Mᴴ x cb * M cb y) * z y := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun cb _ => by ring
      _ = ∑ x, starRingEnd ℂ (z x) * z x := by
          simp only [← Matrix.mul_apply, hM', Matrix.one_apply, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hre := congrArg Complex.re hC
  have hterm (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [Complex.re_sum, hterm] using hre

theorem sum_norm_sq_stateAfter {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V)
    (r : ℕ) (hr : r ≤ t) :
    ∑ p, ‖P.stateAfter u v r hr p‖ ^ 2 = 1 := by
  induction r with
  | zero =>
    simp only [stateAfter, initState, Fintype.sum_prod_type, Fintype.sum_bool]
    have hzero : ∀ (u' : U) (w : Fin P.dim) (v' : V) (w' : Fin P.dim),
        ‖if u' = u ∧ v' = v ∧ w = w' ∧ true = false then P.ent w else 0‖ ^ 2 = 0 := by
      intros; simp
    simp only [hzero, Finset.sum_const_zero, zero_add]
    calc ∑ u' : U, ∑ w : Fin P.dim, ∑ v' : V, ∑ w' : Fin P.dim,
          ‖if u' = u ∧ v' = v ∧ w = w' ∧ True then P.ent w else 0‖ ^ 2
        = ∑ w : Fin P.dim, ‖P.ent w‖ ^ 2 := by
          rw [Finset.sum_eq_single u]
          · refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_eq_single v]
            · rw [Finset.sum_eq_single w]
              · simp
              · intro w' _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro v' _ hne
              exact Finset.sum_eq_zero fun w' _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 1 := P.ent_norm
  | succ r ih =>
    simp only [stateAfter]
    split_ifs
    · rw [sum_norm_sq_applyAlice (P.aliceU_unitary _), ih (Nat.le_of_succ_le hr)]
    · rw [sum_norm_sq_applyBob (P.bobU_unitary _), ih (Nat.le_of_succ_le hr)]

theorem negProb_le_one {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    P.negProb u v ≤ 1 := by
  have h1 := P.sum_norm_sq_stateAfter u v t le_rfl
  rw [Fintype.sum_prod_type] at h1
  have hsplit : ∑ a : U × Fin P.dim, ∑ cb : Bool × (V × Fin P.dim), ‖P.finalState u v (a, cb)‖ ^ 2 =
      (∑ a : U × Fin P.dim, ∑ b : V × Fin P.dim, ‖P.finalState u v (a, false, b)‖ ^ 2) +
      P.negProb u v := by
    rw [negProb, add_comm]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  have hnn :
      0 ≤ ∑ a : U × Fin P.dim, ∑ b : V × Fin P.dim, ‖P.finalState u v (a, false, b)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ∑ a : U × Fin P.dim,
      ∑ cb : Bool × (V × Fin P.dim), ‖P.finalState u v (a, cb)‖ ^ 2 = 1 at h1
  linarith

/-- A quantum protocol computes `F : U → V → ℝ` (taking values in `{±1}`) with error `ε` when on
every input `(u, v)` it outputs `F u v` with probability at least `1 - ε`. -/
@[expose] def Computes {t : ℕ} (P : QuantumProtocol U V t) (F : U → V → ℝ) (ε : ℝ) : Prop :=
  ∀ u v, (F u v = -1 → 1 - ε ≤ P.negProb u v) ∧ (F u v = 1 → P.negProb u v ≤ ε)

theorem Computes.abs_expected_sub_le {t : ℕ} {P : QuantumProtocol U V t}
    {F : U → V → ℝ} {ε : ℝ} (hF : ∀ u v, F u v = 1 ∨ F u v = -1) (hP : P.Computes F ε)
    (u : U) (v : V) :
    |(1 - 2 * P.negProb u v) - F u v| ≤ 2 * ε := by
  have h0 := P.negProb_nonneg u v
  have h1 := P.negProb_le_one u v
  rcases hF u v with hv | hv
  · have hle := (hP u v).2 hv
    rw [hv, abs_le]; constructor <;> linarith
  · have hge := (hP u v).1 hv
    rw [hv, abs_le]; constructor <;> linarith

/-- Entanglement-assisted quantum communication complexity `Q^*_ε(F)`:
the least number of 1-qubit rounds of an entanglement-assisted quantum protocol computing `F` with
error `ε` (using `WithTop ℕ` or `ℕ`; we prove below that every `{±1}`-valued function on finite
sets has a finite-round zero-error protocol, so `sInf` in `ℕ` is attained). -/
noncomputable def entangledQCC (F : U → V → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | ∃ P : QuantumProtocol U V t, P.Computes F ε}

private theorem perm_matrix_unitary {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (Matrix.of fun x y : α => if x = σ y then (1 : ℂ) else 0) *
      (Matrix.of fun x y : α => if x = σ y then (1 : ℂ) else 0)ᴴ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm x)]
  · simp [eq_comm]
  · intro z _ hz
    have : x ≠ σ z := fun h => hz (by rw [h, σ.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Trivial exact protocol for any function on finite `U, V` (Alice sends her input bit-by-bit in
`2 * ⌈log₂ |U|⌉` rounds, then Bob writes `decide (F u v = -1)` into the channel in 1 round):
this ensures `{t | ∃ P, P.Computes F ε}` is always nonempty for `ε ≥ 0`. -/
theorem exists_quantumProtocol_exact (F : U → V → ℝ) :
    ∃ (t : ℕ) (P : QuantumProtocol U V t), P.Computes F 0 := by
  classical
  -- Encode `U` into `k = Nat.clog 2 (Fintype.card U)` bits, send them in `2 * k` rounds,
  -- then Bob sets channel bit `c := decide (F u v = -1)` in round `2 * k + 1` (odd index!).
  let k : ℕ := Nat.clog 2 (Fintype.card U)
  have hcard : Fintype.card U ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
  let enc : U ↪ BitString k :=
    (Fintype.equivFin U).toEmbedding.trans
      ⟨fun i j => i.1.testBit j.1, by
        intro a b hab
        apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro m
        by_cases hm : m < k
        · exact congrFun hab ⟨m, hm⟩
        · have ha : a.1 < 2 ^ m := lt_of_lt_of_le (lt_of_lt_of_le a.2 hcard)
            (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hm))
          have hb : b.1 < 2 ^ m := lt_of_lt_of_le (lt_of_lt_of_le b.2 hcard)
            (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hm))
          rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]⟩
  -- Workspace type `W = BitString k`, encoded as `Fin (2^k)` via `eW`.
  let W := BitString k
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let w₀ : Fin (Fintype.card W) := eW (fun _ => false)
  -- Alice's unitary at round `r`: if `r = 2 * j` (`j < k`), XOR `enc u j` into channel bit `c`.
  let alicePerm (r : Fin (2 * k + 2)) : Equiv.Perm ((U × Fin (Fintype.card W)) × Bool) :=
    if h : r.1 / 2 < k then
      { toFun := fun ((u, w), c) => ((u, w), c ^^ enc u ⟨r.1 / 2, h⟩)
        invFun := fun ((u, w), c) => ((u, w), c ^^ enc u ⟨r.1 / 2, h⟩)
        left_inv := fun ((u, w), c) => by simp
        right_inv := fun ((u, w), c) => by simp }
    else Equiv.refl _
  -- Bob's unitary at round `r`:
  -- * if `r = 2 * j + 1` (`j < k`), swap channel bit `c` into coordinate `j` of Bob's `W` register;
  -- * if `r = 2 * k + 1`, when `∃ u, enc u = eW.symm w`, XOR `decide (F u v = -1)` into `c`.
  let bobPerm (r : Fin (2 * k + 2)) : Equiv.Perm (Bool × (V × Fin (Fintype.card W))) :=
    if h : r.1 / 2 < k then
      let j : Fin k := ⟨r.1 / 2, h⟩
      { toFun := fun (c, (v, w)) =>
          let bits := eW.symm w
          (bits j, (v, eW (Function.update bits j c)))
        invFun := fun (c, (v, w)) =>
          let bits := eW.symm w
          (bits j, (v, eW (Function.update bits j c)))
        left_inv := fun (c, (v, w)) => by
          ext
          · simp
          · rfl
          · simp [Function.update_idem, Function.update_eq_self]
        right_inv := fun (c, (v, w)) => by
          ext
          · simp
          · rfl
          · simp [Function.update_idem, Function.update_eq_self] }
    else
      { toFun := fun (c, (v, w)) =>
          let out : Bool :=
            if h : ∃ u : U, enc u = eW.symm w then decide (F h.choose v = -1) else false
          (c ^^ out, (v, w))
        invFun := fun (c, (v, w)) =>
          let out : Bool :=
            if h : ∃ u : U, enc u = eW.symm w then decide (F h.choose v = -1) else false
          (c ^^ out, (v, w))
        left_inv := fun (c, (v, w)) => by simp
        right_inv := fun (c, (v, w)) => by simp }
  let P : QuantumProtocol U V (2 * k + 2) :=
    { dim := Fintype.card W
      ent := fun w => if w = w₀ then 1 else 0
      ent_norm := by rw [Finset.sum_eq_single w₀] <;> simp
      aliceU := fun r => Matrix.of fun x y => if x = alicePerm r y then 1 else 0
      aliceU_unitary := fun r => perm_matrix_unitary (alicePerm r)
      bobU := fun r => Matrix.of fun x y => if x = bobPerm r y then 1 else 0
      bobU_unitary := fun r => perm_matrix_unitary (bobPerm r) }
  -- Track the basis state after `2 * j` rounds (`j ≤ k`): channel is `false`, Bob's `W` holds
  -- the first `j` bits of `enc u`.
  let prefixBits (u : U) (j : ℕ) : W := fun idx => if idx.1 < j then enc u idx else false
  have happlyA (r : Fin (2 * k + 2)) (a₀ : U × Fin P.dim) (c₀ : Bool) (b₀ : V × Fin P.dim) :
      applyAlice (P.aliceU r) (fun p => if p = (a₀, c₀, b₀) then 1 else 0) =
        fun p => if p = ((alicePerm r (a₀, c₀)).1, (alicePerm r (a₀, c₀)).2, b₀) then 1 else 0 := by
    funext ⟨a, c, b⟩
    simp only [applyAlice, P, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single c₀]
      · by_cases hb : b = b₀
        · subst hb
          simp only [Prod.mk.injEq, and_true, ↓reduceIte]
          by_cases h : (a, c) = alicePerm r (a₀, c₀)
          · obtain ⟨ha, hc⟩ := Prod.mk.inj h
            simp [ha, hc]
          · have h' : ¬(a = (alicePerm r (a₀, c₀)).1 ∧ c = (alicePerm r (a₀, c₀)).2) :=
              fun ⟨ha, hc⟩ => h (Prod.ext ha hc)
            simp [h, h']
        · simp [hb]
      · intro c' _ hc'; simp [hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  have happlyB (r : Fin (2 * k + 2)) (a₀ : U × Fin P.dim) (c₀ : Bool) (b₀ : V × Fin P.dim) :
      applyBob (P.bobU r) (fun p => if p = (a₀, c₀, b₀) then 1 else 0) =
        fun p => if p = (a₀, (bobPerm r (c₀, b₀)).1, (bobPerm r (c₀, b₀)).2) then 1 else 0 := by
    funext ⟨a, c, b⟩
    simp only [applyBob, P, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single c₀]
    · rw [Finset.sum_eq_single b₀]
      · by_cases ha : a = a₀
        · subst ha
          simp only [Prod.mk.injEq, true_and, ↓reduceIte]
          by_cases h : (c, b) = bobPerm r (c₀, b₀)
          · obtain ⟨hc, hb⟩ := Prod.mk.inj h
            simp [hc, hb]
          · have h' : ¬(c = (bobPerm r (c₀, b₀)).1 ∧ b = (bobPerm r (c₀, b₀)).2) :=
              fun ⟨hc, hb⟩ => h (Prod.ext hc hb)
            simp [h, h']
        · simp [ha]
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [hc']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hloop (u : U) (v : V) : ∀ (j : ℕ) (hj : j ≤ k),
      P.stateAfter u v (2 * j) (by omega) =
        fun p => if p = ((u, w₀), false, (v, eW (prefixBits u j))) then 1 else 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      funext ⟨a, c, b⟩
      have hp0 : prefixBits u 0 = fun _ => false := funext fun _ => by simp [prefixBits]
      simp only [stateAfter, initState, P, hp0, w₀]
      by_cases h : (a, c, b) = ((u, eW fun _ => false), false, (v, eW fun _ => false))
      · rcases Prod.mk.inj h with ⟨rfl, rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte]
        split_ifs with h1 h2
        · exfalso; apply h
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
          simp only at h1 h2
          rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
          subst h2; rfl
        · rfl
        · rfl
    | succ j ih =>
      intro hj
      have hjlt : j < k := by omega
      have hstep1 : P.stateAfter u v (2 * j + 1) (by omega) =
          fun p => if p = ((u, w₀), enc u ⟨j, hjlt⟩, (v, eW (prefixBits u j))) then 1 else 0 := by
        rw [stateAfter]
        simp only [show 2 * j % 2 = 0 by omega, ↓reduceIte, ih (by omega)]
        rw [happlyA]
        have hdiv : (2 * j) / 2 = j := by omega
        funext p
        simp only [alicePerm, hdiv, hjlt, ↓reduceDIte, Equiv.coe_fn_mk, Bool.false_xor]
      have hstep2 : P.stateAfter u v (2 * j + 2) (by omega) =
          fun p => if p = ((u, w₀), false, (v, eW (prefixBits u (j + 1)))) then 1 else 0 := by
        rw [stateAfter]
        simp only [show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte, hstep1]
        rw [happlyB]
        have hdiv : (2 * j + 1) / 2 = j := by omega
        have hbit : prefixBits u j ⟨j, hjlt⟩ = false := by simp [prefixBits]
        have hupd : Function.update (prefixBits u j) ⟨j, hjlt⟩ (enc u ⟨j, hjlt⟩) =
            prefixBits u (j + 1) := by
          funext idx
          by_cases hidx : idx = ⟨j, hjlt⟩
          · subst hidx; simp [prefixBits]
          · have hne : idx.1 ≠ j := fun h => hidx (Fin.ext h)
            simp only [Function.update_of_ne hidx, prefixBits]
            have hiff : idx.1 < j ↔ idx.1 < j + 1 := by omega
            simp [hiff]
        funext p
        simp only [bobPerm, hdiv, hjlt, ↓reduceDIte, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
          hbit, hupd]
      exact hstep2
  -- Evaluate the final state after round `2 * k` (Alice no-op) and `2 * k + 1` (Bob computes `F`).
  refine ⟨2 * k + 2, P, fun u v => ?_⟩
  have h2k := hloop u v k le_rfl
  have hfull : prefixBits u k = enc u := funext fun idx => by simp [prefixBits, idx.2]
  rw [hfull] at h2k
  have h2k1 : P.stateAfter u v (2 * k + 1) (by omega) =
      fun p => if p = ((u, w₀), false, (v, eW (enc u))) then 1 else 0 := by
    rw [stateAfter]
    simp only [show 2 * k % 2 = 0 by omega, ↓reduceIte, h2k]
    rw [happlyA]
    funext p
    simp only [alicePerm, show ¬ (2 * k) / 2 < k by omega, ↓reduceDIte, Equiv.refl_apply]
  have hfin : P.finalState u v =
      fun p => if p = ((u, w₀), decide (F u v = -1), (v, eW (enc u))) then 1 else 0 := by
    unfold finalState
    rw [stateAfter]
    simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte, h2k1]
    rw [happlyB]
    have hndiv : ¬ (2 * k + 1) / 2 < k := by omega
    have hex : ∃ u' : U, enc u' = enc u := ⟨u, rfl⟩
    have hch : hex.choose = u := enc.injective hex.choose_spec
    funext p
    simp only [bobPerm, hndiv, ↓reduceDIte, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hex, hch,
      Bool.false_xor]
  have hprob : P.negProb u v = if F u v = -1 then 1 else 0 := by
    unfold negProb
    rw [hfin]
    by_cases hneg : F u v = -1
    · simp only [hneg, decide_true, ↓reduceIte]
      rw [Finset.sum_eq_single (u, w₀)]
      · rw [Finset.sum_eq_single (v, eW (enc u))]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hneg]
  rw [hprob]
  constructor
  · intro h; simp [h]
  · intro h
    have hne : F u v ≠ -1 := by linarith
    simp [hne]

theorem entangledQCC_le {t : ℕ} {P : QuantumProtocol U V t} {F : U → V → ℝ} {ε : ℝ}
    (hP : P.Computes F ε) : entangledQCC F ε ≤ t :=
  Nat.sInf_le ⟨P, hP⟩

theorem exists_quantumProtocol_eq_entangledQCC {F : U → V → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ P : QuantumProtocol U V (entangledQCC F ε), P.Computes F ε := by
  have hne : {t : ℕ | ∃ P : QuantumProtocol U V t, P.Computes F ε}.Nonempty := by
    obtain ⟨t, P, hP⟩ := exists_quantumProtocol_exact F
    exact ⟨t, P, fun u v => ⟨fun h => by linarith [(hP u v).1 h],
      fun h => by linarith [(hP u v).2 h]⟩⟩
  exact Nat.sInf_mem hne


section GeneralizedDiscrepancy

variable {t : ℕ} (P : QuantumProtocol U V t)

/-- Number of Alice turns (even indices `0, 2, ...`) among the first `r` rounds. -/
private def aliceTurns (r : ℕ) : ℕ := (r + 1) / 2

/-- Number of Bob turns (odd indices `1, 3, ...`) among the first `r` rounds. -/
private def bobTurns (r : ℕ) : ℕ := r / 2

private theorem aliceTurns_add_bobTurns (r : ℕ) : aliceTurns r + bobTurns r = r := by
  unfold aliceTurns bobTurns; omega

/-- The channel bit after `r` rounds for a history `h : BitString r` (`false` when `r = 0`). -/
private def lastBit : (r : ℕ) → BitString r → Bool
  | 0, _ => false
  | r + 1, h => h (Fin.last r)

/-- Alice's operator `A_h(u) : ℂ^{Fin dim} → ℂ^{U × Fin dim}` along channel history `h`. -/
private def aliceOp : (r : ℕ) → r ≤ t → BitString r → U →
    Matrix (U × Fin P.dim) (Fin P.dim) ℂ
  | 0, _, _, u => Matrix.of fun a w => if a = (u, w) then 1 else 0
  | r + 1, hr, h, u =>
    let prev := aliceOp r (Nat.le_of_succ_le hr) (Fin.init h) u
    if r % 2 = 0 then
      let cPrev := lastBit r (Fin.init h)
      let cNew := h (Fin.last r)
      (Matrix.of fun a a' => P.aliceU ⟨r, hr⟩ (a, cNew) (a', cPrev)) * prev
    else prev

/-- Bob's operator `B_h(v) : ℂ^{Fin dim} → ℂ^{V × Fin dim}` along channel history `h`. -/
private def bobOp : (r : ℕ) → r ≤ t → BitString r → V →
    Matrix (V × Fin P.dim) (Fin P.dim) ℂ
  | 0, _, _, v => Matrix.of fun b w => if b = (v, w) then 1 else 0
  | r + 1, hr, h, v =>
    let prev := bobOp r (Nat.le_of_succ_le hr) (Fin.init h) v
    if r % 2 = 0 then prev
    else
      let cPrev := lastBit r (Fin.init h)
      let cNew := h (Fin.last r)
      (Matrix.of fun b b' => P.bobU ⟨r, hr⟩ (cNew, b) (cPrev, b')) * prev

/-- Helper equivalence splitting `BitString (r + 1)` into `BitString r × Bool`. -/
private def snocEquiv (r : ℕ) : BitString (r + 1) ≃ BitString r × Bool where
  toFun h := (Fin.init h, h (Fin.last r))
  invFun p := Fin.snoc p.1 p.2
  left_inv h := Fin.snoc_init_self h
  right_inv p := Prod.ext (by simp) (by simp)

private theorem snocEquiv_symm_apply (r : ℕ) (p : BitString r × Bool) :
    (snocEquiv r).symm p = Fin.snoc p.1 p.2 := rfl

/-- **Yao–Kremer state decomposition** (`r ≤ t`): the state after `r` rounds splits as a sum over
channel histories `h ∈ {0, 1}^r` ending in `c` of Alice-local times Bob-local operators acting on
the entangled state. -/
private theorem stateAfter_eq_sum_ops (u : U) (v : V) :
    ∀ (r : ℕ) (hr : r ≤ t) (a : U × Fin P.dim) (c : Bool) (b : V × Fin P.dim),
      P.stateAfter u v r hr (a, c, b) =
        ∑ h : BitString r with lastBit r h = c,
          ∑ w : Fin P.dim, P.ent w * aliceOp P r hr h u a w * bobOp P r hr h v b w := by
  intro r
  induction r with
  | zero =>
    intro hr a c b
    simp only [stateAfter, initState, lastBit, aliceOp, bobOp, Matrix.of_apply]
    by_cases hc : c = false
    · subst hc
      simp only [Finset.filter_true, Finset.univ_unique, Finset.sum_singleton]
      rcases a with ⟨u', wA⟩; rcases b with ⟨v', wB⟩
      by_cases hcond : u' = u ∧ v' = v ∧ wA = wB
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        simp only [true_and, ↓reduceIte]
        rw [Finset.sum_eq_single wA]
        · simp
        · intro w _ hw; simp [Ne.symm hw]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [and_true, hcond, ↓reduceIte]
        symm
        exact Finset.sum_eq_zero fun w _ => by
          by_cases h1 : (u', wA) = (u, w)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
            have h2 : (v', wB) ≠ (v, wA) := fun h =>
              hcond ⟨rfl, (Prod.mk.inj h).1, (Prod.mk.inj h).2.symm⟩
            simp [h2]
          · simp [h1]
    · simp [hc]
  | succ r ih =>
    intro hr a c b
    have hr' : r ≤ t := Nat.le_of_succ_le hr
    have hsum_hist (g : BitString (r + 1) → ℂ) :
        (∑ h : BitString (r + 1) with lastBit (r + 1) h = c, g h) =
        ∑ h' : BitString r, g (Fin.snoc h' c) := by
      rw [Finset.sum_filter, ← Fintype.sum_equiv (snocEquiv r).symm _ _ (fun _ => rfl),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [snocEquiv, lastBit]
      · intro c' _ hc'; simp [snocEquiv, lastBit, hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_hist]
    simp only [stateAfter]
    split_ifs with hpar
    · simp only [applyAlice, ih hr', aliceOp, bobOp, hpar, ↓reduceIte, Fin.init_snoc,
        Fin.snoc_last, Matrix.mul_apply, Matrix.of_apply]
      calc ∑ a' : U × Fin P.dim, ∑ c' : Bool, P.aliceU ⟨r, hr⟩ (a, c) (a', c') *
            ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, P.ent w * aliceOp P r hr' h' u a' w * bobOp P r hr' h' v b w
          = ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim,
                P.ent w * (∑ a' : U × Fin P.dim, P.aliceU ⟨r, hr⟩ (a, c) (a', c') *
                  aliceOp P r hr' h' u a' w) * bobOp P r hr' h' v b w := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ => ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            simp only [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a' _ => by ring
        _ = ∑ h' : BitString r, ∑ w : Fin P.dim,
              P.ent w * (∑ a' : U × Fin P.dim,
                P.aliceU ⟨r, hr⟩ (a, c) (a', lastBit r h') * aliceOp P r hr' h' u a' w) *
                bobOp P r hr' h' v b w := by
            calc ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
                  ∑ w : Fin P.dim,
                    P.ent w * (∑ a' : U × Fin P.dim, P.aliceU ⟨r, hr⟩ (a, c) (a', c') *
                      aliceOp P r hr' h' u a' w) * bobOp P r hr' h' v b w
                = ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
                    ∑ w : Fin P.dim,
                      P.ent w * (∑ a' : U × Fin P.dim,
                        P.aliceU ⟨r, hr⟩ (a, c) (a', lastBit r h') * aliceOp P r hr' h' u a' w) *
                        bobOp P r hr' h' v b w :=
                  Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun h' hh' => by
                    rw [(Finset.mem_filter.mp hh').2]
              _ = _ := Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r) _
    · simp only [applyBob, ih hr', aliceOp, bobOp, hpar, ↓reduceIte, Fin.init_snoc,
        Fin.snoc_last, Matrix.mul_apply, Matrix.of_apply]
      calc ∑ c' : Bool, ∑ b' : V × Fin P.dim, P.bobU ⟨r, hr⟩ (c, b) (c', b') *
            ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, P.ent w * aliceOp P r hr' h' u a w * bobOp P r hr' h' v b' w
          = ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim,
                P.ent w * aliceOp P r hr' h' u a w *
                  (∑ b' : V × Fin P.dim, P.bobU ⟨r, hr⟩ (c, b) (c', b') *
                    bobOp P r hr' h' v b' w) := by
            refine Finset.sum_congr rfl fun c' _ => ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            refine Finset.sum_congr rfl fun b' _ => by ring
        _ = ∑ h' : BitString r, ∑ w : Fin P.dim,
              P.ent w * aliceOp P r hr' h' u a w *
                (∑ b' : V × Fin P.dim,
                  P.bobU ⟨r, hr⟩ (c, b) (lastBit r h', b') * bobOp P r hr' h' v b' w) := by
            calc ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
                  ∑ w : Fin P.dim,
                    P.ent w * aliceOp P r hr' h' u a w *
                      (∑ b' : V × Fin P.dim, P.bobU ⟨r, hr⟩ (c, b) (c', b') *
                        bobOp P r hr' h' v b' w)
                = ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
                    ∑ w : Fin P.dim,
                      P.ent w * aliceOp P r hr' h' u a w *
                        (∑ b' : V × Fin P.dim,
                          P.bobU ⟨r, hr⟩ (c, b) (lastBit r h', b') * bobOp P r hr' h' v b' w) :=
                  Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun h' hh' => by
                    rw [(Finset.mem_filter.mp hh').2]
              _ = _ := Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r) _

/-- Gram upper bound for Alice's operators:
`∑_{h : lastBit h = c} ‖A_hᴴ z‖² ≤ 2^{bobTurns r} ‖z‖²`. -/
private theorem sum_norm_sq_aliceOp_conjTranspose (u : U) :
    ∀ (r : ℕ) (hr : r ≤ t) (c : Bool) (z : U × Fin P.dim → ℂ),
      ∑ h : BitString r with lastBit r h = c, ∑ w : Fin P.dim,
          ‖((aliceOp P r hr h u)ᴴ *ᵥ z) w‖ ^ 2 ≤
        (2 : ℝ) ^ (bobTurns r) * ∑ a : U × Fin P.dim, ‖z a‖ ^ 2 := by
  intro r
  induction r with
  | zero =>
    intro hr c z
    simp only [bobTurns, Nat.zero_div, pow_zero, one_mul, aliceOp]
    by_cases hc : c = false
    · subst hc
      have htrue : ∀ h : BitString 0, lastBit 0 h = false := fun _ => rfl
      rw [Finset.filter_true_of_mem fun h _ => htrue h, Finset.univ_unique, Finset.sum_singleton]
      have hmv (w : Fin P.dim) :
          ((Matrix.of fun (a : U × Fin P.dim) (w' : Fin P.dim) =>
              if a = (u, w') then (1 : ℂ) else 0)ᴴ *ᵥ z) w =
            z (u, w) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def,
          Matrix.of_apply, apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single (u, w)]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hmv]
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun u' => ∑ w : Fin P.dim, ‖z (u', w)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ u)
    · have hemp : (Finset.univ.filter fun h : BitString 0 => lastBit 0 h = c) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ => Ne.symm hc
      rw [hemp, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  | succ r ih =>
    intro hr c z
    have hr' : r ≤ t := Nat.le_of_succ_le hr
    have hsum_hist (g : BitString (r + 1) → ℝ) :
        (∑ h : BitString (r + 1) with lastBit (r + 1) h = c, g h) =
        ∑ h' : BitString r, g (Fin.snoc h' c) := by
      rw [Finset.sum_filter, ← Fintype.sum_equiv (snocEquiv r).symm _ _ (fun _ => rfl),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [snocEquiv, lastBit]
      · intro c' _ hc'; simp [snocEquiv, lastBit, hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_hist]
    by_cases hpar : r % 2 = 0
    · have hbt : bobTurns (r + 1) = bobTurns r := by unfold bobTurns; omega
      rw [hbt]
      let z' (c' : Bool) : U × Fin P.dim → ℂ :=
        (Matrix.of fun a a' => P.aliceU ⟨r, hr⟩ (a, c) (a', c'))ᴴ *ᵥ z
      have hstep (h' : BitString r) :
          (aliceOp P (r + 1) hr (Fin.snoc h' c) u)ᴴ *ᵥ z =
            (aliceOp P r hr' h' u)ᴴ *ᵥ z' (lastBit r h') := by
        simp only [aliceOp, hpar, ↓reduceIte, Fin.init_snoc, Fin.snoc_last,
          Matrix.conjTranspose_mul, Matrix.mulVec_mulVec, z']
      simp_rw [hstep]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r)]
      have hfib : (∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
            ∑ w : Fin P.dim, ‖((aliceOp P r hr' h' u)ᴴ *ᵥ z' (lastBit r h')) w‖ ^ 2) ≤
          (2 : ℝ) ^ (bobTurns r) * ∑ c' : Bool, ∑ a : U × Fin P.dim, ‖z' c' a‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c' _ => ?_
        have hcongr : (∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, ‖((aliceOp P r hr' h' u)ᴴ *ᵥ z' (lastBit r h')) w‖ ^ 2) =
            ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, ‖((aliceOp P r hr' h' u)ᴴ *ᵥ z' c') w‖ ^ 2 :=
          Finset.sum_congr rfl fun h' hh' => by rw [(Finset.mem_filter.mp hh').2]
        rw [hcongr]
        exact ih hr' c' (z' c')
      have hunit_z : (∑ c' : Bool, ∑ a' : U × Fin P.dim, ‖z' c' a'‖ ^ 2) =
          ∑ a : U × Fin P.dim, ‖z a‖ ^ 2 := by
        let wvec : (U × Fin P.dim) × Bool → ℂ := fun (a, c₂) => if c₂ = c then z a else 0
        have hrel (a' : U × Fin P.dim) (c' : Bool) :
            z' c' a' = ((P.aliceU ⟨r, hr⟩)ᴴ *ᵥ wvec) (a', c') := by
          simp only [z', Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply,
            wvec]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single c]
          · simp
          · intro c₂ _ hc₂; simp [hc₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hnorm_C :
            (∑ p : (U × Fin P.dim) × Bool,
              starRingEnd ℂ (((P.aliceU ⟨r, hr⟩)ᴴ *ᵥ wvec) p) * ((P.aliceU ⟨r, hr⟩)ᴴ *ᵥ wvec) p) =
            ∑ p : (U × Fin P.dim) × Bool, starRingEnd ℂ (wvec p) * wvec p := by
          calc ∑ p, starRingEnd ℂ (((P.aliceU ⟨r, hr⟩)ᴴ *ᵥ wvec) p) *
                ((P.aliceU ⟨r, hr⟩)ᴴ *ᵥ wvec) p
              = ∑ p, (∑ x, starRingEnd ℂ (wvec x) * P.aliceU ⟨r, hr⟩ x p) *
                  (∑ y, (P.aliceU ⟨r, hr⟩)ᴴ p y * wvec y) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply,
                  Complex.star_def, starRingEnd_self_apply, mul_comm]
            _ = ∑ x, ∑ y, starRingEnd ℂ (wvec x) *
                  (∑ p, P.aliceU ⟨r, hr⟩ x p * (P.aliceU ⟨r, hr⟩)ᴴ p y) * wvec y := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => ?_
                simp only [Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => by ring
            _ = ∑ x, starRingEnd ℂ (wvec x) * wvec x := by
                simp only [← Matrix.mul_apply, P.aliceU_unitary ⟨r, hr⟩, Matrix.one_apply,
                  mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
                  Finset.mem_univ, ↓reduceIte]
        have hre := congrArg Complex.re hnorm_C
        have hterm (x : ℂ) : (starRingEnd ℂ x * x).re = ‖x‖ ^ 2 := by
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simp only [Complex.re_sum, hterm] at hre
        conv at hre => lhs; rw [Fintype.sum_prod_type]
        conv at hre => rhs; rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp_rw [hrel]
        rw [hre]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single c]
        · simp [wvec]
        · intro c₂ _ hc₂; simp [wvec, hc₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      rwa [hunit_z] at hfib
    · have hbt : bobTurns (r + 1) = bobTurns r + 1 := by unfold bobTurns; omega
      rw [hbt, pow_succ', mul_assoc]
      simp only [aliceOp, hpar, ↓reduceIte, Fin.init_snoc]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r), Fintype.sum_bool]
      have h0 := ih hr' false z
      have h1 := ih hr' true z
      linarith

/-- Symmetric Gram upper bound for Bob's operators:
`∑_{h : lastBit h = c} ‖B_hᴴ z‖² ≤ 2^{aliceTurns r} ‖z‖²`. -/
private theorem sum_norm_sq_bobOp_conjTranspose (v : V) :
    ∀ (r : ℕ) (hr : r ≤ t) (c : Bool) (z : V × Fin P.dim → ℂ),
      ∑ h : BitString r with lastBit r h = c, ∑ w : Fin P.dim,
          ‖((bobOp P r hr h v)ᴴ *ᵥ z) w‖ ^ 2 ≤
        (2 : ℝ) ^ (aliceTurns r) * ∑ b : V × Fin P.dim, ‖z b‖ ^ 2 := by
  intro r
  induction r with
  | zero =>
    intro hr c z
    rw [show aliceTurns 0 = 0 by rfl]
    simp only [pow_zero, one_mul, bobOp]
    by_cases hc : c = false
    · subst hc
      have htrue : ∀ h : BitString 0, lastBit 0 h = false := fun _ => rfl
      rw [Finset.filter_true_of_mem fun h _ => htrue h, Finset.univ_unique, Finset.sum_singleton]
      have hmv (w : Fin P.dim) :
          ((Matrix.of fun (b : V × Fin P.dim) (w' : Fin P.dim) =>
              if b = (v, w') then (1 : ℂ) else 0)ᴴ *ᵥ z) w =
            z (v, w) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def,
          Matrix.of_apply, apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single (v, w)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hmv]
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun v' => ∑ w : Fin P.dim, ‖z (v', w)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ v)
    · have hemp : (Finset.univ.filter fun h : BitString 0 => lastBit 0 h = c) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ => Ne.symm hc
      rw [hemp, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  | succ r ih =>
    intro hr c z
    have hr' : r ≤ t := Nat.le_of_succ_le hr
    have hsum_hist (g : BitString (r + 1) → ℝ) :
        (∑ h : BitString (r + 1) with lastBit (r + 1) h = c, g h) =
        ∑ h' : BitString r, g (Fin.snoc h' c) := by
      rw [Finset.sum_filter, ← Fintype.sum_equiv (snocEquiv r).symm _ _ (fun _ => rfl),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [snocEquiv, lastBit]
      · intro c' _ hc'; simp [snocEquiv, lastBit, hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_hist]
    by_cases hpar : r % 2 = 0
    · have hat : aliceTurns (r + 1) = aliceTurns r + 1 := by unfold aliceTurns; omega
      rw [hat, pow_succ', mul_assoc]
      simp only [bobOp, hpar, ↓reduceIte, Fin.init_snoc]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r), Fintype.sum_bool]
      have h0 := ih hr' false z
      have h1 := ih hr' true z
      linarith
    · have hat : aliceTurns (r + 1) = aliceTurns r := by unfold aliceTurns; omega
      rw [hat]
      let z' (c' : Bool) : V × Fin P.dim → ℂ :=
        (Matrix.of fun b b' => P.bobU ⟨r, hr⟩ (c, b) (c', b'))ᴴ *ᵥ z
      have hstep (h' : BitString r) :
          (bobOp P (r + 1) hr (Fin.snoc h' c) v)ᴴ *ᵥ z =
            (bobOp P r hr' h' v)ᴴ *ᵥ z' (lastBit r h') := by
        simp only [bobOp, hpar, ↓reduceIte, Fin.init_snoc, Fin.snoc_last, Matrix.conjTranspose_mul,
          Matrix.mulVec_mulVec, z']
      simp_rw [hstep]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r)]
      have hfib : (∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
            ∑ w : Fin P.dim, ‖((bobOp P r hr' h' v)ᴴ *ᵥ z' (lastBit r h')) w‖ ^ 2) ≤
          (2 : ℝ) ^ (aliceTurns r) * ∑ c' : Bool, ∑ b : V × Fin P.dim, ‖z' c' b‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c' _ => ?_
        have hcongr : (∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, ‖((bobOp P r hr' h' v)ᴴ *ᵥ z' (lastBit r h')) w‖ ^ 2) =
            ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, ‖((bobOp P r hr' h' v)ᴴ *ᵥ z' c') w‖ ^ 2 :=
          Finset.sum_congr rfl fun h' hh' => by rw [(Finset.mem_filter.mp hh').2]
        rw [hcongr]
        exact ih hr' c' (z' c')
      have hunit_z : (∑ c' : Bool, ∑ b' : V × Fin P.dim, ‖z' c' b'‖ ^ 2) =
          ∑ b : V × Fin P.dim, ‖z b‖ ^ 2 := by
        let wvec : Bool × (V × Fin P.dim) → ℂ := fun (c₂, b) => if c₂ = c then z b else 0
        have hrel (c' : Bool) (b' : V × Fin P.dim) :
            z' c' b' = ((P.bobU ⟨r, hr⟩)ᴴ *ᵥ wvec) (c', b') := by
          simp only [z', Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply,
            wvec]
          conv_rhs => rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single c]
          · simp
          · intro c₂ _ hc₂; exact Finset.sum_eq_zero fun _ _ => by simp [hc₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hnorm_C :
            (∑ p : Bool × (V × Fin P.dim),
              starRingEnd ℂ (((P.bobU ⟨r, hr⟩)ᴴ *ᵥ wvec) p) * ((P.bobU ⟨r, hr⟩)ᴴ *ᵥ wvec) p) =
            ∑ p : Bool × (V × Fin P.dim), starRingEnd ℂ (wvec p) * wvec p := by
          calc ∑ p, starRingEnd ℂ (((P.bobU ⟨r, hr⟩)ᴴ *ᵥ wvec) p) * ((P.bobU ⟨r, hr⟩)ᴴ *ᵥ wvec) p
              = ∑ p, (∑ x, starRingEnd ℂ (wvec x) * P.bobU ⟨r, hr⟩ x p) *
                  (∑ y, (P.bobU ⟨r, hr⟩)ᴴ p y * wvec y) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply,
                  Complex.star_def, starRingEnd_self_apply, mul_comm]
            _ = ∑ x, ∑ y, starRingEnd ℂ (wvec x) *
                  (∑ p, P.bobU ⟨r, hr⟩ x p * (P.bobU ⟨r, hr⟩)ᴴ p y) * wvec y := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => ?_
                simp only [Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => by ring
            _ = ∑ x, starRingEnd ℂ (wvec x) * wvec x := by
                simp only [← Matrix.mul_apply, P.bobU_unitary ⟨r, hr⟩, Matrix.one_apply,
                  mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
                  Finset.mem_univ, ↓reduceIte]
        have hre := congrArg Complex.re hnorm_C
        have hterm (x : ℂ) : (starRingEnd ℂ x * x).re = ‖x‖ ^ 2 := by
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simp only [Complex.re_sum, hterm] at hre
        conv at hre => lhs; rw [Fintype.sum_prod_type]
        conv at hre => rhs; rw [Fintype.sum_prod_type]
        simp_rw [hrel]
        rw [hre, Finset.sum_eq_single c]
        · simp [wvec]
        · intro c₂ _ hc₂; exact Finset.sum_eq_zero fun _ _ => by simp [wvec, hc₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      rwa [hunit_z] at hfib

/-- Column-norm identity for Alice's operators: `∑_h ‖A_h e_w‖² = 2^{bobTurns r}`. -/
private theorem sum_norm_sq_aliceOp_col (u : U) (w : Fin P.dim) :
    ∀ (r : ℕ) (hr : r ≤ t),
      ∑ h : BitString r, ∑ a : U × Fin P.dim, ‖aliceOp P r hr h u a w‖ ^ 2 =
        (2 : ℝ) ^ (bobTurns r) := by
  intro r
  induction r with
  | zero =>
    intro hr
    simp only [bobTurns, Nat.zero_div, pow_zero, aliceOp, Matrix.of_apply, Finset.univ_unique,
      Finset.sum_singleton]
    rw [Finset.sum_eq_single (u, w)]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ r ih =>
    intro hr
    have hr' : r ≤ t := Nat.le_of_succ_le hr
    rw [← Fintype.sum_equiv (snocEquiv r).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    by_cases hpar : r % 2 = 0
    · have hbt : bobTurns (r + 1) = bobTurns r := by unfold bobTurns; omega
      rw [hbt, ← ih hr']
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [snocEquiv_symm_apply, aliceOp, hpar, ↓reduceIte, Fin.init_snoc, Fin.snoc_last]
      let cPrev := lastBit r h'
      let vvec : (U × Fin P.dim) × Bool → ℂ :=
        fun (a', c') => if c' = cPrev then aliceOp P r hr' h' u a' w else 0
      have hmv (c : Bool) (a : U × Fin P.dim) :
          ((Matrix.of fun a₁ a' => P.aliceU ⟨r, hr⟩ (a₁, c) (a', cPrev)) *
              aliceOp P r hr' h' u) a w =
            (P.aliceU ⟨r, hr⟩ *ᵥ vvec) (a, c) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, vvec]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single cPrev]
        · simp
        · intro c' _ hc'; simp [hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hU' : (P.aliceU ⟨r, hr⟩)ᴴ * P.aliceU ⟨r, hr⟩ = 1 :=
        (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (P.aliceU_unitary ⟨r, hr⟩)
      have hnorm_C :
          (∑ p : (U × Fin P.dim) × Bool,
            starRingEnd ℂ ((P.aliceU ⟨r, hr⟩ *ᵥ vvec) p) * (P.aliceU ⟨r, hr⟩ *ᵥ vvec) p) =
          ∑ p : (U × Fin P.dim) × Bool, starRingEnd ℂ (vvec p) * vvec p := by
        calc ∑ p, starRingEnd ℂ ((P.aliceU ⟨r, hr⟩ *ᵥ vvec) p) * (P.aliceU ⟨r, hr⟩ *ᵥ vvec) p
            = ∑ p, (∑ x, starRingEnd ℂ (vvec x) * (P.aliceU ⟨r, hr⟩)ᴴ x p) *
                (∑ y, P.aliceU ⟨r, hr⟩ p y * vvec y) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply,
                Complex.star_def, mul_comm]
          _ = ∑ x, ∑ y, starRingEnd ℂ (vvec x) *
                (∑ p, (P.aliceU ⟨r, hr⟩)ᴴ x p * P.aliceU ⟨r, hr⟩ p y) * vvec y := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              simp only [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => by ring
          _ = ∑ x, starRingEnd ℂ (vvec x) * vvec x := by
              simp only [← Matrix.mul_apply, hU', Matrix.one_apply, mul_ite, mul_one, mul_zero,
                ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hre := congrArg Complex.re hnorm_C
      have hterm (x : ℂ) : (starRingEnd ℂ x * x).re = ‖x‖ ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp only [Complex.re_sum, hterm] at hre
      conv at hre => lhs; rw [Fintype.sum_prod_type]
      conv at hre => rhs; rw [Fintype.sum_prod_type]
      trans ∑ c : Bool, ∑ a : U × Fin P.dim, ‖(P.aliceU ⟨r, hr⟩ *ᵥ vvec) (a, c)‖ ^ 2
      · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
          congrArg (fun x => ‖x‖ ^ 2) (hmv c a)
      rw [Finset.sum_comm, hre]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single cPrev]
      · simp [vvec]
      · intro c' _ hc'; simp [vvec, hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hbt : bobTurns (r + 1) = bobTurns r + 1 := by unfold bobTurns; omega
      rw [hbt, pow_succ', ← ih hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp [snocEquiv_symm_apply, aliceOp, hpar, two_mul]

/-- Symmetric column-norm identity for Bob's operators: `∑_h ‖B_h e_w‖² = 2^{aliceTurns r}`. -/
private theorem sum_norm_sq_bobOp_col (v : V) (w : Fin P.dim) :
    ∀ (r : ℕ) (hr : r ≤ t),
      ∑ h : BitString r, ∑ b : V × Fin P.dim, ‖bobOp P r hr h v b w‖ ^ 2 =
        (2 : ℝ) ^ (aliceTurns r) := by
  intro r
  induction r with
  | zero =>
    intro hr
    rw [show aliceTurns 0 = 0 by rfl]
    simp only [pow_zero, bobOp, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    rw [Finset.sum_eq_single (v, w)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ r ih =>
    intro hr
    have hr' : r ≤ t := Nat.le_of_succ_le hr
    rw [← Fintype.sum_equiv (snocEquiv r).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    by_cases hpar : r % 2 = 0
    · have hat : aliceTurns (r + 1) = aliceTurns r + 1 := by unfold aliceTurns; omega
      rw [hat, pow_succ', ← ih hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp [snocEquiv_symm_apply, bobOp, hpar, two_mul]
    · have hat : aliceTurns (r + 1) = aliceTurns r := by unfold aliceTurns; omega
      rw [hat, ← ih hr']
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [snocEquiv_symm_apply, bobOp, hpar, ↓reduceIte, Fin.init_snoc, Fin.snoc_last]
      let cPrev := lastBit r h'
      let vvec : Bool × (V × Fin P.dim) → ℂ :=
        fun (c', b') => if c' = cPrev then bobOp P r hr' h' v b' w else 0
      have hmv (c : Bool) (b : V × Fin P.dim) :
          ((Matrix.of fun b₁ b' => P.bobU ⟨r, hr⟩ (c, b₁) (cPrev, b')) *
              bobOp P r hr' h' v) b w =
            (P.bobU ⟨r, hr⟩ *ᵥ vvec) (c, b) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, vvec]
        conv_rhs => rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single cPrev]
        · simp
        · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hU' : (P.bobU ⟨r, hr⟩)ᴴ * P.bobU ⟨r, hr⟩ = 1 :=
        (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (P.bobU_unitary ⟨r, hr⟩)
      have hnorm_C :
          (∑ p : Bool × (V × Fin P.dim),
            starRingEnd ℂ ((P.bobU ⟨r, hr⟩ *ᵥ vvec) p) * (P.bobU ⟨r, hr⟩ *ᵥ vvec) p) =
          ∑ p : Bool × (V × Fin P.dim), starRingEnd ℂ (vvec p) * vvec p := by
        calc ∑ p, starRingEnd ℂ ((P.bobU ⟨r, hr⟩ *ᵥ vvec) p) * (P.bobU ⟨r, hr⟩ *ᵥ vvec) p
            = ∑ p, (∑ x, starRingEnd ℂ (vvec x) * (P.bobU ⟨r, hr⟩)ᴴ x p) *
                (∑ y, P.bobU ⟨r, hr⟩ p y * vvec y) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply,
                Complex.star_def, mul_comm]
          _ = ∑ x, ∑ y, starRingEnd ℂ (vvec x) *
                (∑ p, (P.bobU ⟨r, hr⟩)ᴴ x p * P.bobU ⟨r, hr⟩ p y) * vvec y := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              simp only [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => by ring
          _ = ∑ x, starRingEnd ℂ (vvec x) * vvec x := by
              simp only [← Matrix.mul_apply, hU', Matrix.one_apply, mul_ite, mul_one, mul_zero,
                ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hre := congrArg Complex.re hnorm_C
      have hterm (x : ℂ) : (starRingEnd ℂ x * x).re = ‖x‖ ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp only [Complex.re_sum, hterm] at hre
      conv at hre => lhs; rw [Fintype.sum_prod_type]
      conv at hre => rhs; rw [Fintype.sum_prod_type]
      trans ∑ c : Bool, ∑ b : V × Fin P.dim, ‖(P.bobU ⟨r, hr⟩ *ᵥ vvec) (c, b)‖ ^ 2
      · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
          congrArg (fun x => ‖x‖ ^ 2) (hmv c b)
      rw [hre, Finset.sum_eq_single cPrev]
      · simp [vvec]
      · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [vvec, hc']
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Complex vector-matrix bilinear bound: for any real rectangular matrix `Ψ` and vector families
`φ : U → κ → ℂ`, `χ : V → κ → ℂ`,
`|∑ u v, Ψ u v * (∑ k, conj (φ u k) * χ v k).re| ≤
‖Ψ‖ * √(∑ u, ∑ k, ‖φ u k‖²) * √(∑ v, ∑ k, ‖χ v k‖²)`. -/
private theorem abs_sum_mul_re_inner_rect_le {U' V' κ : Type*} [Fintype U'] [Fintype V']
    [DecidableEq V'] [Fintype κ] (Ψ : Matrix U' V' ℝ) (φ : U' → κ → ℂ) (χ : V' → κ → ℂ) :
    |∑ u : U', ∑ v : V', Ψ u v * (∑ k : κ, starRingEnd ℂ (φ u k) * χ v k).re| ≤
      ‖Ψ‖ * √(∑ u : U', ∑ k : κ, ‖φ u k‖ ^ 2) * √(∑ v : V', ∑ k : κ, ‖χ v k‖ ^ 2) := by
  let coordA (u : U') (p : κ × Bool) : ℝ := if p.2 then (φ u p.1).im else (φ u p.1).re
  let coordB (v : V') (p : κ × Bool) : ℝ := if p.2 then (χ v p.1).im else (χ v p.1).re
  have hre (u : U') (v : V') :
      (∑ k : κ, starRingEnd ℂ (φ u k) * χ v k).re = ∑ p : κ × Bool, coordA u p * coordB v p := by
    rw [Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Fintype.sum_bool, coordA, coordB,
      ↓reduceIte, Bool.false_eq_true]
    ring
  have hnormA : ∑ p : κ × Bool, ∑ u : U', coordA u p ^ 2 = ∑ u : U', ∑ k : κ, ‖φ u k‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_bool, coordA, ↓reduceIte, Bool.false_eq_true,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hnormB : ∑ p : κ × Bool, ∑ v : V', coordB v p ^ 2 = ∑ v : V', ∑ k : κ, ‖χ v k‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_bool, coordB, ↓reduceIte, Bool.false_eq_true,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hrew : (∑ u : U', ∑ v : V', Ψ u v * (∑ k : κ, starRingEnd ℂ (φ u k) * χ v k).re) =
      ∑ p : κ × Bool, ∑ u : U', ∑ v : V', coordA u p * Ψ u v * coordB v p := by
    simp_rw [hre, Finset.mul_sum]
    conv_lhs => enter [2, u]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew]
  calc |∑ p : κ × Bool, ∑ u : U', ∑ v : V', coordA u p * Ψ u v * coordB v p|
      ≤ ∑ p : κ × Bool, |∑ u : U', ∑ v : V', coordA u p * Ψ u v * coordB v p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : κ × Bool, ‖Ψ‖ * √(∑ u : U', coordA u p ^ 2) * √(∑ v : V', coordB v p ^ 2) :=
        Finset.sum_le_sum fun p _ => Matrix.abs_sum_mul_le_l2_opNorm Ψ (fun u => coordA u p)
          (fun v => coordB v p)
    _ = ‖Ψ‖ * ∑ p : κ × Bool, √(∑ u : U', coordA u p ^ 2) * √(∑ v : V', coordB v p ^ 2) := by
        simp only [mul_assoc, ← Finset.mul_sum]
    _ ≤ ‖Ψ‖ * (√(∑ p : κ × Bool, ∑ u : U', coordA u p ^ 2) *
          √(∑ p : κ × Bool, ∑ v : V', coordB v p ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (norm_nonneg _)
    _ = ‖Ψ‖ * √(∑ u : U', ∑ k : κ, ‖φ u k‖ ^ 2) * √(∑ v : V', ∑ k : κ, ‖χ v k‖ ^ 2) := by
        rw [hnormA, hnormB, mul_assoc]

/-- **Core protocol-level generalized discrepancy bound**: for any `t`-round entangled quantum
protocol `P` and any real matrix `Ψ : Matrix U V ℝ`,
`|∑ u v, Ψ u v * P.negProb u v| ≤ 2^t * ‖Ψ‖ * √(|U| * |V|)`. -/
theorem abs_sum_mul_negProb_le (Ψ : Matrix U V ℝ) :
    |∑ u : U, ∑ v : V, Ψ u v * P.negProb u v| ≤
      (2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
  let H1 := {h : BitString t // lastBit t h = true}
  have hsub_sum {β : Type} [AddCommMonoid β] (f : BitString t → β) :
      (∑ h : H1, f h.1) = ∑ h : BitString t with lastBit t h = true, f h := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun h : BitString t => lastBit t h = true) f]
    exact Fintype.sum_equiv
      { toFun := fun h => ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
        invFun := fun h => ⟨h.1, (Finset.mem_filter.mp h.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      _ _ (fun _ => rfl)
  let κ := H1 × H1 × Fin P.dim × Fin P.dim
  let φ (u : U) : κ → ℂ := fun (h, h', w₁, w₂) =>
    ((aliceOp P t le_rfl h'.1 u)ᴴ * aliceOp P t le_rfl h.1 u) w₁ w₂ * P.ent w₂
  let χ (v : V) : κ → ℂ := fun (h, h', w₁, w₂) =>
    ((bobOp P t le_rfl h.1 v)ᴴ * bobOp P t le_rfl h'.1 v) w₂ w₁ * P.ent w₁
  have hneg (u : U) (v : V) :
      P.negProb u v = (∑ k : κ, starRingEnd ℂ (φ u k) * χ v k).re := by
    have hC : ((P.negProb u v : ℝ) : ℂ) = ∑ k : κ, starRingEnd ℂ (φ u k) * χ v k := by
      have hterm (a : U × Fin P.dim) (b : V × Fin P.dim) :
          ((‖P.finalState u v (a, true, b)‖ : ℂ) ^ 2) =
            starRingEnd ℂ (P.finalState u v (a, true, b)) * P.finalState u v (a, true, b) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      unfold negProb
      push_cast
      simp_rw [hterm, finalState, stateAfter_eq_sum_ops P u v t le_rfl]
      have hsubC (a : U × Fin P.dim) (b : V × Fin P.dim) :
          (∑ h : BitString t with lastBit t h = true,
            ∑ w : Fin P.dim, P.ent w * aliceOp P t le_rfl h u a w * bobOp P t le_rfl h v b w) =
          ∑ h : H1, ∑ w : Fin P.dim,
            P.ent w * aliceOp P t le_rfl h.1 u a w * bobOp P t le_rfl h.1 v b w :=
        (hsub_sum fun h => ∑ w : Fin P.dim,
          P.ent w * aliceOp P t le_rfl h u a w * bobOp P t le_rfl h v b w).symm
      simp_rw [hsubC]
      calc ∑ a : U × Fin P.dim, ∑ b : V × Fin P.dim,
            starRingEnd ℂ (∑ h : H1, ∑ w : Fin P.dim,
              P.ent w * aliceOp P t le_rfl h.1 u a w * bobOp P t le_rfl h.1 v b w) *
            (∑ h' : H1, ∑ w' : Fin P.dim,
              P.ent w' * aliceOp P t le_rfl h'.1 u a w' * bobOp P t le_rfl h'.1 v b w')
          = ∑ h : H1, ∑ h' : H1, ∑ w' : Fin P.dim, ∑ w : Fin P.dim,
              starRingEnd ℂ (P.ent w) * P.ent w' *
                (∑ a : U × Fin P.dim, starRingEnd ℂ (aliceOp P t le_rfl h.1 u a w) *
                  aliceOp P t le_rfl h'.1 u a w') *
                (∑ b : V × Fin P.dim, starRingEnd ℂ (bobOp P t le_rfl h.1 v b w) *
                  bobOp P t le_rfl h'.1 v b w') := by
            have hinner (a : U × Fin P.dim) (b : V × Fin P.dim) :
                starRingEnd ℂ (∑ h : H1, ∑ w : Fin P.dim,
                  P.ent w * aliceOp P t le_rfl h.1 u a w * bobOp P t le_rfl h.1 v b w) *
                (∑ h' : H1, ∑ w' : Fin P.dim,
                  P.ent w' * aliceOp P t le_rfl h'.1 u a w' * bobOp P t le_rfl h'.1 v b w') =
                ∑ h : H1, ∑ h' : H1, ∑ w' : Fin P.dim, ∑ w : Fin P.dim,
                  starRingEnd ℂ (P.ent w) * P.ent w' *
                    (starRingEnd ℂ (aliceOp P t le_rfl h.1 u a w) *
                      aliceOp P t le_rfl h'.1 u a w') *
                    (starRingEnd ℂ (bobOp P t le_rfl h.1 v b w) *
                      bobOp P t le_rfl h'.1 v b w') := by
              simp only [map_sum, map_mul]
              simp_rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun h' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun w _ => by ring
            simp_rw [hinner]
            rw [Finset.sum_comm]
            conv_lhs => enter [2, b]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_comm]
            conv_lhs => enter [2, b]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h' _ => ?_
            rw [Finset.sum_comm]
            conv_lhs => enter [2, b]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w' _ => ?_
            rw [Finset.sum_comm]
            conv_lhs => enter [2, b]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            conv_rhs =>
              rw [Finset.mul_sum]
              enter [2, b]
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
        _ = ∑ k : κ, starRingEnd ℂ (φ u k) * χ v k := by
            conv_rhs => simp only [κ, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ =>
              Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun w _ => ?_
            simp only [φ, χ, map_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Complex.star_def, map_sum, starRingEnd_self_apply]
            have hA : (∑ a : U × Fin P.dim,
                aliceOp P t le_rfl h'.1 u a w' * starRingEnd ℂ (aliceOp P t le_rfl h.1 u a w)) =
                ∑ a : U × Fin P.dim,
                  starRingEnd ℂ (aliceOp P t le_rfl h.1 u a w) * aliceOp P t le_rfl h'.1 u a w' :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
            rw [hA]; ring
    exact (congrArg Complex.re hC).trans rfl
  have hφ_bound (u : U) : ∑ k : κ, ‖φ u k‖ ^ 2 ≤ (4 : ℝ) ^ (bobTurns t) := by
    simp only [κ, Fintype.sum_prod_type, φ, norm_mul, mul_pow]
    calc ∑ h : H1, ∑ h' : H1, ∑ w₁ : Fin P.dim, ∑ w₂ : Fin P.dim,
          ‖((aliceOp P t le_rfl h'.1 u)ᴴ * aliceOp P t le_rfl h.1 u) w₁ w₂‖ ^ 2 * ‖P.ent w₂‖ ^ 2
        = ∑ w₂ : Fin P.dim, ‖P.ent w₂‖ ^ 2 *
            ∑ h : H1, ∑ h' : H1, ∑ w₁ : Fin P.dim,
              ‖((aliceOp P t le_rfl h'.1 u)ᴴ *ᵥ
                fun a => aliceOp P t le_rfl h.1 u a w₂) w₁‖ ^ 2 := by
          have hrew : ∀ (h h' : H1) (w₁ w₂ : Fin P.dim),
              ((aliceOp P t le_rfl h'.1 u)ᴴ * aliceOp P t le_rfl h.1 u) w₁ w₂ =
                ((aliceOp P t le_rfl h'.1 u)ᴴ *ᵥ fun a => aliceOp P t le_rfl h.1 u a w₂) w₁ :=
            fun _ _ _ _ => rfl
          simp_rw [hrew]
          conv_lhs => enter [2, h, 2, h']; rw [Finset.sum_comm]
          conv_lhs => enter [2, h]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₁ _ => mul_comm _ _
      _ ≤ ∑ w₂ : Fin P.dim, ‖P.ent w₂‖ ^ 2 *
            ∑ h : H1, (2 : ℝ) ^ (bobTurns t) *
              ∑ a : U × Fin P.dim, ‖aliceOp P t le_rfl h.1 u a w₂‖ ^ 2 := by
          refine Finset.sum_le_sum fun w₂ _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (sq_nonneg _)
          rw [hsub_sum fun h' => ∑ w₁ : Fin P.dim,
            ‖((aliceOp P t le_rfl h' u)ᴴ *ᵥ fun a => aliceOp P t le_rfl h.1 u a w₂) w₁‖ ^ 2]
          exact sum_norm_sq_aliceOp_conjTranspose P u t le_rfl true _
      _ ≤ ∑ w₂ : Fin P.dim, ‖P.ent w₂‖ ^ 2 *
            ((2 : ℝ) ^ (bobTurns t) * (2 : ℝ) ^ (bobTurns t)) := by
          refine Finset.sum_le_sum fun w₂ _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsub_sum fun h => ∑ a : U × Fin P.dim, ‖aliceOp P t le_rfl h u a w₂‖ ^ 2,
            ← sum_norm_sq_aliceOp_col P u w₂ t le_rfl]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = (4 : ℝ) ^ (bobTurns t) := by
          rw [← Finset.sum_mul, P.ent_norm, one_mul, ← mul_pow]
          norm_num
  have hχ_bound (v : V) : ∑ k : κ, ‖χ v k‖ ^ 2 ≤ (4 : ℝ) ^ (aliceTurns t) := by
    simp only [κ, Fintype.sum_prod_type, χ, norm_mul, mul_pow]
    calc ∑ h : H1, ∑ h' : H1, ∑ w₁ : Fin P.dim, ∑ w₂ : Fin P.dim,
          ‖((bobOp P t le_rfl h.1 v)ᴴ * bobOp P t le_rfl h'.1 v) w₂ w₁‖ ^ 2 * ‖P.ent w₁‖ ^ 2
        = ∑ w₁ : Fin P.dim, ‖P.ent w₁‖ ^ 2 *
            ∑ h' : H1, ∑ h : H1, ∑ w₂ : Fin P.dim,
              ‖((bobOp P t le_rfl h.1 v)ᴴ *ᵥ fun b => bobOp P t le_rfl h'.1 v b w₁) w₂‖ ^ 2 := by
          have hrew : ∀ (h h' : H1) (w₁ w₂ : Fin P.dim),
              ((bobOp P t le_rfl h.1 v)ᴴ * bobOp P t le_rfl h'.1 v) w₂ w₁ =
                ((bobOp P t le_rfl h.1 v)ᴴ *ᵥ fun b => bobOp P t le_rfl h'.1 v b w₁) w₂ :=
            fun _ _ _ _ => rfl
          simp_rw [hrew]
          rw [Finset.sum_comm]
          conv_lhs => enter [2, h']; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => mul_comm _ _
      _ ≤ ∑ w₁ : Fin P.dim, ‖P.ent w₁‖ ^ 2 *
            ∑ h' : H1, (2 : ℝ) ^ (aliceTurns t) *
              ∑ b : V × Fin P.dim, ‖bobOp P t le_rfl h'.1 v b w₁‖ ^ 2 := by
          refine Finset.sum_le_sum fun w₁ _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h' _ => ?_) (sq_nonneg _)
          rw [hsub_sum fun h => ∑ w₂ : Fin P.dim,
            ‖((bobOp P t le_rfl h v)ᴴ *ᵥ fun b => bobOp P t le_rfl h'.1 v b w₁) w₂‖ ^ 2]
          exact sum_norm_sq_bobOp_conjTranspose P v t le_rfl true _
      _ ≤ ∑ w₁ : Fin P.dim, ‖P.ent w₁‖ ^ 2 *
            ((2 : ℝ) ^ (aliceTurns t) * (2 : ℝ) ^ (aliceTurns t)) := by
          refine Finset.sum_le_sum fun w₁ _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsub_sum fun h' => ∑ b : V × Fin P.dim, ‖bobOp P t le_rfl h' v b w₁‖ ^ 2,
            ← sum_norm_sq_bobOp_col P v w₁ t le_rfl]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = (4 : ℝ) ^ (aliceTurns t) := by
          rw [← Finset.sum_mul, P.ent_norm, one_mul, ← mul_pow]
          norm_num
  simp_rw [hneg]
  have h1 := abs_sum_mul_re_inner_rect_le Ψ φ χ
  have hU : ∑ u : U, ∑ k : κ, ‖φ u k‖ ^ 2 ≤ (Fintype.card U : ℝ) * (4 : ℝ) ^ (bobTurns t) := by
    calc ∑ u : U, ∑ k : κ, ‖φ u k‖ ^ 2
        ≤ ∑ _u : U, (4 : ℝ) ^ (bobTurns t) := Finset.sum_le_sum fun u _ => hφ_bound u
      _ = (Fintype.card U : ℝ) * (4 : ℝ) ^ (bobTurns t) := by simp
  have hV : ∑ v : V, ∑ k : κ, ‖χ v k‖ ^ 2 ≤ (Fintype.card V : ℝ) * (4 : ℝ) ^ (aliceTurns t) := by
    calc ∑ v : V, ∑ k : κ, ‖χ v k‖ ^ 2
        ≤ ∑ _v : V, (4 : ℝ) ^ (aliceTurns t) := Finset.sum_le_sum fun v _ => hχ_bound v
      _ = (Fintype.card V : ℝ) * (4 : ℝ) ^ (aliceTurns t) := by simp
  have hsqrt4 (m : ℕ) : √((4 : ℝ) ^ m) = (2 : ℝ) ^ m := by
    rw [show (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_sq (by positivity)]
  calc |∑ u : U, ∑ v : V, Ψ u v * (∑ k : κ, starRingEnd ℂ (φ u k) * χ v k).re|
      ≤ ‖Ψ‖ * √(∑ u : U, ∑ k : κ, ‖φ u k‖ ^ 2) * √(∑ v : V, ∑ k : κ, ‖χ v k‖ ^ 2) := h1
    _ ≤ ‖Ψ‖ * √((Fintype.card U : ℝ) * (4 : ℝ) ^ (bobTurns t)) *
          √((Fintype.card V : ℝ) * (4 : ℝ) ^ (aliceTurns t)) := by
        gcongr
    _ = ‖Ψ‖ * (√(Fintype.card U : ℝ) * (2 : ℝ) ^ (bobTurns t)) *
          (√(Fintype.card V : ℝ) * (2 : ℝ) ^ (aliceTurns t)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
          hsqrt4, hsqrt4]
    _ = ((2 : ℝ) ^ (aliceTurns t) * (2 : ℝ) ^ (bobTurns t)) * ‖Ψ‖ *
          (√(Fintype.card U : ℝ) * √(Fintype.card V : ℝ)) := by ring
    _ = (2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
        rw [← pow_add, aliceTurns_add_bobTurns, Real.sqrt_mul (Nat.cast_nonneg _)]

end GeneralizedDiscrepancy


/-- Generalized discrepancy lower bound in multiplicative form: for any finite `U, V`,
`{±1}`-valued `F : U → V → ℝ`, real witness matrix `Ψ : Matrix U V ℝ`, and error `ε`, every
`t`-round entanglement-assisted quantum protocol computing `F` with error `ε` satisfies
`⟨F, Ψ⟩ - 2 ε ‖Ψ‖₁ ≤ 3 · 2^t · ‖Ψ‖ · √(|U| · |V|)`. -/
theorem discrepancy_bound_mul {F : U → V → ℝ} (hF : ∀ u v, F u v = 1 ∨ F u v = -1)
    (Ψ : Matrix U V ℝ) {ε : ℝ} {t : ℕ} {P : QuantumProtocol U V t} (hP : P.Computes F ε) :
    (∑ u : U, ∑ v : V, F u v * Ψ u v) - 2 * ε * (∑ u : U, ∑ v : V, |Ψ u v|) ≤
      3 * (2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
  have hEF : (∑ u : U, ∑ v : V, F u v * Ψ u v) - 2 * ε * (∑ u : U, ∑ v : V, |Ψ u v|) ≤
      ∑ u : U, ∑ v : V, (1 - 2 * P.negProb u v) * Ψ u v := by
    have hdiff : (∑ u : U, ∑ v : V, F u v * Ψ u v) -
        (∑ u : U, ∑ v : V, (1 - 2 * P.negProb u v) * Ψ u v) ≤
        2 * ε * (∑ u : U, ∑ v : V, |Ψ u v|) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have herr := hP.abs_expected_sub_le hF u v
      have hfactor : F u v * Ψ u v - (1 - 2 * P.negProb u v) * Ψ u v =
          (F u v - (1 - 2 * P.negProb u v)) * Ψ u v := by ring
      rw [hfactor]
      calc (F u v - (1 - 2 * P.negProb u v)) * Ψ u v
          ≤ |(F u v - (1 - 2 * P.negProb u v)) * Ψ u v| := le_abs_self _
        _ = |(1 - 2 * P.negProb u v) - F u v| * |Ψ u v| := by rw [abs_mul, abs_sub_comm]
        _ ≤ (2 * ε) * |Ψ u v| := mul_le_mul_of_nonneg_right herr (abs_nonneg _)
    linarith
  have hE_abs : |∑ u : U, ∑ v : V, (1 - 2 * P.negProb u v) * Ψ u v| ≤
      3 * (2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
    have hsplit : (∑ u : U, ∑ v : V, (1 - 2 * P.negProb u v) * Ψ u v) =
        (∑ u : U, ∑ v : V, Ψ u v) - 2 * (∑ u : U, ∑ v : V, Ψ u v * P.negProb u v) := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have hJ : |∑ u : U, ∑ v : V, Ψ u v| ≤
        ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
      have h := Matrix.abs_sum_sum_le_l2_opNorm Ψ Finset.univ Finset.univ
      simpa only [Finset.card_univ, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)] using h
    have hPbound := abs_sum_mul_negProb_le P Ψ
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have hnn : 0 ≤ ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by positivity
    rw [hsplit]
    calc |(∑ u : U, ∑ v : V, Ψ u v) - 2 * (∑ u : U, ∑ v : V, Ψ u v * P.negProb u v)|
        ≤ |∑ u : U, ∑ v : V, Ψ u v| + |2 * (∑ u : U, ∑ v : V, Ψ u v * P.negProb u v)| :=
          abs_sub _ _
      _ = |∑ u : U, ∑ v : V, Ψ u v| + 2 * |∑ u : U, ∑ v : V, Ψ u v * P.negProb u v| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) +
          2 * ((2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ))) :=
          add_le_add hJ (mul_le_mul_of_nonneg_left hPbound (by norm_num))
      _ ≤ 3 * (2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
          nlinarith
  exact hEF.trans ((le_abs_self _).trans hE_abs)

/-- Generalized discrepancy lower bound in logarithmic form: for any finite `U, V`, `{±1}`-valued
`F : U → V → ℝ`, real matrix `Ψ : Matrix U V ℝ`, and `ε ≥ 0`, whenever
`‖Ψ‖ √(|U| · |V|) > 0` and `⟨F, Ψ⟩ - 2 ε ‖Ψ‖₁ > 0`,
`Q^*_ε(F) ≥ log₂ ((⟨F, Ψ⟩ - 2 ε ‖Ψ‖₁) / (3 ‖Ψ‖ √(|U| · |V|)))`. -/
theorem discrepancy_bound {F : U → V → ℝ} (hF : ∀ u v, F u v = 1 ∨ F u v = -1)
    (Ψ : Matrix U V ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hden : 0 < 3 * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)))
    (hnum : 0 < (∑ u : U, ∑ v : V, F u v * Ψ u v) - 2 * ε * (∑ u : U, ∑ v : V, |Ψ u v|)) :
    Real.logb 2 (((∑ u : U, ∑ v : V, F u v * Ψ u v) - 2 * ε * (∑ u : U, ∑ v : V, |Ψ u v|)) /
      (3 * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)))) ≤
      (entangledQCC F ε : ℝ) := by
  obtain ⟨P, hP⟩ := exists_quantumProtocol_eq_entangledQCC (F := F) hε
  have hmul := discrepancy_bound_mul hF Ψ hP
  rw [Real.logb_le_iff_le_rpow (by norm_num) (div_pos hnum hden), Real.rpow_natCast,
    div_le_iff₀ hden]
  linarith

end QuantumProtocol

end CslibFrontier.Communication.Quantum

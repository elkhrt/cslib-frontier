module

public import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Jordan-Plane Recurrence for Alternating Orthogonal Projections

Given two self-adjoint idempotent operators `P₀, P₁` on an `m`-qubit register `Qubits m` and a
unit eigenvector `u` of `P₀ P₁ P₀` with `P₀ u = u` and `P₀ (P₁ u) = λ • u`, repeated alternating
projective measurements of `(P₁, I - P₁)` and `(P₀, I - P₀)` remain inside the two-dimensional
Jordan invariant subspace `span {u, P₁ u}`.

This module establishes a square-root-free, division-free algebraic recurrence tracking the exact
post-measurement vectors and proves that the squared norm of each outcome branch `b : Fin t → Bool`
equals the Bernoulli product `∏ j : Fin t, if stepMatchBit b j then λ else 1 - λ`, where
`stepMatchBit` is a bijection on `Fin t → Bool` encoding consecutive-outcome matches. It also proves
pairwise orthogonality of branches across orthogonal eigenvectors of `P₀ P₁ P₀`.

## Main definitions

* `CslibFrontier.Computability.Circuit.Quantum.basisProj`: computational-basis orthogonal projector
  onto basis states satisfying a decidable predicate.
* `CslibFrontier.Computability.Circuit.Quantum.projComp`: selector between a projection `P` and its
  complement `I - P`.
* `CslibFrontier.Computability.Circuit.Quantum.jordanVec`: canonical unnormalized basis vectors of
  the Jordan invariant subspace.
* `CslibFrontier.Computability.Circuit.Quantum.jordanAmp`: scalar amplitude accumulated along an
  alternating-projection outcome sequence.
* `CslibFrontier.Computability.Circuit.Quantum.stepMatchBit`,
  `CslibFrontier.Computability.Circuit.Quantum.stepMatchEquiv`: consecutive-match bit sequence and
  its prefix-XNOR equivalence on `Fin t → Bool`.
* `CslibFrontier.Computability.Circuit.Quantum.altProjApply`: alternating projection chain
  `P_{t-1}(b_{t-1}) ⋯ P_0(b_0)`.

## Main results

* `CslibFrontier.Computability.Circuit.Quantum.altProjApply_jordan`: exact Jordan-plane evolution
  identity for arbitrary step counts and real eigenvalues.
* `CslibFrontier.Computability.Circuit.Quantum.norm_sq_jordanVec`: squared norms of the four
  canonical Jordan-plane vectors.
* `CslibFrontier.Computability.Circuit.Quantum.norm_sq_altProjApply_jordan`: exact Bernoulli
  product formula for the squared norm of every alternating-projection branch.
* `CslibFrontier.Computability.Circuit.Quantum.inner_altProjApply_eq_zero`: orthogonality of
  alternating-projection branches arising from orthogonal eigenvectors of `P₀ P₁ P₀`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Quantum

open Cslib.Quantum Finset

variable {m : ℕ}

/-- Orthogonal projection onto computational basis states satisfying predicate `P`. -/
noncomputable def basisProj (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    Qubits m →ₗ[ℂ] Qubits m where
  toFun ψ := WithLp.toLp 2 fun y => if P y then ψ.ofLp y else 0
  map_add' ψ φ := by ext y; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by
    ext y; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

@[simp] theorem basisProj_apply (P : (Fin m → Bool) → Prop) [DecidablePred P]
    (ψ : Qubits m) (y : Fin m → Bool) :
    (basisProj P ψ).ofLp y = if P y then ψ.ofLp y else 0 := by
  simp [basisProj]

/-- Computational-basis projection is idempotent. -/
theorem basisProj_idempotent (P : (Fin m → Bool) → Prop) [DecidablePred P] (ψ : Qubits m) :
    basisProj P (basisProj P ψ) = basisProj P ψ := by
  ext y; simp only [basisProj_apply]; split_ifs <;> rfl

/-- Computational-basis projection is self-adjoint. -/
theorem inner_basisProj_left (P : (Fin m → Bool) → Prop) [DecidablePred P] (u v : Qubits m) :
    @inner ℂ _ _ (basisProj P u) v = @inner ℂ _ _ u (basisProj P v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, basisProj_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- Complementary projection selector: `P` when `b = true`, and `I - P` when `b = false`. -/
noncomputable def projComp (P : Qubits m →ₗ[ℂ] Qubits m) (b : Bool) : Qubits m →ₗ[ℂ] Qubits m :=
  if b then P else LinearMap.id - P

/-- Applying `projComp P true` reduces to `P`. -/
theorem projComp_true (P : Qubits m →ₗ[ℂ] Qubits m) (v : Qubits m) :
    projComp P true v = P v := by simp [projComp]

/-- Applying `projComp P false` reduces to `v - P v`. -/
theorem projComp_false (P : Qubits m →ₗ[ℂ] Qubits m) (v : Qubits m) :
    projComp P false v = v - P v := by simp [projComp]

/-- Given a vector `u` with `P₀ u = u` and `P₀ (P₁ u) = lam • u`, the four canonical unnormalized
Jordan-plane vectors:
- `false, true ↦ u` and `false, false ↦ P₁ u - lam • u` (after odd / `P₀` steps and at `t = 0`),
- `true, true ↦ P₁ u` and `true, false ↦ u - P₁ u` (after even / `P₁` steps). -/
noncomputable def jordanVec (P₁ : Qubits m →ₗ[ℂ] Qubits m) (lam : ℝ) (u : Qubits m)
    (evenStep : Bool) (lastBit : Bool) : Qubits m :=
  match evenStep, lastBit with
  | false, true => u
  | false, false => P₁ u - (lam : ℂ) • u
  | true, true => P₁ u
  | true, false => u - P₁ u

/-- Real scalar amplitude accumulated along a sequence of measurement outcomes `b : Fin t → Bool`
for eigenvalue `lam`. -/
def jordanAmp (lam : ℝ) : ∀ {t : ℕ}, (Fin t → Bool) → ℝ
  | 0, _ => 1
  | t + 1, b =>
    let prev : Bool := if h : t = 0 then true else b ⟨t - 1, by omega⟩
    let cur : Bool := b ⟨t, by omega⟩
    let factor : ℝ :=
      if t % 2 = 0 then
        match prev, cur with
        | true, true => 1
        | true, false => 1
        | false, true => 1 - lam
        | false, false => -lam
      else
        match prev, cur with
        | true, true => lam
        | true, false => 1
        | false, true => 1 - lam
        | false, false => -1
    factor * jordanAmp lam (fun j : Fin t => b ⟨j.1, by omega⟩)

/-- Match indicator `e_j(b)` for outcome sequence `b : Fin t → Bool`:
`e_0 = b_0` and `e_j = (b_j == b_{j-1})` for `j ≥ 1`. -/
@[expose] def stepMatchBit {t : ℕ} (b : Fin t → Bool) (j : Fin t) : Bool :=
  if h : j.1 = 0 then b j else !(b ⟨j.1 - 1, by omega⟩ ^^ b j)

/-- Alternating projection chain `P_{t-1}(b_{t-1}) ⋯ P_0(b_0) v`, where even steps apply `P₁` and
odd steps apply `P₀`. -/
noncomputable def altProjApply (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m) :
    ∀ {t : ℕ}, (Fin t → Bool) → Qubits m → Qubits m
  | 0, _, v => v
  | t + 1, b, v =>
    let P := if t % 2 = 0 then P₁ else P₀
    projComp P (b ⟨t, by omega⟩) (altProjApply P₀ P₁ (fun j : Fin t => b ⟨j.1, by omega⟩) v)

/-- Zero-step alternating projection chain is the identity. -/
theorem altProjApply_zero (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m) (b : Fin 0 → Bool) (v : Qubits m) :
    altProjApply P₀ P₁ b v = v := by rfl

/-- Step recurrence for `altProjApply`. -/
theorem altProjApply_succ (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m) {t : ℕ} (b : Fin (t + 1) → Bool)
    (v : Qubits m) :
    altProjApply P₀ P₁ b v =
      projComp (if t % 2 = 0 then P₁ else P₀) (b ⟨t, by omega⟩)
        (altProjApply P₀ P₁ (fun j : Fin t => b ⟨j.1, by omega⟩) v) := by rfl

/-- Additivity of `altProjApply`. -/
theorem altProjApply_add (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m) :
    ∀ {t : ℕ} (b : Fin t → Bool) (u v : Qubits m),
      altProjApply P₀ P₁ b (u + v) = altProjApply P₀ P₁ b u + altProjApply P₀ P₁ b v
  | 0, _, _, _ => rfl
  | t + 1, b, u, v => by
    simp only [altProjApply, altProjApply_add P₀ P₁ (fun j : Fin t => b ⟨j.1, by omega⟩) u v,
      map_add]

/-- Scalar homogeneity of `altProjApply`. -/
theorem altProjApply_smul (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m) :
    ∀ {t : ℕ} (b : Fin t → Bool) (c : ℂ) (v : Qubits m),
      altProjApply P₀ P₁ b (c • v) = c • altProjApply P₀ P₁ b v
  | 0, _, _, _ => rfl
  | t + 1, b, c, v => by
    simp only [altProjApply, altProjApply_smul P₀ P₁ (fun j : Fin t => b ⟨j.1, by omega⟩) c v,
      map_smul]

/-- Finite-sum linearity of `altProjApply`. -/
theorem altProjApply_sum {ι : Type*} (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m)
    {t : ℕ} (b : Fin t → Bool) (s : Finset ι) (f : ι → Qubits m) :
    altProjApply P₀ P₁ b (∑ i ∈ s, f i) = ∑ i ∈ s, altProjApply P₀ P₁ b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : ∀ {k : ℕ} (c : Fin k → Bool), altProjApply P₀ P₁ c (0 : Qubits m) = 0 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro c; simp [altProjApply, ih]
    exact h0 b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, altProjApply_add, ih]

/-- Exact Jordan-plane evolution identity (without square roots or division, for all `lam ∈ ℝ`):
after `t` alternating projections, `altProjApply P₀ P₁ b u` is an explicit real multiple of
`jordanVec P₁ lam u (decide (t % 2 = 1)) (lastBit b)`. -/
theorem altProjApply_jordan (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m)
    (hP₀_idem : ∀ v, P₀ (P₀ v) = P₀ v)
    (hP₁_idem : ∀ v, P₁ (P₁ v) = P₁ v)
    (lam : ℝ) (u : Qubits m) (h0 : P₀ u = u) (h01 : P₀ (P₁ u) = (lam : ℂ) • u) :
    ∀ {t : ℕ} (b : Fin t → Bool),
      altProjApply P₀ P₁ b u =
        (jordanAmp lam b : ℂ) •
          jordanVec P₁ lam u (decide (t % 2 = 1))
            (if h : t = 0 then true else b ⟨t - 1, by omega⟩)
  | 0, b => by simp [altProjApply, jordanAmp, jordanVec]
  | t + 1, b => by
    have ih := altProjApply_jordan P₀ P₁ hP₀_idem hP₁_idem lam u h0 h01
      (fun j : Fin t => b ⟨j.1, by omega⟩)
    simp only [altProjApply]
    rw [ih, map_smul]
    simp only [jordanAmp, Complex.ofReal_mul, mul_smul]
    set prev : Bool := if h : t = 0 then true else b ⟨t - 1, by omega⟩
    have hnext_last : (if h : t + 1 = 0 then true else b ⟨t + 1 - 1, by omega⟩) =
        b ⟨t, by omega⟩ := by
      simp
    rw [hnext_last]
    by_cases hev : t % 2 = 0
    · have hodd1 : (t + 1) % 2 = 1 := by omega
      have ht1 : ¬(t % 2 = 1) := by omega
      simp only [ite_eq_left hev, decide_eq_true hodd1, decide_eq_false ht1]
      cases prev <;> cases b ⟨t, by omega⟩ <;>
        simp only [projComp_true, projComp_false, jordanVec, map_sub, map_smul, hP₁_idem,
          Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_neg, one_smul]
      · rw [sub_self, zero_sub, smul_neg, neg_smul, smul_comm]
      · rw [smul_sub, sub_smul, one_smul, smul_comm]
    · have hodd : t % 2 = 1 := by omega
      have hev1 : ¬((t + 1) % 2 = 1) := by omega
      simp only [ite_eq_right hev, decide_eq_false hev1, decide_eq_true hodd]
      cases prev <;> cases b ⟨t, by omega⟩ <;>
        simp only [projComp_true, projComp_false, jordanVec, map_sub, h0, h01,
          Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_neg, one_smul]
      · rw [sub_self, zero_sub, smul_neg, neg_smul, one_smul]
      · rw [smul_sub, sub_smul, one_smul, smul_comm]
      · exact smul_comm _ _ _

/-- Squared norms of the four canonical Jordan-plane vectors. -/
theorem norm_sq_jordanVec (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m)
    (hP₀_symm : ∀ x y, @inner ℂ _ _ (P₀ x) y = @inner ℂ _ _ x (P₀ y))
    (hP₁_symm : ∀ x y, @inner ℂ _ _ (P₁ x) y = @inner ℂ _ _ x (P₁ y))
    (hP₁_idem : ∀ x, P₁ (P₁ x) = P₁ x)
    (lam : ℝ) (u : Qubits m) (hu : ‖u‖ = 1) (h0 : P₀ u = u) (h01 : P₀ (P₁ u) = (lam : ℂ) • u) :
    ∀ (evenStep lastBit : Bool),
      ‖jordanVec P₁ lam u evenStep lastBit‖ ^ 2 =
        match evenStep, lastBit with
        | false, true => 1
        | false, false => lam * (1 - lam)
        | true, true => lam
        | true, false => 1 - lam := by
  have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
  have hinner_u : @inner ℂ _ _ u u = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hinner_u_P1 : @inner ℂ _ _ u (P₁ u) = (lam : ℂ) := by
    calc @inner ℂ _ _ u (P₁ u)
        = @inner ℂ _ _ (P₀ u) (P₁ u) := by rw [h0]
      _ = @inner ℂ _ _ u (P₀ (P₁ u)) := hP₀_symm u (P₁ u)
      _ = @inner ℂ _ _ u ((lam : ℂ) • u) := by rw [h01]
      _ = (lam : ℂ) * @inner ℂ _ _ u u := inner_smul_right _ _ _
      _ = (lam : ℂ) := by rw [hinner_u, mul_one]
  have hinner_P1_u : @inner ℂ _ _ (P₁ u) u = (lam : ℂ) := by
    rw [hP₁_symm, hinner_u_P1]
  have hinner_P1_P1 : @inner ℂ _ _ (P₁ u) (P₁ u) = (lam : ℂ) := by
    rw [hP₁_symm, hP₁_idem, hinner_u_P1]
  have hnorm_P1 : ‖P₁ u‖ ^ 2 = lam := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (P₁ u)
    rw [hinner_P1_P1] at h
    exact Complex.ofReal_injective (by push_cast; exact h.symm)
  intro evenStep lastBit
  cases evenStep <;> cases lastBit <;> simp only [jordanVec]
  · have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (P₁ u - (lam : ℂ) • u)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hinner_P1_P1, hinner_P1_u, hinner_u_P1, hinner_u,
      Complex.conj_ofReal, mul_one] at h
    have h' : lam - lam * lam - (lam * lam - lam * lam) = ‖P₁ u - (lam : ℂ) • u‖ ^ 2 :=
      Complex.ofReal_injective (by push_cast; exact h)
    linarith
  · exact hu2
  · have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u - P₁ u)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner_u, hinner_u_P1, hinner_P1_u,
      hinner_P1_P1] at h
    have h' : 1 - lam - (lam - lam) = ‖u - P₁ u‖ ^ 2 :=
      Complex.ofReal_injective (by push_cast; exact h)
    linarith
  · exact hnorm_P1

/-- Exact Bernoulli product identity for squared branch norms (for all `t : ℕ` and `lam ∈ ℝ`):
`‖altProjApply P₀ P₁ b u‖² = ∏ j : Fin t, if stepMatchBit b j then lam else 1 - lam`. -/
theorem norm_sq_altProjApply_jordan (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m)
    (hP₀_symm : ∀ x y, @inner ℂ _ _ (P₀ x) y = @inner ℂ _ _ x (P₀ y))
    (hP₁_symm : ∀ x y, @inner ℂ _ _ (P₁ x) y = @inner ℂ _ _ x (P₁ y))
    (hP₀_idem : ∀ x, P₀ (P₀ x) = P₀ x)
    (hP₁_idem : ∀ x, P₁ (P₁ x) = P₁ x)
    (lam : ℝ) (u : Qubits m) (hu : ‖u‖ = 1) (h0 : P₀ u = u) (h01 : P₀ (P₁ u) = (lam : ℂ) • u) :
    ∀ {t : ℕ} (b : Fin t → Bool),
      ‖altProjApply P₀ P₁ b u‖ ^ 2 =
        ∏ j : Fin t, if stepMatchBit b j then lam else 1 - lam := by
  have hnorm_j := norm_sq_jordanVec P₀ P₁ hP₀_symm hP₁_symm hP₁_idem lam u hu h0 h01
  suffices h : ∀ {t : ℕ} (b : Fin t → Bool),
      (jordanAmp lam b) ^ 2 *
        ‖jordanVec P₁ lam u (decide (t % 2 = 1))
          (if h : t = 0 then true else b ⟨t - 1, by omega⟩)‖ ^ 2 =
        ∏ j : Fin t, if stepMatchBit b j then lam else 1 - lam by
    intro t b
    rw [altProjApply_jordan P₀ P₁ hP₀_idem hP₁_idem lam u h0 h01 b, norm_smul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact h b
  intro t
  induction t with
  | zero => intro b; simp [jordanAmp, hnorm_j]
  | succ t ih =>
    intro b
    let b' : Fin t → Bool := fun j => b ⟨j.1, by omega⟩
    rw [Fin.prod_univ_castSucc]
    have hcast : ∀ j : Fin t, stepMatchBit b j.castSucc = stepMatchBit b' j := fun j => by
      unfold stepMatchBit
      dsimp only [Fin.val_castSucc, b']
      split_ifs <;> rfl
    simp only [hcast, ← ih b']
    have hlast_bit : stepMatchBit b (Fin.last t) =
        !((if h : t = 0 then true else b ⟨t - 1, by omega⟩) ^^ b ⟨t, by omega⟩) := by
      unfold stepMatchBit
      dsimp only [Fin.val_last]
      by_cases ht0 : t = 0
      · subst ht0; simp only [↓reduceDIte, Bool.true_xor, Bool.not_not]; rfl
      · simp only [ht0, ↓reduceDIte]; rfl
    rw [hlast_bit]
    have hnext_last : (if h : t + 1 = 0 then true else b ⟨t + 1 - 1, by omega⟩) =
        b ⟨t, by omega⟩ := by simp
    rw [hnext_last]
    simp only [jordanAmp, mul_pow, b']
    set prev := if h : t = 0 then true else b ⟨t - 1, by omega⟩
    set cur := b ⟨t, by omega⟩
    by_cases hev : t % 2 = 0
    · have hodd1 : (t + 1) % 2 = 1 := by omega
      have ht1 : ¬(t % 2 = 1) := by omega
      rw [ite_eq_left hev, decide_eq_true hodd1, decide_eq_false ht1, hnorm_j, hnorm_j]
      cases prev <;> cases cur <;> simp <;> ring
    · have hodd : t % 2 = 1 := by omega
      have hev1 : ¬((t + 1) % 2 = 1) := by omega
      rw [ite_eq_right hev, decide_eq_false hev1, decide_eq_true hodd, hnorm_j, hnorm_j]
      cases prev <;> cases cur <;> simp <;> ring

private def stepMatchInv {t : ℕ} (e : Fin t → Bool) : ∀ (k : ℕ), k < t → Bool
  | 0, h => e ⟨0, h⟩
  | k + 1, h => !(stepMatchInv e k (by omega) ^^ e ⟨k + 1, h⟩)

/-- `stepMatchBit` is a bijection `(Fin t → Bool) ≃ (Fin t → Bool)` via prefix XNOR decoding. -/
def stepMatchEquiv (t : ℕ) : (Fin t → Bool) ≃ (Fin t → Bool) where
  toFun b := stepMatchBit b
  invFun e j := stepMatchInv e j.1 j.2
  left_inv b := by
    funext j
    rcases j with ⟨k, hk⟩
    induction k with
    | zero => simp [stepMatchInv, stepMatchBit]
    | succ k ih =>
      have hk1 : k < t := by omega
      simp only [stepMatchInv, ih hk1, stepMatchBit, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel]
      cases b ⟨k, hk1⟩ <;> cases b ⟨k + 1, hk⟩ <;> rfl
  right_inv e := by
    funext j
    rcases j with ⟨k, hk⟩
    cases k with
    | zero => simp [stepMatchInv, stepMatchBit]
    | succ k =>
      simp only [stepMatchBit, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, stepMatchInv]
      cases stepMatchInv e k (by omega) <;> cases e ⟨k + 1, hk⟩ <;> rfl

/-- Evaluation of `stepMatchEquiv` is `stepMatchBit`. -/
theorem stepMatchEquiv_apply (t : ℕ) (b : Fin t → Bool) :
    stepMatchEquiv t b = stepMatchBit b := by
  simp [stepMatchEquiv]

/-- Pairwise orthogonality of Jordan planes `span {u₁, P₁ u₁}` and `span {u₂, P₁ u₂}` for
orthogonal eigenvectors `u₁, u₂` of `P₀ P₁ P₀`. -/
theorem inner_altProjApply_eq_zero (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m)
    (hP₀_symm : ∀ x y, @inner ℂ _ _ (P₀ x) y = @inner ℂ _ _ x (P₀ y))
    (hP₁_symm : ∀ x y, @inner ℂ _ _ (P₁ x) y = @inner ℂ _ _ x (P₁ y))
    (hP₀_idem : ∀ x, P₀ (P₀ x) = P₀ x)
    (hP₁_idem : ∀ x, P₁ (P₁ x) = P₁ x)
    {lam₁ lam₂ : ℝ} {u₁ u₂ : Qubits m}
    (h0₁ : P₀ u₁ = u₁) (h01₁ : P₀ (P₁ u₁) = (lam₁ : ℂ) • u₁)
    (h0₂ : P₀ u₂ = u₂) (h01₂ : P₀ (P₁ u₂) = (lam₂ : ℂ) • u₂)
    (horth : @inner ℂ _ _ u₁ u₂ = 0) {t : ℕ} (b : Fin t → Bool) :
    @inner ℂ _ _ (altProjApply P₀ P₁ b u₁) (altProjApply P₀ P₁ b u₂) = 0 := by
  have h12 : @inner ℂ _ _ u₁ (P₁ u₂) = 0 := by
    calc @inner ℂ _ _ u₁ (P₁ u₂)
        = @inner ℂ _ _ (P₀ u₁) (P₁ u₂) := by rw [h0₁]
      _ = @inner ℂ _ _ u₁ (P₀ (P₁ u₂)) := hP₀_symm _ _
      _ = @inner ℂ _ _ u₁ ((lam₂ : ℂ) • u₂) := by rw [h01₂]
      _ = (lam₂ : ℂ) * @inner ℂ _ _ u₁ u₂ := inner_smul_right _ _ _
      _ = 0 := by rw [horth, mul_zero]
  have h21 : @inner ℂ _ _ (P₁ u₁) u₂ = 0 := by rw [hP₁_symm, h12]
  have h11 : @inner ℂ _ _ (P₁ u₁) (P₁ u₂) = 0 := by rw [hP₁_symm, hP₁_idem, h12]
  rw [altProjApply_jordan P₀ P₁ hP₀_idem hP₁_idem lam₁ u₁ h0₁ h01₁ b,
    altProjApply_jordan P₀ P₁ hP₀_idem hP₁_idem lam₂ u₂ h0₂ h01₂ b,
    inner_smul_left, inner_smul_right]
  have hj : ∀ eb lb,
      @inner ℂ _ _ (jordanVec P₁ lam₁ u₁ eb lb) (jordanVec P₁ lam₂ u₂ eb lb) = 0 := by
    intro eb lb
    cases eb <;> cases lb <;> simp only [jordanVec]
    · rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, h11, h12, h21, horth]
      ring
    · exact horth
    · rw [inner_sub_left, inner_sub_right, inner_sub_right, horth, h12, h21, h11]
      ring
    · exact h11
  rw [hj, mul_zero, mul_zero]

end CslibFrontier.Computability.Circuit.Quantum

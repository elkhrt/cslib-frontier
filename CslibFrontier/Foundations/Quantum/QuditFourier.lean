module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Fourier
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Tensor Quantum Fourier Transform and Qudit Modular-Sum / Fanout Duality

This module defines the `k`-qudit tensor power of the quantum Fourier transform over `ZMod p`
(`qftTensor`), together with the `(n + 1)`-qudit modular-sum unitary `quditModGate` acting on
computational basis states as `|b, x_1, ..., x_n⟩ ↦ |b - ∑ x_i, x_1, ..., x_n⟩` and the
`(n + 1)`-qudit fanout unitary `quditFanoutGate` acting as
`|b, x_1, ..., x_n⟩ ↦ |b, x_1 + b, ..., x_n + b⟩`.

It proves their exact Fourier conjugation duality for every modulus `p` with `[NeZero p]`:
conjugating `quditFanoutGate n p` by `qftTensor (n + 1) p` yields `quditModGate n p`, and
conjugating `quditModGate n p` by `star (qftTensor (n + 1) p)` yields `quditFanoutGate n p`.
For `p = 2` this specializes to the standard Hadamard conjugation identity between qubit parity
and qubit fanout.

## Main definitions

* `CslibFrontier.Foundations.Quantum.quditModPerm`: permutation underlying modular-sum on
  `Fin (n + 1) → ZMod p`.
* `CslibFrontier.Foundations.Quantum.quditFanoutPerm`: permutation underlying qudit fanout on
  `Fin (n + 1) → ZMod p`.
* `CslibFrontier.Foundations.Quantum.quditModGate`: unitary matrix of the `(n + 1)`-qudit
  modular-sum gate over `ZMod p`.
* `CslibFrontier.Foundations.Quantum.quditFanoutGate`: unitary matrix of the `(n + 1)`-qudit
  fanout gate over `ZMod p`.
* `CslibFrontier.Foundations.Quantum.qftTensor`: tensor power of `Cslib.Quantum.qft p` on `k`
  qudits.

## Main results

* `CslibFrontier.Foundations.Quantum.qftTensor_apply`: matrix entries of `qftTensor k p`.
* `CslibFrontier.Foundations.Quantum.quditModGate_apply`: matrix entries of `quditModGate n p`.
* `CslibFrontier.Foundations.Quantum.quditFanoutGate_apply`: matrix entries of
  `quditFanoutGate n p`.
* `CslibFrontier.Foundations.Quantum.quditModGate_eq_conj_qft_fanout`:
  `quditModGate n p = star (qftTensor (n + 1) p) * quditFanoutGate n p * qftTensor (n + 1) p`.
* `CslibFrontier.Foundations.Quantum.quditFanoutGate_eq_conj_qft_mod`:
  `quditFanoutGate n p = qftTensor (n + 1) p * quditModGate n p * star (qftTensor (n + 1) p)`.
-/

public section

namespace CslibFrontier.Foundations.Quantum

open Cslib.Quantum Matrix

private def permUnitary {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    unitaryGroup α ℂ :=
  ⟨Matrix.of fun y x => if y = σ x then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ.symm x)]
    · simp
    · intro z _ hz
      have hne : x ≠ σ z := fun h => hz (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private theorem permUnitary_apply {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (y x : α) :
    (permUnitary σ : Matrix α α ℂ) y x = if y = σ x then 1 else 0 := rfl

private theorem mul_permUnitary_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (σ : Equiv.Perm α) (y x : α) :
    (A * (permUnitary σ : Matrix α α ℂ)) y x = A y (σ x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
  · simp [permUnitary_apply]
  · intro z _ hz; simp [permUnitary_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem permUnitary_mul_apply {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (A : Matrix α α ℂ) (y x : α) :
    ((permUnitary σ : Matrix α α ℂ) * A) y x = A (σ.symm y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm y)]
  · simp [permUnitary_apply]
  · intro z _ hz
    have hne : y ≠ σ z := fun h => hz (by rw [h, Equiv.symm_apply_apply])
    simp [permUnitary_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Permutation underlying the `(n + 1)`-qudit modular-sum gate `|b, x⟩ ↦ |b - ∑ x_i, x⟩`
over `ZMod p`. -/
def quditModPerm (n p : ℕ) : Equiv.Perm (Fin (n + 1) → ZMod p) where
  toFun x := Fin.cons (x 0 - ∑ i : Fin n, x i.succ) (fun i => x i.succ)
  invFun x := Fin.cons (x 0 + ∑ i : Fin n, x i.succ) (fun i => x i.succ)
  left_inv x := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp
  right_inv x := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp

/-- Permutation underlying the `(n + 1)`-qudit fanout gate `|b, x⟩ ↦ |b, x_1 + b, ..., x_n + b⟩`
over `ZMod p`. -/
def quditFanoutPerm (n p : ℕ) : Equiv.Perm (Fin (n + 1) → ZMod p) where
  toFun x := Fin.cons (x 0) (fun i => x i.succ + x 0)
  invFun x := Fin.cons (x 0) (fun i => x i.succ - x 0)
  left_inv x := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp
  right_inv x := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp

/-- The `(n + 1)`-qudit modular-sum unitary over `ZMod p`. -/
noncomputable def quditModGate (n p : ℕ) [NeZero p] :
    unitaryGroup (Fin (n + 1) → ZMod p) ℂ :=
  permUnitary (quditModPerm n p)

/-- The `(n + 1)`-qudit fanout unitary over `ZMod p`. -/
noncomputable def quditFanoutGate (n p : ℕ) [NeZero p] :
    unitaryGroup (Fin (n + 1) → ZMod p) ℂ :=
  permUnitary (quditFanoutPerm n p)

/-- Tensor power `qft p ⊗ ... ⊗ qft p` of the single-qudit quantum Fourier transform on `k`
qudits over `ZMod p`. -/
noncomputable def qftTensor (k p : ℕ) [NeZero p] : unitaryGroup (Fin k → ZMod p) ℂ :=
  ⟨Matrix.of fun y x => ∏ i : Fin k, (qft p : Matrix (ZMod p) (ZMod p) ℂ) (y i) (x i), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ z : Fin k → ZMod p,
        (star (∏ i : Fin k, (qft p : Matrix (ZMod p) (ZMod p) ℂ) (z i) (y i))) *
        (∏ i : Fin k, (qft p : Matrix (ZMod p) (ZMod p) ℂ) (z i) (x i))) =
        ∏ i : Fin k, ∑ a : ZMod p,
          star ((qft p : Matrix (ZMod p) (ZMod p) ℂ) a (y i)) *
            (qft p : Matrix (ZMod p) (ZMod p) ℂ) a (x i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [hsum]
    have hqft_orth (a b : ZMod p) :
        (∑ c : ZMod p, star ((qft p : Matrix (ZMod p) (ZMod p) ℂ) c a) *
          (qft p : Matrix (ZMod p) (ZMod p) ℂ) c b) = if a = b then 1 else 0 := by
      have hu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp (qft p).2) a) b
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
    rw [Finset.prod_congr rfl fun i _ => hqft_orth (y i) (x i)]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right hyx]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hyx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)⟩

/-- Matrix entries of the tensor power quantum Fourier transform `qftTensor k p`. -/
theorem qftTensor_apply (k p : ℕ) [NeZero p] (y x : Fin k → ZMod p) :
    (qftTensor k p : Matrix _ _ ℂ) y x =
      ∏ i : Fin k, (qft p : Matrix (ZMod p) (ZMod p) ℂ) (y i) (x i) := by
  simp only [qftTensor]; rfl

/-- Matrix entries of `quditModGate n p`. -/
theorem quditModGate_apply (n p : ℕ) [NeZero p] (y x : Fin (n + 1) → ZMod p) :
    (quditModGate n p : Matrix _ _ ℂ) y x = if y = quditModPerm n p x then 1 else 0 := by
  simp only [quditModGate, permUnitary]; rfl

/-- Matrix entries of `quditFanoutGate n p`. -/
theorem quditFanoutGate_apply (n p : ℕ) [NeZero p] (y x : Fin (n + 1) → ZMod p) :
    (quditFanoutGate n p : Matrix _ _ ℂ) y x = if y = quditFanoutPerm n p x then 1 else 0 := by
  simp only [quditFanoutGate, permUnitary]; rfl

/-- Fourier conjugation identity expressing the `(n + 1)`-qudit modular-sum gate in terms of the
`(n + 1)`-qudit fanout gate for any modulus `p` with `[NeZero p]`. -/
theorem quditModGate_eq_conj_qft_fanout (n p : ℕ) [NeZero p] :
    quditModGate n p = star (qftTensor (n + 1) p) * quditFanoutGate n p * qftTensor (n + 1) p := by
  have hcomm : qftTensor (n + 1) p * quditModGate n p =
      quditFanoutGate n p * qftTensor (n + 1) p := by
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Submonoid.coe_mul, quditModGate, quditFanoutGate,
      mul_permUnitary_apply, permUnitary_mul_apply, qftTensor_apply, qftTensor_apply]
    have hprod_eq (u v : Fin (n + 1) → ZMod p) :
        (∏ i : Fin (n + 1), (qft p : Matrix (ZMod p) (ZMod p) ℂ) (u i) (v i)) =
          ((((Real.sqrt p)⁻¹ : ℝ) : ℂ) ^ (n + 1)) *
            ZMod.stdAddChar (∑ i : Fin (n + 1), u i * v i) := by
      simp only [qft_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      have hchar (s : Finset (Fin (n + 1))) :
          (∏ i ∈ s, (ZMod.stdAddChar (u i * v i) : ℂ)) =
            ZMod.stdAddChar (∑ i ∈ s, u i * v i) := by
        classical
        induction s using Finset.induction_on with
        | empty => simp [AddChar.map_zero_eq_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddChar.map_add_eq_mul]
      exact hchar Finset.univ
    rw [hprod_eq, hprod_eq]
    congr 2
    simp only [Fin.sum_univ_succ, quditModPerm, quditFanoutPerm, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
    rw [mul_sub, Finset.mul_sum, sub_add_eq_add_sub, add_sub_assoc]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hstar_mul : star (qftTensor (n + 1) p) * qftTensor (n + 1) p = 1 :=
    Subtype.ext (Unitary.coe_star_mul_self (qftTensor (n + 1) p))
  calc
    quditModGate n p = 1 * quditModGate n p := (one_mul _).symm
    _ = (star (qftTensor (n + 1) p) * qftTensor (n + 1) p) * quditModGate n p := by
      rw [hstar_mul]
    _ = star (qftTensor (n + 1) p) * (qftTensor (n + 1) p * quditModGate n p) := mul_assoc ..
    _ = star (qftTensor (n + 1) p) * (quditFanoutGate n p * qftTensor (n + 1) p) := by rw [hcomm]
    _ = star (qftTensor (n + 1) p) * quditFanoutGate n p * qftTensor (n + 1) p :=
      (mul_assoc ..).symm

/-- Dual Fourier conjugation identity expressing the `(n + 1)`-qudit fanout gate in terms of the
`(n + 1)`-qudit modular-sum gate. -/
theorem quditFanoutGate_eq_conj_qft_mod (n p : ℕ) [NeZero p] :
    quditFanoutGate n p =
      qftTensor (n + 1) p * quditModGate n p * star (qftTensor (n + 1) p) := by
  have hmul_star : qftTensor (n + 1) p * star (qftTensor (n + 1) p) = 1 :=
    Subtype.ext (Unitary.coe_mul_star_self (qftTensor (n + 1) p))
  rw [quditModGate_eq_conj_qft_fanout]
  calc
    quditFanoutGate n p = 1 * quditFanoutGate n p * 1 := by simp
    _ = (qftTensor (n + 1) p * star (qftTensor (n + 1) p)) * quditFanoutGate n p *
          (qftTensor (n + 1) p * star (qftTensor (n + 1) p)) := by
      rw [hmul_star]
    _ = qftTensor (n + 1) p *
          (star (qftTensor (n + 1) p) * quditFanoutGate n p * qftTensor (n + 1) p) *
          star (qftTensor (n + 1) p) := by simp only [mul_assoc]

end CslibFrontier.Foundations.Quantum

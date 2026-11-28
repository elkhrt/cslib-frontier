module

public import CslibFrontier.Foundations.Quantum.CliffordGroup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transitivity and exact uniformity of the Clifford group on Pauli strings

This module proves that `CliffordGroup n` acts transitively on the `4^n - 1` non-identity
`n`-qubit Pauli strings under conjugation (`conjPauli`), and deduces exact fiber-size uniformity
as well as the exact count of Clifford elements mapping a non-identity Pauli to a `Z`-type Pauli.

## Main results

* `CslibFrontier.Foundations.Quantum.CliffordGroup.exists_conjPauli_eq`: transitivity on
  non-identity
  Paulis.
* `CslibFrontier.Foundations.Quantum.CliffordGroup.card_conjPauli_eq`: exact uniformity
  `#{C | conjPauli C p = q} * (4^n - 1) = |CliffordGroup n|`.
* `CslibFrontier.Foundations.Quantum.CliffordGroup.card_conjPauli_isZType`:
  `#{C | (conjPauli C p).1 = 0} * (2^n + 1) = |CliffordGroup n|`.
* `CslibFrontier.Foundations.Quantum.CliffordGroup.card_oneQubit_fixZ`: single-qubit `1/3`
  `Z`-fixing
  count.
-/

public section

namespace CslibFrontier.Foundations.Quantum

open Finset Cslib.Quantum Cslib.BitString

private theorem exists_conjPauli_eq_single_zero {n : ℕ} (hn : 0 < n)
    {a b : Fin n → Bool} (hab : (a, b) ≠ (0, 0)) :
    ∃ C : CliffordGroup n, conjPauli C (a, b) = (Pi.single ⟨0, hn⟩ true, 0) := by
  have hstep1 : ∀ (S : Finset (Fin n)) (a b : Fin n → Bool),
      ∃ C : CliffordGroup n,
        (conjPauli C (a, b)).1 = (fun k ↦ if k ∈ S then a k || b k else a k) ∧
        (conjPauli C (a, b)).2 = (fun k ↦ if k ∈ S then false else b k) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro a b; exact ⟨1, by simp [conjPauli_one], by simp [conjPauli_one]⟩
    | insert j S hj ih =>
      intro a b
      obtain ⟨C₁, h1a, h1b⟩ := ih a b
      have ha1j : (conjPauli C₁ (a, b)).1 j = a j := by rw [h1a]; simp [hj]
      have hb1j : (conjPauli C₁ (a, b)).2 j = b j := by rw [h1b]; simp [hj]
      cases hbj : b j
      · refine ⟨C₁, ?_, ?_⟩
        · ext k; rw [h1a]; by_cases hk : k = j
          · subst hk; simp [hj, hbj]
          · simp [hk]
        · ext k; rw [h1b]; by_cases hk : k = j
          · subst hk; simp [hj, hbj]
          · simp [hk]
      · cases haj : a j
        · let H : CliffordGroup n :=
            ⟨place (singleWire j) Cslib.Quantum.Gate.hadamard, hadamard_mem_cliffordGroup j⟩
          refine ⟨H * C₁, ?_, ?_⟩
          · rw [conjPauli_mul, conjPauli_hadamard]
            ext k; by_cases hk : k = j
            · subst hk; simp [hb1j, hbj]
            · simp [Function.update, hk, h1a]
          · rw [conjPauli_mul, conjPauli_hadamard]
            ext k; by_cases hk : k = j
            · subst hk; simp [ha1j, haj]
            · simp [Function.update, hk, h1b]
        · let Sgate : CliffordGroup n :=
            ⟨place (singleWire j) phaseS, phaseS_mem_cliffordGroup j⟩
          refine ⟨Sgate * C₁, ?_, ?_⟩
          · rw [conjPauli_mul, conjPauli_phaseS]
            ext k; by_cases hk : k = j
            · subst hk; simp [ha1j, haj]
            · simp [hk, h1a]
          · rw [conjPauli_mul, conjPauli_phaseS]
            ext k; by_cases hk : k = j
            · subst hk; simp [ha1j, hb1j, haj, hbj]
            · simp [Function.update, hk, h1b]
  obtain ⟨C₁, h1a, h1b⟩ := hstep1 univ a b
  have hb0 : (0 : Bool) = false := rfl
  set a₁ := (conjPauli C₁ (a, b)).1
  have h1b0 : (conjPauli C₁ (a, b)).2 = 0 := by ext k; rw [h1b]; simp [hb0]
  have ha1_ne : a₁ ≠ 0 := by
    intro h0
    apply hab
    apply Prod.ext <;> ext k
    · have hk := congrFun h0 k; rw [h1a] at hk
      simp only [mem_univ, ↓reduceIte, Pi.zero_apply, hb0, Bool.or_eq_false_iff] at hk
      exact hk.1
    · have hk := congrFun h0 k; rw [h1a] at hk
      simp only [mem_univ, ↓reduceIte, Pi.zero_apply, hb0, Bool.or_eq_false_iff] at hk
      exact hk.2
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, a₁ j₀ = true := by
    by_contra h; apply ha1_ne; ext k; cases hk : a₁ k
    · rfl
    · exact (h ⟨k, hk⟩).elim
  have hstep2 : ∀ (S : Finset (Fin n)), j₀ ∉ S →
      ∀ (u : Fin n → Bool), u j₀ = true →
        ∃ C : CliffordGroup n,
          conjPauli C (u, 0) = (fun k ↦ if k ∈ S then false else u k, 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ u _; exact ⟨1, by simp [conjPauli_one]⟩
    | insert j S hj ih =>
      intro hj0S u huj0
      have hne : j₀ ≠ j := fun h ↦ hj0S (by simp [h])
      have hj0S' : j₀ ∉ S := fun h ↦ hj0S (Finset.mem_insert_of_mem h)
      obtain ⟨C₂, hC₂⟩ := ih hj0S' u huj0
      set u' : Fin n → Bool := fun k ↦ if k ∈ S then false else u k
      cases huj : u j
      · refine ⟨C₂, ?_⟩
        rw [hC₂]
        congr 1; ext k; by_cases hk : k = j
        · subst hk; simp [u', hj, huj]
        · simp [u', hk]
      · let Cnot : CliffordGroup n :=
          ⟨place (twoWires hne) Cslib.Quantum.Gate.cnot, cnot_mem_cliffordGroup hne⟩
        refine ⟨Cnot * C₂, ?_⟩
        rw [conjPauli_mul, hC₂, conjPauli_cnot]
        apply Prod.ext
        · ext k; by_cases hk : k = j
          · subst hk; simp [u', hj, huj, hj0S', huj0]
          · simp [Function.update, hk, u']
        · ext k; by_cases hk : k = j₀
          · subst hk; simp [hb0]
          · simp [Function.update, hk]
  obtain ⟨C₂, hC₂⟩ := hstep2 (univ.erase j₀) (Finset.notMem_erase j₀ univ) a₁ hj₀
  have hC₂_eq : conjPauli (C₂ * C₁) (a, b) = (Pi.single j₀ true, 0) := by
    rw [conjPauli_mul]
    have hpair : conjPauli C₁ (a, b) = (a₁, 0) := Prod.ext rfl h1b0
    rw [hpair, hC₂]
    congr 1; ext k; by_cases hk : k = j₀
    · subst hk; simp [hj₀]
    · simp [hk, hb0]
  let z0 : Fin n := ⟨0, hn⟩
  by_cases hjz : j₀ = z0
  · subst hjz; exact ⟨C₂ * C₁, hC₂_eq⟩
  · let Cnot1 : CliffordGroup n :=
      ⟨place (twoWires hjz) Cslib.Quantum.Gate.cnot, cnot_mem_cliffordGroup hjz⟩
    let Cnot2 : CliffordGroup n :=
      ⟨place (twoWires (Ne.symm hjz)) Cslib.Quantum.Gate.cnot,
        cnot_mem_cliffordGroup (Ne.symm hjz)⟩
    refine ⟨Cnot2 * Cnot1 * (C₂ * C₁), ?_⟩
    rw [conjPauli_mul, hC₂_eq, conjPauli_mul, conjPauli_cnot, conjPauli_cnot]
    apply Prod.ext
    · ext k
      by_cases hkj : k = j₀
      · subst hkj; simp [Function.update, hjz, z0, hb0]
      · by_cases hkz : k = z0
        · subst hkz; simp [Function.update, Ne.symm hjz, z0, hb0]
        · simp [Function.update, hkj, hkz, z0, hb0]
    · ext k; by_cases hk : k = z0
      · subst hk; simp [Function.update, hb0]
      · by_cases hkj : k = j₀
        · subst hkj; simp [Function.update, hjz, hb0]
        · simp [Function.update, hk, hkj]

/-- **Transitivity of `CliffordGroup n` on non-identity Pauli strings**. -/
theorem CliffordGroup.exists_conjPauli_eq {n : ℕ}
    {a b a' b' : Fin n → Bool} (hab : (a, b) ≠ (0, 0)) (hab' : (a', b') ≠ (0, 0)) :
    ∃ C : CliffordGroup n, conjPauli C (a, b) = (a', b') := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0; apply hab; apply Prod.ext <;> exact Subsingleton.elim _ _
  obtain ⟨C₁, h₁⟩ := exists_conjPauli_eq_single_zero hn hab
  obtain ⟨C₂, h₂⟩ := exists_conjPauli_eq_single_zero hn hab'
  refine ⟨C₂⁻¹ * C₁, ?_⟩
  rw [conjPauli_mul, h₁, ← h₂, ← conjPauli_mul, inv_mul_cancel, conjPauli_one]

/-- Exact uniformity of `conjPauli C (a, b)` over the `4^n - 1` non-identity Pauli strings. -/
theorem CliffordGroup.card_conjPauli_eq {n : ℕ}
    {a b a' b' : Fin n → Bool} (hab : (a, b) ≠ (0, 0)) (hab' : (a', b') ≠ (0, 0)) :
    (univ.filter fun C : CliffordGroup n ↦ conjPauli C (a, b) = (a', b')).card * (4 ^ n - 1) =
      Fintype.card (CliffordGroup n) := by
  classical
  have hfiber_eq : ∀ q : (Fin n → Bool) × (Fin n → Bool), q ≠ (0, 0) →
      (univ.filter fun C : CliffordGroup n ↦ conjPauli C (a, b) = q).card =
        (univ.filter fun C : CliffordGroup n ↦ conjPauli C (a, b) = (a', b')).card := by
    rintro ⟨qa, qb⟩ hq
    obtain ⟨G, hG⟩ := CliffordGroup.exists_conjPauli_eq hab' hq
    refine Finset.card_bij (fun C _ ↦ G⁻¹ * C) ?_ ?_ ?_
    · intro C hC
      simp only [mem_filter, mem_univ, true_and] at hC ⊢
      rw [conjPauli_mul, hC, ← hG, ← conjPauli_mul, inv_mul_cancel, conjPauli_one]
    · intro C₁ _ C₂ _ h; exact mul_left_cancel h
    · intro C hC
      simp only [mem_filter, mem_univ, true_and] at hC
      refine ⟨G * C, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [conjPauli_mul, hC, hG]
  let nonId : Finset ((Fin n → Bool) × (Fin n → Bool)) := univ.erase (0, 0)
  have hcard_nonId : nonId.card = 4 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_pi]
    simp only [Fintype.card_bool, prod_const, card_univ, Fintype.card_fin]
    rw [← mul_pow]; norm_num
  have hpart : Fintype.card (CliffordGroup n) =
      ∑ q ∈ nonId, (univ.filter fun C : CliffordGroup n ↦ conjPauli C (a, b) = q).card := by
    rw [← Finset.card_univ]
    have hmap : ∀ C ∈ (univ : Finset (CliffordGroup n)), conjPauli C (a, b) ∈ nonId := by
      intro C _
      rw [Finset.mem_erase]
      exact ⟨fun h ↦ hab ((conjPauli_eq_zero_iff C (a, b)).mp h), mem_univ _⟩
    exact Finset.card_eq_sum_card_fiberwise
      (f := fun C : CliffordGroup n ↦ conjPauli C (a, b)) (s := univ) (t := nonId) hmap
  rw [hpart]
  have hsum : ∑ q ∈ nonId, (univ.filter fun C : CliffordGroup n ↦ conjPauli C (a, b) = q).card =
      ∑ _q ∈ nonId, (univ.filter fun C : CliffordGroup n ↦ conjPauli C (a, b) = (a', b')).card := by
    refine Finset.sum_congr rfl fun q hq ↦ hfiber_eq q (Finset.ne_of_mem_erase hq)
  rw [hsum, Finset.sum_const, hcard_nonId, smul_eq_mul, mul_comm]

/-- Counting the Clifford elements mapping a fixed non-identity Pauli to a `Z`-type Pauli:
`# {C | (conjPauli C (a, b)).1 = 0} * (2^n + 1) = |CliffordGroup n|`. -/
theorem CliffordGroup.card_conjPauli_isZType {n : ℕ}
    {a b : Fin n → Bool} (hab : (a, b) ≠ (0, 0)) :
    (univ.filter fun C : CliffordGroup n ↦ (conjPauli C (a, b)).1 = 0).card * (2 ^ n + 1) =
      Fintype.card (CliffordGroup n) := by
  classical
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0; apply hab; apply Prod.ext <;> exact Subsingleton.elim _ _
  have h2pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have h2ne : 2 ^ n - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn
    omega
  let zNonId : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    (univ.erase (0 : Fin n → Bool)).image (fun z ↦ (0, z))
  have hcard_z : zNonId.card = 2 ^ n - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).2),
      Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_pi]
    simp
  have hfiber : (univ.filter fun C : CliffordGroup n ↦ (conjPauli C (a, b)).1 = 0).card =
      ∑ q ∈ zNonId, (univ.filter fun C : CliffordGroup n ↦ conjPauli C (a, b) = q).card := by
    have hmap : ∀ C ∈ univ.filter (fun C : CliffordGroup n ↦ (conjPauli C (a, b)).1 = 0),
        conjPauli C (a, b) ∈ zNonId := by
      intro C hC
      simp only [mem_filter, mem_univ, true_and] at hC
      rw [Finset.mem_image]
      refine ⟨(conjPauli C (a, b)).2, ?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨fun hz ↦ hab ((conjPauli_eq_zero_iff C (a, b)).mp (Prod.ext hC hz)), mem_univ _⟩
      · exact Prod.ext hC.symm rfl
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun C : CliffordGroup n ↦ conjPauli C (a, b))
      (s := univ.filter fun C : CliffordGroup n ↦ (conjPauli C (a, b)).1 = 0)
      (t := zNonId) hmap
    rw [hfib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    congr 1; ext C
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hq
      rfl
  have hmul : (univ.filter fun C : CliffordGroup n ↦ (conjPauli C (a, b)).1 = 0).card *
      (4 ^ n - 1) = (2 ^ n - 1) * Fintype.card (CliffordGroup n) := by
    rw [hfiber, Finset.sum_mul]
    have hterm : ∀ q ∈ zNonId,
        (univ.filter fun C : CliffordGroup n ↦ conjPauli C (a, b) = q).card * (4 ^ n - 1) =
          Fintype.card (CliffordGroup n) := by
      intro q hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
      exact CliffordGroup.card_conjPauli_eq hab
        (fun h ↦ (Finset.ne_of_mem_erase hz) (Prod.mk.inj h).2)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_z, smul_eq_mul]
  have hfac : 4 ^ n - 1 = (2 ^ n - 1) * (2 ^ n + 1) := by
    have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [h4]
    have h4pos : 1 ≤ 2 ^ n * 2 ^ n := by nlinarith
    zify [h2pos, h4pos]
    ring
  rw [hfac, ← mul_assoc, mul_comm _ (2 ^ n - 1), mul_assoc] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h2ne) hmul

/-- For `n = 1`, exactly `1 / 3` of single-qubit Clifford unitaries map `Z` to `± Z`. -/
theorem CliffordGroup.card_oneQubit_fixZ :
    (univ.filter fun C : CliffordGroup 1 ↦
      conjPauli C (0, fun _ ↦ true) = (0, fun _ ↦ true)).card * 3 =
      Fintype.card (CliffordGroup 1) := by
  have hne : ((0 : Fin 1 → Bool), (fun _ : Fin 1 ↦ true)) ≠ (0, 0) := by
    intro h; have := congrFun (Prod.mk.inj h).2 0; simp at this
  simpa using CliffordGroup.card_conjPauli_eq hne hne

end CslibFrontier.Foundations.Quantum

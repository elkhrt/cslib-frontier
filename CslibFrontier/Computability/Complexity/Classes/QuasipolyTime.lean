module

public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Quasipolynomial Time

This module defines the deterministic quasipolynomial time complexity class
`QuasipolyTime enc := ⋃ c : ℕ, DTIME enc (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ c))` relative to an
encoding `enc : α ↪ List Bool`, establishes its downward closure under polynomial-time many-one
reductions, proves `P enc ⊆ QuasipolyTime enc`, and provides a timed-reduction pullback lemma for
padded computations whose padding exponent is bounded by a polylogarithm of the input length.

## Main definitions

* `CslibFrontier.Computability.Complexity.QuasipolyTime`: deterministic quasipolynomial time
  `DTIME(2 ^ (polylog n))`.

## Main results

* `CslibFrontier.Computability.Complexity.QuasipolyTime.of_polyTimeReducible`: downward closure
  of `QuasipolyTime` under polynomial-time many-one reductions.
* `CslibFrontier.Computability.Complexity.P_subset_QuasipolyTime`: deterministic polynomial time
  is contained in `QuasipolyTime`.
* `CslibFrontier.Computability.Complexity.preimage_mem_quasipoly_of_pad`: pullback into
  `QuasipolyTime` along computations running in time `O(2 ^ (D * ν a) * (|a| + 1) ^ D)` with
  polylogarithmic `ν`.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Deterministic quasipolynomial time: `DTIME(2 ^ (polylog n))`. -/
@[expose] def QuasipolyTime {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, DTIME enc (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ c))

private theorem one_le_log2_add_two (n : ℕ) : 1 ≤ Nat.log 2 (n + 2) :=
  Nat.le_log_of_pow_le (by norm_num) (by omega)

private theorem two_pow_mul_pow_le (A c L : ℕ) :
    2 ^ (A * L ^ c) ≤ 2 ^ (A * A ^ c) * 2 ^ (L ^ (c + 1)) := by
  by_cases hAL : A ≤ L
  · have h1 : A * L ^ c ≤ L ^ (c + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hAL
    calc 2 ^ (A * L ^ c) ≤ 2 ^ (L ^ (c + 1)) := Nat.pow_le_pow_right (by norm_num) h1
      _ ≤ 2 ^ (A * A ^ c) * 2 ^ (L ^ (c + 1)) := Nat.le_mul_of_pos_left _ (by positivity)
  · have h1 : A * L ^ c ≤ A * A ^ c :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) c)
    calc 2 ^ (A * L ^ c) ≤ 2 ^ (A * A ^ c) := Nat.pow_le_pow_right (by norm_num) h1
      _ ≤ 2 ^ (A * A ^ c) * 2 ^ (L ^ (c + 1)) := Nat.le_mul_of_pos_right _ (by positivity)

private theorem log2_mul_pow_add_two_le (C D n : ℕ) :
    Nat.log 2 (C * (n + 1) ^ D + 2) ≤ (C + 2 * D + 2) * Nat.log 2 (n + 2) := by
  have hL : 1 ≤ Nat.log 2 (n + 2) := one_le_log2_add_two n
  have hn : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
  have hn' : n + 1 ≤ 2 ^ (2 * Nat.log 2 (n + 2)) := by
    have h1 : Nat.log 2 (n + 2) + 1 ≤ 2 * Nat.log 2 (n + 2) := by omega
    exact (by omega : n + 1 ≤ n + 2).trans
      (hn.le.trans (Nat.pow_le_pow_right (by norm_num) h1))
  have hC : C + 2 ≤ 2 ^ (C + 2) := (Nat.lt_two_pow_self (n := C + 2)).le
  have hbound : C * (n + 1) ^ D + 2 ≤ 2 ^ ((C + 2 * D + 2) * Nat.log 2 (n + 2)) := by
    have hpow : (n + 1) ^ D ≤ 2 ^ (2 * D * Nat.log 2 (n + 2)) := by
      calc (n + 1) ^ D ≤ (2 ^ (2 * Nat.log 2 (n + 2))) ^ D := Nat.pow_le_pow_left hn' D
        _ = 2 ^ (2 * D * Nat.log 2 (n + 2)) := by rw [← pow_mul]; congr 1; ring
    have hC2 : C + 2 ≤ 2 ^ ((C + 2) * Nat.log 2 (n + 2)) :=
      hC.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hL))
    calc C * (n + 1) ^ D + 2
        ≤ (C + 2) * 2 ^ (2 * D * Nat.log 2 (n + 2)) := by
          have : 1 ≤ 2 ^ (2 * D * Nat.log 2 (n + 2)) := Nat.one_le_two_pow
          nlinarith
      _ ≤ 2 ^ ((C + 2) * Nat.log 2 (n + 2)) * 2 ^ (2 * D * Nat.log 2 (n + 2)) :=
          Nat.mul_le_mul_right _ hC2
      _ = 2 ^ ((C + 2) * Nat.log 2 (n + 2) + 2 * D * Nat.log 2 (n + 2)) := (pow_add _ _ _).symm
      _ = 2 ^ ((C + 2 * D + 2) * Nat.log 2 (n + 2)) := by congr 1; ring
  have hlt : C * (n + 1) ^ D + 2 < 2 ^ ((C + 2 * D + 2) * Nat.log 2 (n + 2) + 1) :=
    lt_of_le_of_lt hbound (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hlt)

/-- `QuasipolyTime` is closed downward under polynomial-time many-one reductions. -/
theorem QuasipolyTime.of_polyTimeReducible {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hred : PolyTimeReducible encA encB A B) (hB : B ∈ QuasipolyTime encB) :
    A ∈ QuasipolyTime encA := by
  obtain ⟨f, hf, hpre⟩ := hred
  rw [QuasipolyTime, Set.mem_iUnion] at hB
  obtain ⟨c, hBc⟩ := hB
  obtain ⟨T, S, hTpoly, _, hfO⟩ := hf.exists_computableInO
  obtain ⟨cT, dT, hTle⟩ := hTpoly.exists_le
  obtain ⟨cL, dL, hLle⟩ := hf.polyBounded_length.exists_le
  let K := (cL + 2 * dL + 2) ^ c
  let c' := max (c + 1) 2
  have hmem : f ⁻¹' B ∈ DTIME encA (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ c')) := by
    let C_all := cT * 2 ^ ((2 * dT) * (2 * dT)) + 2 ^ (K * K ^ c) + 1
    refine preimage_mem_DTIME (C := C_all) hBc hfO fun a => ?_
    let n := (encA a).length
    let L := Nat.log 2 (n + 2)
    have hL1 : 1 ≤ L := one_le_log2_add_two n
    have hT1 : T a ≤ cT * 2 ^ ((2 * dT) * (2 * dT)) * 2 ^ (L ^ c') := by
      have hn : n + 1 ≤ 2 ^ (2 * L) := by
        have h1 : n + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
        have h2 : L + 1 ≤ 2 * L := by omega
        exact (by omega : n + 1 ≤ n + 2).trans
          (h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2))
      have hpow : (n + 1) ^ dT ≤ 2 ^ (2 * dT * L) := by
        calc (n + 1) ^ dT ≤ (2 ^ (2 * L)) ^ dT := Nat.pow_le_pow_left hn dT
          _ = 2 ^ (2 * dT * L) := by rw [← pow_mul]; congr 1; ring
      have h2 := two_pow_mul_pow_le (2 * dT) 1 L
      simp only [pow_one] at h2
      have hLpow : L ^ 2 ≤ L ^ c' := Nat.pow_le_pow_right hL1 (le_max_right _ _)
      calc T a ≤ cT * (n + 1) ^ dT := hTle a
        _ ≤ cT * 2 ^ (2 * dT * L) := Nat.mul_le_mul_left cT hpow
        _ ≤ cT * (2 ^ ((2 * dT) * (2 * dT)) * 2 ^ (L ^ 2)) := Nat.mul_le_mul_left cT h2
        _ ≤ cT * (2 ^ ((2 * dT) * (2 * dT)) * 2 ^ (L ^ c')) :=
            Nat.mul_le_mul_left cT
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hLpow))
        _ = cT * 2 ^ ((2 * dT) * (2 * dT)) * 2 ^ (L ^ c') := by ring
    have hB1 : 2 ^ ((Nat.log 2 ((encB (f a)).length + 2)) ^ c) ≤
        2 ^ (K * K ^ c) * 2 ^ (L ^ c') := by
      have hlog : Nat.log 2 ((encB (f a)).length + 2) ≤ (cL + 2 * dL + 2) * L := by
        have h1 : (encB (f a)).length + 2 ≤ cL * (n + 1) ^ dL + 2 :=
          Nat.add_le_add_right (hLle a) 2
        exact (Nat.log_mono_right h1).trans (log2_mul_pow_add_two_le cL dL n)
      have hpow : (Nat.log 2 ((encB (f a)).length + 2)) ^ c ≤ K * L ^ c := by
        calc (Nat.log 2 ((encB (f a)).length + 2)) ^ c
            ≤ ((cL + 2 * dL + 2) * L) ^ c := Nat.pow_le_pow_left hlog c
          _ = K * L ^ c := Nat.mul_pow _ _ _
      have h2 := two_pow_mul_pow_le K c L
      have hLpow : L ^ (c + 1) ≤ L ^ c' := Nat.pow_le_pow_right hL1 (le_max_left _ _)
      calc 2 ^ ((Nat.log 2 ((encB (f a)).length + 2)) ^ c)
          ≤ 2 ^ (K * L ^ c) := Nat.pow_le_pow_right (by norm_num) hpow
        _ ≤ 2 ^ (K * K ^ c) * 2 ^ (L ^ (c + 1)) := h2
        _ ≤ 2 ^ (K * K ^ c) * 2 ^ (L ^ c') :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hLpow)
    calc T a + 2 ^ (Nat.log 2 ((encB (f a)).length + 2)) ^ c
        ≤ cT * 2 ^ ((2 * dT) * (2 * dT)) * 2 ^ (L ^ c') + 2 ^ (K * K ^ c) * 2 ^ (L ^ c') :=
          Nat.add_le_add hT1 hB1
      _ = (cT * 2 ^ ((2 * dT) * (2 * dT)) + 2 ^ (K * K ^ c)) * 2 ^ (L ^ c') := by ring
      _ ≤ C_all * 2 ^ (L ^ c') + C_all := by
          dsimp only [C_all]
          exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _)
  have hA_eq : A = f ⁻¹' B := Set.ext fun a => hpre a
  rw [hA_eq, QuasipolyTime, Set.mem_iUnion]
  exact ⟨c', hmem⟩

/-- Deterministic polynomial time is contained in deterministic quasipolynomial time. -/
theorem P_subset_QuasipolyTime {α : Type*} (enc : α ↪ List Bool) :
    P enc ⊆ QuasipolyTime enc := by
  intro A hA
  rw [mem_P_iff_exists_mem_DTIME] at hA
  obtain ⟨k, hAk⟩ := hA
  rw [QuasipolyTime, Set.mem_iUnion]
  refine ⟨2, DTIME_mono_of_le_mul_add (C := 2 ^ ((2 * k) * (2 * k))) (fun n => ?_) hAk⟩
  let L := Nat.log 2 (n + 2)
  have h1 : n + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
  have hL1 : 1 ≤ L := one_le_log2_add_two n
  have hn : n ≤ 2 ^ (2 * L) :=
    (by omega : n ≤ n + 2).trans (h1.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hpow : n ^ k ≤ 2 ^ (2 * k * L) := by
    calc n ^ k ≤ (2 ^ (2 * L)) ^ k := Nat.pow_le_pow_left hn k
      _ = 2 ^ (2 * k * L) := by rw [← pow_mul]; congr 1; ring
  have h2 := two_pow_mul_pow_le (2 * k) 1 L
  simp only [pow_one] at h2
  exact (hpow.trans h2).trans (Nat.le_add_right _ _)

/-- Pullback into `QuasipolyTime` along a padded reduction whose padding exponent is bounded by a
polylogarithm of the input encoding length. -/
theorem preimage_mem_quasipoly_of_pad {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {g : α → β} {ν : α → ℕ} {B : Set β}
    {Cp Dp Cν Cl p_exp cA : ℕ} (hp : 1 ≤ p_exp)
    (hB : B ∈ DTIME encB (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ cA)))
    (hgO : ComputableInO g encA encB
      (fun a => Cp * 2 ^ (Dp * ν a) * ((encA a).length + 1) ^ Dp)
      (fun a => Cp * 2 ^ (Dp * ν a) * ((encA a).length + 1) ^ Dp))
    (hCν : ∀ a, ν a ≤ Cν * (Nat.log 2 ((encA a).length + 2)) ^ p_exp)
    (hCl : ∀ a, (encB (g a)).length ≤ Cl * 2 ^ (Dp * ν a) * ((encA a).length + 1) ^ Dp) :
    g ⁻¹' B ∈ QuasipolyTime encA := by
  let E₁ := Dp * Cν + 2 * Dp + 1
  let K₂ := (Cl + Dp * Cν + 2 * Dp + 4) ^ cA
  let exp_tot := max (p_exp + 1) (p_exp * cA + 1)
  have hmem : g ⁻¹' B ∈ DTIME encA (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ exp_tot)) := by
    let C_tot := Cp * 2 ^ (E₁ * E₁ ^ p_exp) + 2 ^ (K₂ * K₂ ^ (p_exp * cA)) + 1
    refine preimage_mem_DTIME (C := C_tot) hB hgO fun a => ?_
    let n := (encA a).length
    let L := Nat.log 2 (n + 2)
    have hL1 : 1 ≤ L := one_le_log2_add_two n
    have hn_le : n + 1 ≤ 2 ^ (2 * L) := by
      have h1 : n + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
      have h2 : L + 1 ≤ 2 * L := by omega
      exact (by omega : n + 1 ≤ n + 2).trans
        (h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2))
    have hpow_n : (n + 1) ^ Dp ≤ 2 ^ (2 * Dp * L) := by
      calc (n + 1) ^ Dp ≤ (2 ^ (2 * L)) ^ Dp := Nat.pow_le_pow_left hn_le Dp
        _ = 2 ^ (2 * Dp * L) := by rw [← pow_mul]; congr 1; ring
    have hL_le_p : L ≤ L ^ p_exp := Nat.le_self_pow (by omega) L
    have hmain_pow : 2 ^ (Dp * ν a) * (n + 1) ^ Dp ≤ 2 ^ (E₁ * L ^ p_exp) := by
      calc 2 ^ (Dp * ν a) * (n + 1) ^ Dp
          ≤ 2 ^ (Dp * (Cν * L ^ p_exp)) * 2 ^ (2 * Dp * L) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left Dp (hCν a)))
              hpow_n
        _ = 2 ^ (Dp * (Cν * L ^ p_exp) + 2 * Dp * L) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (E₁ * L ^ p_exp) := by
            apply Nat.pow_le_pow_right (by norm_num)
            have h1 : 2 * Dp * L ≤ 2 * Dp * L ^ p_exp := Nat.mul_le_mul_left _ hL_le_p
            have h2 : Dp * (Cν * L ^ p_exp) + 2 * Dp * L ^ p_exp =
                (Dp * Cν + 2 * Dp) * L ^ p_exp := by ring
            have h3 : (Dp * Cν + 2 * Dp) * L ^ p_exp ≤ E₁ * L ^ p_exp :=
              Nat.mul_le_mul_right _ (by dsimp only [E₁]; omega)
            omega
    have hT1 : Cp * 2 ^ (Dp * ν a) * (n + 1) ^ Dp ≤
        Cp * 2 ^ (E₁ * E₁ ^ p_exp) * 2 ^ (L ^ exp_tot) := by
      have h2 := two_pow_mul_pow_le E₁ p_exp L
      have hLp : L ^ (p_exp + 1) ≤ L ^ exp_tot := Nat.pow_le_pow_right hL1 (le_max_left _ _)
      calc Cp * 2 ^ (Dp * ν a) * (n + 1) ^ Dp
          = Cp * (2 ^ (Dp * ν a) * (n + 1) ^ Dp) := by ring
        _ ≤ Cp * 2 ^ (E₁ * L ^ p_exp) := Nat.mul_le_mul_left Cp hmain_pow
        _ ≤ Cp * (2 ^ (E₁ * E₁ ^ p_exp) * 2 ^ (L ^ (p_exp + 1))) := Nat.mul_le_mul_left Cp h2
        _ ≤ Cp * (2 ^ (E₁ * E₁ ^ p_exp) * 2 ^ (L ^ exp_tot)) :=
            Nat.mul_le_mul_left Cp
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hLp))
        _ = Cp * 2 ^ (E₁ * E₁ ^ p_exp) * 2 ^ (L ^ exp_tot) := by ring
    have hB1 : 2 ^ ((Nat.log 2 ((encB (g a)).length + 2)) ^ cA) ≤
        2 ^ (K₂ * K₂ ^ (p_exp * cA)) * 2 ^ (L ^ exp_tot) := by
      have hlen_pow : (encB (g a)).length + 2 <
          2 ^ ((Cl + Dp * Cν + 2 * Dp + 4) * L ^ p_exp + 1) := by
        have hCl2 : Cl + 2 ≤ 2 ^ ((Cl + 2) * L ^ p_exp) :=
          (Nat.lt_two_pow_self (n := Cl + 2)).le.trans
            (Nat.pow_le_pow_right (by norm_num)
              (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL1)))
        have h1 : (encB (g a)).length + 2 ≤ (Cl + 2) * 2 ^ (E₁ * L ^ p_exp) := by
          have hle := hCl a
          have hpos2 : 1 ≤ 2 ^ (E₁ * L ^ p_exp) := Nat.one_le_two_pow
          have hmul : Cl * 2 ^ (Dp * ν a) * (n + 1) ^ Dp ≤ Cl * 2 ^ (E₁ * L ^ p_exp) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left Cl hmain_pow
          nlinarith
        have h2 : (Cl + 2) * 2 ^ (E₁ * L ^ p_exp) ≤
            2 ^ ((Cl + Dp * Cν + 2 * Dp + 4) * L ^ p_exp) := by
          calc (Cl + 2) * 2 ^ (E₁ * L ^ p_exp)
              ≤ 2 ^ ((Cl + 2) * L ^ p_exp) * 2 ^ (E₁ * L ^ p_exp) :=
                Nat.mul_le_mul_right _ hCl2
            _ = 2 ^ ((Cl + 2) * L ^ p_exp + E₁ * L ^ p_exp) := (pow_add _ _ _).symm
            _ ≤ 2 ^ ((Cl + Dp * Cν + 2 * Dp + 4) * L ^ p_exp) := by
                apply Nat.pow_le_pow_right (by norm_num)
                rw [← Nat.add_mul]
                exact Nat.mul_le_mul_right _ (by dsimp only [E₁]; omega)
        exact lt_of_le_of_lt (h1.trans h2)
          (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
      have hlog : Nat.log 2 ((encB (g a)).length + 2) ≤
          (Cl + Dp * Cν + 2 * Dp + 4) * L ^ p_exp :=
        Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hlen_pow)
      have hpow : (Nat.log 2 ((encB (g a)).length + 2)) ^ cA ≤ K₂ * L ^ (p_exp * cA) := by
        calc (Nat.log 2 ((encB (g a)).length + 2)) ^ cA
            ≤ ((Cl + Dp * Cν + 2 * Dp + 4) * L ^ p_exp) ^ cA := Nat.pow_le_pow_left hlog cA
          _ = K₂ * (L ^ p_exp) ^ cA := Nat.mul_pow _ _ _
          _ = K₂ * L ^ (p_exp * cA) := by rw [← pow_mul]
      have h2 := two_pow_mul_pow_le K₂ (p_exp * cA) L
      have hLp : L ^ (p_exp * cA + 1) ≤ L ^ exp_tot :=
        Nat.pow_le_pow_right hL1 (le_max_right _ _)
      calc 2 ^ ((Nat.log 2 ((encB (g a)).length + 2)) ^ cA)
          ≤ 2 ^ (K₂ * L ^ (p_exp * cA)) := Nat.pow_le_pow_right (by norm_num) hpow
        _ ≤ 2 ^ (K₂ * K₂ ^ (p_exp * cA)) * 2 ^ (L ^ (p_exp * cA + 1)) := h2
        _ ≤ 2 ^ (K₂ * K₂ ^ (p_exp * cA)) * 2 ^ (L ^ exp_tot) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hLp)
    calc Cp * 2 ^ (Dp * ν a) * (n + 1) ^ Dp +
          2 ^ (Nat.log 2 ((encB (g a)).length + 2)) ^ cA
        ≤ Cp * 2 ^ (E₁ * E₁ ^ p_exp) * 2 ^ (L ^ exp_tot) +
            2 ^ (K₂ * K₂ ^ (p_exp * cA)) * 2 ^ (L ^ exp_tot) := Nat.add_le_add hT1 hB1
      _ = (Cp * 2 ^ (E₁ * E₁ ^ p_exp) + 2 ^ (K₂ * K₂ ^ (p_exp * cA))) * 2 ^ (L ^ exp_tot) := by
          ring
      _ ≤ C_tot * 2 ^ (L ^ exp_tot) + C_tot := by
          dsimp only [C_tot]
          exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _)
  exact Set.mem_iUnion.mpr ⟨exp_tot, hmem⟩

end CslibFrontier.Computability.Complexity

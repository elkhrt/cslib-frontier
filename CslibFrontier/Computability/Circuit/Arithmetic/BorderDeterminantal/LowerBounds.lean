/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal.FermatZeros
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Lower Bounds on Border and Exact Determinantal Complexity of Power Sums

Derives generating-function identities and Stirling-free exponential upper bounds on the conormal
critical-flag counts, establishing unconditional quadratic lower bounds on the border and exact
determinantal complexity of `x₁^n + ⋯ + xₙ^n` over every algebraically closed field of
characteristic zero (`n ≥ 3`):

* `(n - 1)^2 / (4 * e) ≤ r` for nonsymmetric representations (Zariski, Euclidean, Laurent,
  algebraic border, and exact `Cslib.Circuits.Arithmetic.determinantalComplexity`), and
* `(n - 1)^2 / (2 * e) ≤ r` for symmetric representations across all border and exact models,

together with the matching `Θ(n^2)` complexity sandwich over `ℂ`.

## Main results

* `conormalFlagBound_eq_coeff`, `symBound_eq_coeff`: generating-function coefficient identities.
* `conormalFlagBound_le_exp_bound`, `symBound_le_exp_bound`: exponential upper bounds.
* `zariski_border_det_powerSum_quadratic_lb`, `euclidean_border_det_powerSum_quadratic_lb`,
  `laurent_border_det_powerSum_quadratic_lb`, `border_det_powerSum_quadratic_lb`,
  `det_powerSum_quadratic_lb`, `borderDetComplexity_powerSum_lb`,
  `cslib_determinantalComplexity_powerSum_lb`: nonsymmetric quadratic lower bounds.
* `zariski_border_symDet_powerSum_quadratic_lb`, `euclidean_border_symDet_powerSum_quadratic_lb`,
  `laurent_border_symDet_powerSum_quadratic_lb`, `border_symDet_powerSum_quadratic_lb`,
  `symDet_powerSum_quadratic_lb`, `borderSymDetComplexity_powerSum_lb`: symmetric quadratic lower
  bounds.
* `powerSum_complexity_sandwich`: matching `Θ(n^2)` upper and lower complexity sandwich over `ℂ`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal

/-! ## 1. Generating-Function Identities and Small-Parameter Boundary Checks -/

/-- Generating-function coefficient identity for `conormalFlagBound`:
`[x^n u^{m-1} v^{m-1}] x (x + u)^m (x + v)^{m-1} (u + v)^{n-2} = conormalFlagBound m n`. -/
theorem conormalFlagBound_eq_coeff {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    let x : MvPolynomial (Fin 3) ℕ := MvPolynomial.X 0
    let u : MvPolynomial (Fin 3) ℕ := MvPolynomial.X 1
    let v : MvPolynomial (Fin 3) ℕ := MvPolynomial.X 2
    (x * (x + u) ^ m * (x + v) ^ (m - 1) * (u + v) ^ (n - 2)).coeff
        (Finsupp.single 0 n + Finsupp.single 1 (m - 1) + Finsupp.single 2 (m - 1)) =
      conormalFlagBound m n := by
  intro x u v
  set target : Fin 3 →₀ ℕ :=
    Finsupp.single 0 n + Finsupp.single 1 (m - 1) + Finsupp.single 2 (m - 1)
  rw [add_pow x u m, add_pow x v (m - 1), add_pow u v (n - 2)]
  simp only [Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ i j k : ℕ,
      (x * (x ^ i * u ^ (m - i) * (m.choose i : MvPolynomial (Fin 3) ℕ)) *
          (x ^ j * v ^ (m - 1 - j) * ((m - 1).choose j : MvPolynomial (Fin 3) ℕ)) *
          (u ^ k * v ^ (n - 2 - k) * ((n - 2).choose k : MvPolynomial (Fin 3) ℕ))).coeff target =
      if 1 + i + j = n ∧ (m - i) + k = m - 1 ∧ (m - 1 - j) + (n - 2 - k) = m - 1 then
        m.choose i * (m - 1).choose j * (n - 2).choose k
      else 0 := by
    intro i j k
    have hmon :
        x * (x ^ i * u ^ (m - i) * (m.choose i : MvPolynomial (Fin 3) ℕ)) *
          (x ^ j * v ^ (m - 1 - j) * ((m - 1).choose j : MvPolynomial (Fin 3) ℕ)) *
          (u ^ k * v ^ (n - 2 - k) * ((n - 2).choose k : MvPolynomial (Fin 3) ℕ)) =
        MvPolynomial.monomial
          (Finsupp.single 0 (1 + i + j) + Finsupp.single 1 ((m - i) + k) +
            Finsupp.single 2 ((m - 1 - j) + (n - 2 - k)))
          (m.choose i * (m - 1).choose j * (n - 2).choose k) := by
      have hx : x ^ (1 + i + j) =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 3) (1 + i + j)) 1 :=
        MvPolynomial.X_pow_eq_monomial
      have hu : u ^ ((m - i) + k) =
          MvPolynomial.monomial (Finsupp.single (1 : Fin 3) ((m - i) + k)) 1 :=
        MvPolynomial.X_pow_eq_monomial
      have hv : v ^ ((m - 1 - j) + (n - 2 - k)) =
          MvPolynomial.monomial (Finsupp.single (2 : Fin 3) ((m - 1 - j) + (n - 2 - k))) 1 :=
        MvPolynomial.X_pow_eq_monomial
      have hC : ∀ a : ℕ, (MvPolynomial.C a : MvPolynomial (Fin 3) ℕ) =
          (a : MvPolynomial (Fin 3) ℕ) :=
        fun a ↦ map_natCast (MvPolynomial.C : ℕ →+* MvPolynomial (Fin 3) ℕ) a
      calc
        x * (x ^ i * u ^ (m - i) * (m.choose i : MvPolynomial (Fin 3) ℕ)) *
            (x ^ j * v ^ (m - 1 - j) * ((m - 1).choose j : MvPolynomial (Fin 3) ℕ)) *
            (u ^ k * v ^ (n - 2 - k) * ((n - 2).choose k : MvPolynomial (Fin 3) ℕ))
          = MvPolynomial.C (m.choose i * (m - 1).choose j * (n - 2).choose k) *
              (x ^ (1 + i + j) * u ^ ((m - i) + k) * v ^ ((m - 1 - j) + (n - 2 - k))) := by
            simp only [hC, Nat.cast_mul, pow_add, pow_one]; ring
        _ = MvPolynomial.monomial _ _ := by
            rw [hx, hu, hv, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
              MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single (0 : Fin 3) (1 + i + j) + Finsupp.single 1 ((m - i) + k) +
        Finsupp.single 2 ((m - 1 - j) + (n - 2 - k)) = target ↔
        1 + i + j = n ∧ (m - i) + k = m - 1 ∧ (m - 1 - j) + (n - 2 - k) = m - 1 := by
      constructor
      · intro heq
        have h0 := Finsupp.ext_iff.mp heq 0
        have h1 := Finsupp.ext_iff.mp heq 1
        have h2 := Finsupp.ext_iff.mp heq 2
        simp only [target, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          add_zero, zero_add] at h0 h1 h2
        exact ⟨h0, h1, h2⟩
      · rintro ⟨h0, h1, h2⟩
        rw [h0, h1, h2]
    simp only [hiff]
  simp_rw [hterm]
  trans ∑ i ∈ Finset.range (m + 1),
      ∑ k ∈ Finset.range (n - 2 + 1),
        ∑ j ∈ Finset.range (m - 1 + 1),
          if 1 + i + j = n ∧ (m - i) + k = m - 1 ∧ (m - 1 - j) + (n - 2 - k) = m - 1 then
            m.choose i * (m - 1).choose j * (n - 2).choose k
          else 0
  · refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  trans ∑ i ∈ Finset.range (m + 1),
      if 1 ≤ i ∧ i ≤ n - 1 then
        m.choose i * (m - 1).choose (n - 1 - i) * (n - 2).choose (i - 1)
      else 0
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hvalid : 1 ≤ i ∧ i ≤ n - 1
    · rw [ite_eq_left hvalid]
      by_cases hj_le : n - 1 - i ≤ m - 1
      · rw [Finset.sum_eq_single (i - 1)]
        · rw [Finset.sum_eq_single (n - 1 - i)]
          · rw [ite_eq_left (by omega)]
          · intro j _ hjne; rw [ite_eq_right (by omega)]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · intro k _ hkne
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [ite_eq_right (by omega)]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · have hch0 : (m - 1).choose (n - 1 - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch0, mul_zero, zero_mul]
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' : j ≤ m - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hvalid]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ite_eq_right (by omega)]
  · rw [← Finset.sum_filter]
    unfold conormalFlagBound
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    · intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hIcc, hnot⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨h1, h2⟩
      have hgt : m < i := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨h1, h2⟩⟩)
      rw [Nat.choose_eq_zero_of_lt hgt, zero_mul, zero_mul]

/-- Generating-function coefficient identity for the symmetric bound: `[x^n u^{m-1}] x (x + u)^m
(2 u)^{n-2} = 2^(n - 2) * m.choose (n - 1)`. -/
theorem symBound_eq_coeff {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    let x : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 0
    let u : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 1
    (x * (x + u) ^ m * (2 * u) ^ (n - 2)).coeff
        (Finsupp.single 0 n + Finsupp.single 1 (m - 1)) =
      2 ^ (n - 2) * m.choose (n - 1) := by
  intro x u
  set target : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 (m - 1)
  rw [add_pow x u m, mul_pow]
  simp only [Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ i : ℕ,
      (x * (x ^ i * u ^ (m - i) * (m.choose i : MvPolynomial (Fin 2) ℕ)) *
          ((2 : MvPolynomial (Fin 2) ℕ) ^ (n - 2) * u ^ (n - 2))).coeff target =
      if 1 + i = n ∧ (m - i) + (n - 2) = m - 1 then 2 ^ (n - 2) * m.choose i else 0 := by
    intro i
    have hmon :
        x * (x ^ i * u ^ (m - i) * (m.choose i : MvPolynomial (Fin 2) ℕ)) *
          ((2 : MvPolynomial (Fin 2) ℕ) ^ (n - 2) * u ^ (n - 2)) =
        MvPolynomial.monomial
          (Finsupp.single 0 (1 + i) + Finsupp.single 1 ((m - i) + (n - 2)))
          (2 ^ (n - 2) * m.choose i) := by
      have hx : x ^ (1 + i) = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (1 + i)) 1 :=
        MvPolynomial.X_pow_eq_monomial
      have hu : u ^ ((m - i) + (n - 2)) =
          MvPolynomial.monomial (Finsupp.single (1 : Fin 2) ((m - i) + (n - 2))) 1 :=
        MvPolynomial.X_pow_eq_monomial
      have hC : ∀ a : ℕ, (MvPolynomial.C a : MvPolynomial (Fin 2) ℕ) =
          (a : MvPolynomial (Fin 2) ℕ) :=
        fun a ↦ map_natCast (MvPolynomial.C : ℕ →+* MvPolynomial (Fin 2) ℕ) a
      calc
        x * (x ^ i * u ^ (m - i) * (m.choose i : MvPolynomial (Fin 2) ℕ)) *
            ((2 : MvPolynomial (Fin 2) ℕ) ^ (n - 2) * u ^ (n - 2))
          = MvPolynomial.C (2 ^ (n - 2) * m.choose i) *
              (x ^ (1 + i) * u ^ ((m - i) + (n - 2))) := by
            simp only [hC, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_one]; ring
        _ = MvPolynomial.monomial _ _ := by
            rw [hx, hu, MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial,
              mul_one, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single (0 : Fin 2) (1 + i) + Finsupp.single 1 ((m - i) + (n - 2)) =
        target ↔ 1 + i = n ∧ (m - i) + (n - 2) = m - 1 := by
      constructor
      · intro heq
        have h0 := Finsupp.ext_iff.mp heq 0
        have h1 := Finsupp.ext_iff.mp heq 1
        simp only [target, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          add_zero, zero_add] at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨h0, h1⟩; rw [h0, h1]
    simp only [hiff]
  simp_rw [hterm]
  by_cases hnm : n - 1 ≤ m
  · rw [Finset.sum_eq_single (n - 1)]
    · rw [ite_eq_left (by omega)]
    · intro i _ hine; rw [ite_eq_right (by omega)]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ite_eq_right (by omega)]

/-- Boundary check: `B(m, 2) = m`. -/
theorem conormalFlagBound_two {m : ℕ} : conormalFlagBound m 2 = m := by
  unfold conormalFlagBound
  simp

/-- Boundary check: `B(1, n) = 0` for `n ≥ 3`. -/
theorem conormalFlagBound_one {n : ℕ} (hn : 3 ≤ n) : conormalFlagBound 1 n = 0 := by
  unfold conormalFlagBound
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
  by_cases hi1 : i = 1
  · subst hi1
    have hgt : 0 < n - 1 - 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  · have hgt : 1 < i := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]

/-- Boundary check: `B(m, 3) = 3 * C(m, 2)`. -/
theorem conormalFlagBound_three {m : ℕ} :
    conormalFlagBound m 3 = 3 * m.choose 2 := by
  unfold conormalFlagBound
  have hIcc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hch : m * (m - 1) = 2 * m.choose 2 := by
    have h := Nat.choose_two_right m
    have hdiv := Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    omega
  simp only [Nat.reduceSub, Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right,
    Nat.choose_self, mul_one]
  omega

/-! ## 2. Combinatorial and Asymptotic Estimates -/

/-- Vandermonde convolution identity `∑_{i ≤ s} C(a, i) C(b, s - i) = C(a + b, s)`. -/
theorem vandermonde_choose : ∀ (a b s : ℕ),
    (∑ i ∈ Finset.range (s + 1), a.choose i * b.choose (s - i)) = (a + b).choose s := by
  intro a
  induction a with
  | zero =>
    intro b s
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  | succ a ih =>
    intro b s
    cases s with
    | zero => simp
    | succ s =>
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
        Nat.choose_succ_succ, add_mul, Finset.sum_add_distrib]
      rw [ih b s]
      have hsecond : (∑ x ∈ Finset.range (s + 1), a.choose (x + 1) * b.choose (s - x)) +
          b.choose (s + 1) = (a + b).choose (s + 1) := by
        conv_rhs => rw [← ih b (s + 1), Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [add_assoc, hsecond, Nat.succ_add, Nat.choose_succ_succ]

/-- Upper bound `conormalFlagBound r m ≤ 2^(m - 2) * C(2r - 1, m - 1)`. -/
theorem conormalFlagBound_le_two_pow_mul_choose {r m : ℕ} (hr : 1 ≤ r) (hm : 3 ≤ m) :
    conormalFlagBound r m ≤ 2 ^ (m - 2) * (2 * r - 1).choose (m - 1) := by
  unfold conormalFlagBound
  have hterm_le : ∀ i ∈ Finset.Icc 1 (m - 1),
      r.choose i * (r - 1).choose (m - 1 - i) * (m - 2).choose (i - 1) ≤
        2 ^ (m - 2) * (r.choose i * (r - 1).choose (m - 1 - i)) := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
    have hch_le : (m - 2).choose (i - 1) ≤ 2 ^ (m - 2) := by
      rw [← Nat.sum_range_choose (m - 2)]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [mul_comm (2 ^ (m - 2))]
    exact Nat.mul_le_mul_left _ hch_le
  have hsub : Finset.Icc 1 (m - 1) ⊆ Finset.range (m - 1 + 1) := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨_, h2⟩
    exact Finset.mem_range.mpr (by omega)
  calc
    (∑ i ∈ Finset.Icc 1 (m - 1),
        r.choose i * (r - 1).choose (m - 1 - i) * (m - 2).choose (i - 1))
      ≤ ∑ i ∈ Finset.Icc 1 (m - 1),
          2 ^ (m - 2) * (r.choose i * (r - 1).choose (m - 1 - i)) := Finset.sum_le_sum hterm_le
    _ = 2 ^ (m - 2) *
          ∑ i ∈ Finset.Icc 1 (m - 1), r.choose i * (r - 1).choose (m - 1 - i) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 ^ (m - 2) *
          ∑ i ∈ Finset.range (m - 1 + 1), r.choose i * (r - 1).choose (m - 1 - i) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hsub)
    _ = 2 ^ (m - 2) * (r + (r - 1)).choose (m - 1) := by
        rw [vandermonde_choose r (r - 1) (m - 1)]
    _ = 2 ^ (m - 2) * (2 * r - 1).choose (m - 1) := by
        rw [show r + (r - 1) = 2 * r - 1 by omega]

/-- Absorption identity `(M + 1).choose (k + 1) * (k + 1) = (M + 1) * M.choose k`. -/
theorem succ_choose_succ_mul (M k : ℕ) :
    (M + 1).choose (k + 1) * (k + 1) = (M + 1) * M.choose k := by
  induction M generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  | succ M ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (M + 1) (k + 1), add_mul]
      have h1 : (M + 1).choose (k + 1) * (k + 2) =
          (M + 1).choose (k + 1) * (k + 1) + (M + 1).choose (k + 1) := by ring
      rw [h1, ih k, ih (k + 1), Nat.choose_succ_succ M k]
      ring

/-- Upper bound `N.choose k * k! ≤ N^k`. -/
theorem choose_mul_factorial_le_pow : ∀ (k N : ℕ),
    N.choose k * k.factorial ≤ N ^ k := by
  intro k
  induction k with
  | zero => intro N; simp
  | succ k ih =>
    intro N
    cases N with
    | zero => simp
    | succ M =>
      rw [Nat.factorial_succ, ← mul_assoc, succ_choose_succ_mul M k, mul_assoc]
      calc
        (M + 1) * (M.choose k * k.factorial)
          ≤ (M + 1) * M ^ k := Nat.mul_le_mul_left (M + 1) (ih M)
        _ ≤ (M + 1) * (M + 1) ^ k :=
            Nat.mul_le_mul_left (M + 1) (Nat.pow_le_pow_left (Nat.le_succ M) k)
        _ = (M + 1) ^ (k + 1) := by rw [pow_succ']

/-- Elementary Stirling-free factorial bound `k^k ≤ k! · e^k` via `1 + 1/k ≤ exp(1/k)`. -/
theorem pow_le_factorial_mul_exp_pow : ∀ k : ℕ,
    ((k : ℝ) ^ k) ≤ (k.factorial : ℝ) * (Real.exp 1) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, one_pow, Nat.factorial_one, one_mul]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        linarith
      linarith
    | succ m =>
      let K_nat := m + 1
      have hK_pos : (0 : ℝ) < (K_nat : ℝ) := by dsimp [K_nat]; positivity
      have hK_nz : (K_nat : ℝ) ≠ 0 := ne_of_gt hK_pos
      have hratio_le : (((K_nat + 1 : ℕ) : ℝ) / (K_nat : ℝ)) ≤ Real.exp (1 / (K_nat : ℝ)) := by
        have heq : (((K_nat + 1 : ℕ) : ℝ) / (K_nat : ℝ)) = 1 / (K_nat : ℝ) + 1 := by
          field_simp [hK_nz]
          push_cast
          ring
        rw [heq]
        exact Real.add_one_le_exp (1 / (K_nat : ℝ))
      have hpow_ratio : (((K_nat + 1 : ℕ) : ℝ) / (K_nat : ℝ)) ^ K_nat ≤ Real.exp 1 := by
        calc
          (((K_nat + 1 : ℕ) : ℝ) / (K_nat : ℝ)) ^ K_nat
            ≤ (Real.exp (1 / (K_nat : ℝ))) ^ K_nat :=
              pow_le_pow_left₀ (by positivity) hratio_le K_nat
          _ = Real.exp ((K_nat : ℝ) * (1 / (K_nat : ℝ))) :=
              (Real.exp_nat_mul (1 / (K_nat : ℝ)) K_nat).symm
          _ = Real.exp 1 := by rw [mul_one_div_cancel hK_nz]
      have hpow_K : (((K_nat + 1 : ℕ) : ℝ) ^ K_nat) ≤
          Real.exp 1 * ((K_nat.factorial : ℝ) * (Real.exp 1) ^ K_nat) := by
        have hid : ((K_nat + 1 : ℕ) : ℝ) ^ K_nat =
            (((K_nat + 1 : ℕ) : ℝ) / (K_nat : ℝ)) ^ K_nat * (K_nat : ℝ) ^ K_nat := by
          rw [← mul_pow, div_mul_cancel₀ _ hK_nz]
        rw [hid]
        exact mul_le_mul hpow_ratio ih (by positivity) (Real.exp_pos 1).le
      calc
        ((m + 1 + 1 : ℕ) : ℝ) ^ (m + 1 + 1)
          = ((K_nat + 1 : ℕ) : ℝ) * (((K_nat + 1 : ℕ) : ℝ) ^ K_nat) := by
            dsimp [K_nat]; rw [pow_succ']
        _ ≤ ((K_nat + 1 : ℕ) : ℝ) *
              (Real.exp 1 * ((K_nat.factorial : ℝ) * (Real.exp 1) ^ K_nat)) :=
            mul_le_mul_of_nonneg_left hpow_K (by positivity)
        _ = (((m + 1 + 1).factorial : ℕ) : ℝ) * (Real.exp 1) ^ (m + 1 + 1) := by
            dsimp only [K_nat]
            rw [Nat.factorial_succ (m + 1), Nat.cast_mul, pow_succ]
            ring

/-- Multiplication-form binomial bound `C(N, k) · k^k ≤ (N · e)^k`. -/
theorem choose_mul_pow_le_mul_exp_pow (N k : ℕ) :
    ((N.choose k : ℕ) : ℝ) * (k : ℝ) ^ k ≤ ((N : ℝ) * Real.exp 1) ^ k := by
  have h1 : ((N.choose k : ℕ) : ℝ) * (k.factorial : ℝ) ≤ (N : ℝ) ^ k := by
    exact_mod_cast choose_mul_factorial_le_pow k N
  have h2 := pow_le_factorial_mul_exp_pow k
  have hexp_nonneg : (0 : ℝ) ≤ (Real.exp 1) ^ k := pow_nonneg (Real.exp_pos 1).le k
  calc
    ((N.choose k : ℕ) : ℝ) * (k : ℝ) ^ k
      ≤ ((N.choose k : ℕ) : ℝ) * ((k.factorial : ℝ) * (Real.exp 1) ^ k) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = (((N.choose k : ℕ) : ℝ) * (k.factorial : ℝ)) * (Real.exp 1) ^ k := by ring
    _ ≤ (N : ℝ) ^ k * (Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_right h1 hexp_nonneg
    _ = ((N : ℝ) * Real.exp 1) ^ k := by rw [mul_pow]

/-- Real `k`-th root monotonicity for `k ≥ 1` and `b ≥ 0`. -/
private theorem le_of_pow_le_pow_pos {a b : ℝ} {k : ℕ} (hk : 1 ≤ k) (hb : 0 ≤ b)
    (hpow : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hgt : b ^ k < a ^ k := pow_lt_pow_left₀ hlt hb (by omega)
  linarith

/-- Explicit real upper bound on `conormalFlagBound r m`:
`conormalFlagBound r m ≤ (4 * e * r / (m - 1))^(m - 1)`. -/
theorem conormalFlagBound_le_exp_bound {r m : ℕ} (hr : 1 ≤ r) (hm : 3 ≤ m) :
    (conormalFlagBound r m : ℝ) ≤ (4 * Real.exp 1 * (r : ℝ) / ((m : ℝ) - 1)) ^ (m - 1) := by
  let k := m - 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; exact_mod_cast (by omega : 0 < m - 1)
  have hk_pow_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
  have hcast_k : (k : ℝ) = (m : ℝ) - 1 := by
    dsimp [k]; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [← hcast_k, div_pow, le_div_iff₀ hk_pow_pos]
  have hnat : conormalFlagBound r m ≤ 2 ^ k * (2 * r - 1).choose k := by
    have h1 := conormalFlagBound_le_two_pow_mul_choose hr hm
    have h2 : 2 ^ (m - 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    exact le_trans h1 (Nat.mul_le_mul_right _ h2)
  have hreal : (conormalFlagBound r m : ℝ) ≤ (2 : ℝ) ^ k * (((2 * r - 1).choose k : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h2r_le : ((2 * r - 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
    have h : (2 * r - 1 : ℕ) ≤ 2 * r := by omega
    exact_mod_cast h
  calc
    (conormalFlagBound r m : ℝ) * (k : ℝ) ^ k
      ≤ ((2 : ℝ) ^ k * (((2 * r - 1).choose k : ℕ) : ℝ)) * (k : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hreal hk_pow_pos.le
    _ = (2 : ℝ) ^ k * ((((2 * r - 1).choose k : ℕ) : ℝ) * (k : ℝ) ^ k) := by ring
    _ ≤ (2 : ℝ) ^ k * (((2 * r - 1 : ℕ) : ℝ) * Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_left (choose_mul_pow_le_mul_exp_pow (2 * r - 1) k) (by positivity)
    _ ≤ (2 : ℝ) ^ k * ((2 * (r : ℝ)) * Real.exp 1) ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right h2r_le (Real.exp_pos 1).le) k
    _ = (4 * Real.exp 1 * (r : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring

/-- Explicit real upper bound on the symmetric combinatorial bound: `2^(m - 2) * C(r, m - 1) ≤ (2
* e * r / (m - 1))^(m - 1)`. -/
theorem symBound_le_exp_bound {r m : ℕ} (hm : 3 ≤ m) :
    ((2 ^ (m - 2) * r.choose (m - 1) : ℕ) : ℝ) ≤
      (2 * Real.exp 1 * (r : ℝ) / ((m : ℝ) - 1)) ^ (m - 1) := by
  let k := m - 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; exact_mod_cast (by omega : 0 < m - 1)
  have hk_pow_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
  have hcast_k : (k : ℝ) = (m : ℝ) - 1 := by
    dsimp [k]; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [← hcast_k, div_pow, le_div_iff₀ hk_pow_pos]
  have hnat : 2 ^ (m - 2) * r.choose k ≤ 2 ^ k * r.choose k :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega))
  have hreal : ((2 ^ (m - 2) * r.choose k : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * ((r.choose k : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc
    ((2 ^ (m - 2) * r.choose k : ℕ) : ℝ) * (k : ℝ) ^ k
      ≤ ((2 : ℝ) ^ k * ((r.choose k : ℕ) : ℝ)) * (k : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hreal hk_pow_pos.le
    _ = (2 : ℝ) ^ k * (((r.choose k : ℕ) : ℝ) * (k : ℝ) ^ k) := by ring
    _ ≤ (2 : ℝ) ^ k * ((r : ℝ) * Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_left (choose_mul_pow_le_mul_exp_pow r k) (by positivity)
    _ = (2 * Real.exp 1 * (r : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring

/-- Convert `d * (d - 1)^(m - 2) ≤ conormalFlagBound r m` into `((m - 1) * (d - 1)) / (4 * e) ≤
r`. -/
theorem real_lb_of_conormalFlagBound_le {m d r : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (hcomb : d * (d - 1) ^ (m - 2) ≤ conormalFlagBound r m) :
    ((m - 1 : ℝ) * (d - 1 : ℝ)) / (4 * Real.exp 1) ≤ (r : ℝ) := by
  have hbound := conormalFlagBound_le_two_pow_mul_choose hr hm
  have hnat_bound : (d - 1) ^ (m - 1) ≤ 2 ^ (m - 1) * (2 * r - 1).choose (m - 1) := by
    have hd_le : d - 1 ≤ 2 * d := by omega
    have hm_sub : m - 1 = (m - 2) + 1 := by omega
    calc
      (d - 1) ^ (m - 1)
        = (d - 1) * (d - 1) ^ (m - 2) := by rw [hm_sub, pow_succ']
      _ ≤ (2 * d) * (d - 1) ^ (m - 2) := Nat.mul_le_mul_right _ hd_le
      _ = 2 * (d * (d - 1) ^ (m - 2)) := by ring
      _ ≤ 2 * (2 ^ (m - 2) * (2 * r - 1).choose (m - 1)) :=
          Nat.mul_le_mul_left 2 (le_trans hcomb hbound)
      _ = 2 ^ (m - 1) * (2 * r - 1).choose (m - 1) := by
          rw [hm_sub, pow_succ']; ring
  let k := m - 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hreal_comb : (((d - 1 : ℕ) : ℝ) ^ k) ≤
      (2 : ℝ) ^ k * (((2 * r - 1).choose k : ℕ) : ℝ) := by
    exact_mod_cast hnat_bound
  have hpow_ineq :
      (((m - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ k ≤ (4 * Real.exp 1 * (r : ℝ)) ^ k := by
    have h2r_le : ((2 * r - 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      have h : (2 * r - 1 : ℕ) ≤ 2 * r := by omega
      exact_mod_cast h
    have hch := choose_mul_pow_le_mul_exp_pow (2 * r - 1) k
    have hexp_pos : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc
      (((m - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ k
        = (((d - 1 : ℕ) : ℝ) ^ k) * ((k : ℝ) ^ k) := by dsimp [k]; rw [mul_pow]; ring
      _ ≤ ((2 : ℝ) ^ k * (((2 * r - 1).choose k : ℕ) : ℝ)) * ((k : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hreal_comb (by positivity)
      _ = (2 : ℝ) ^ k * ((((2 * r - 1).choose k : ℕ) : ℝ) * ((k : ℝ) ^ k)) := by ring
      _ ≤ (2 : ℝ) ^ k * (((2 * r - 1 : ℕ) : ℝ) * Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_left hch (by positivity)
      _ ≤ (2 : ℝ) ^ k * ((2 * (r : ℝ)) * Real.exp 1) ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2r_le hexp_pos) k
      _ = (4 * Real.exp 1 * (r : ℝ)) ^ k := by
          rw [← mul_pow]; congr 1; ring
  have hbase_le :
      ((m - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ 4 * Real.exp 1 * (r : ℝ) :=
    le_of_pow_le_pow_pos hk1
      (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) (Nat.cast_nonneg r))
      hpow_ineq
  have hcast_m : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hcast_d : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hcast_m, hcast_d] at hbase_le
  have h4e_pos : (0 : ℝ) < 4 * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
  exact (div_le_iff₀ h4e_pos).mpr (by simpa only [mul_comm (r : ℝ)] using hbase_le)

/-- Convert `d * (d - 1)^(m - 2) ≤ 2^(m - 2) * r.choose (m - 1)` into
`((m - 1) * (d - 1)) / (2 * e) ≤ r`. -/
theorem real_lb_of_symBound_le {m d r : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hcomb : d * (d - 1) ^ (m - 2) ≤ 2 ^ (m - 2) * r.choose (m - 1)) :
    ((m - 1 : ℝ) * (d - 1 : ℝ)) / (2 * Real.exp 1) ≤ (r : ℝ) := by
  have hnat_bound : (d - 1) ^ (m - 1) ≤ 2 ^ (m - 1) * r.choose (m - 1) := by
    have hd_le : d - 1 ≤ 2 * d := by omega
    have hm_sub : m - 1 = (m - 2) + 1 := by omega
    calc
      (d - 1) ^ (m - 1)
        = (d - 1) * (d - 1) ^ (m - 2) := by rw [hm_sub, pow_succ']
      _ ≤ (2 * d) * (d - 1) ^ (m - 2) := Nat.mul_le_mul_right _ hd_le
      _ = 2 * (d * (d - 1) ^ (m - 2)) := by ring
      _ ≤ 2 * (2 ^ (m - 2) * r.choose (m - 1)) := Nat.mul_le_mul_left 2 hcomb
      _ = 2 ^ (m - 1) * r.choose (m - 1) := by rw [hm_sub, pow_succ']; ring
  let k := m - 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hreal_comb : (((d - 1 : ℕ) : ℝ) ^ k) ≤ (2 : ℝ) ^ k * ((r.choose k : ℕ) : ℝ) := by
    exact_mod_cast hnat_bound
  have hpow_ineq :
      (((m - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ k ≤ (2 * Real.exp 1 * (r : ℝ)) ^ k := by
    have hch := choose_mul_pow_le_mul_exp_pow r k
    calc
      (((m - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ k
        = (((d - 1 : ℕ) : ℝ) ^ k) * ((k : ℝ) ^ k) := by dsimp [k]; rw [mul_pow]; ring
      _ ≤ ((2 : ℝ) ^ k * ((r.choose k : ℕ) : ℝ)) * ((k : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hreal_comb (by positivity)
      _ = (2 : ℝ) ^ k * (((r.choose k : ℕ) : ℝ) * ((k : ℝ) ^ k)) := by ring
      _ ≤ (2 : ℝ) ^ k * ((r : ℝ) * Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_left hch (by positivity)
      _ = (2 * Real.exp 1 * (r : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring
  have hbase_le :
      ((m - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ 2 * Real.exp 1 * (r : ℝ) :=
    le_of_pow_le_pow_pos hk1
      (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) (Nat.cast_nonneg r))
      hpow_ineq
  have hcast_m : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hcast_d : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hcast_m, hcast_d] at hbase_le
  have h2e_pos : (0 : ℝ) < 2 * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
  exact (div_le_iff₀ h2e_pos).mpr (by simpa only [mul_comm (r : ℝ)] using hbase_le)

/-! ## 3. Main Quadratic Lower Bounds Across All Models -/

/-- **Zariski-Closure General Nonsymmetric Border Lower Bound**:
For all `m ≥ 3` and `d ≥ 2`, every `r` with `powerSum K m d ∈ \overline{D_r}^{Zar}` satisfies
`((m - 1) * (d - 1)) / (4 * e) ≤ r`. -/
theorem zariski_border_det_powerSum_general_lb.{u}
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hzar : InZariskiClosureDetRep K (powerSum K m d) r) :
    ((m - 1 : ℝ) * (d - 1 : ℝ)) / (4 * Real.exp 1) ≤ (r : ℝ) := by
  obtain ⟨hr2, hcomb⟩ := inZariskiClosureDetRep_powerSum_combinatorial_lb hm hd hzar
  exact real_lb_of_conormalFlagBound_le hm hd (by omega) hcomb

/-- **Zariski-Closure General Symmetric Border Lower Bound**:
For all `m ≥ 3` and `d ≥ 2`, every `r` with `powerSum K m d ∈ \overline{D_r^{sym}}^{Zar}`
satisfies `((m - 1) * (d - 1)) / (2 * e) ≤ r`. -/
theorem zariski_border_symDet_powerSum_general_lb.{u}
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hzar : InZariskiClosureSymDetRep K (powerSum K m d) r) :
    ((m - 1 : ℝ) * (d - 1 : ℝ)) / (2 * Real.exp 1) ≤ (r : ℝ) := by
  obtain ⟨_, hcomb⟩ := inZariskiClosureSymDetRep_powerSum_combinatorial_lb hm hd hzar
  exact real_lb_of_symBound_le hm hd hcomb

/-- **Nonsymmetric Quadratic Border Determinantal Lower Bound in the Zariski-Closure Model**:
For every `n ≥ 3` and every algebraically closed field `K` of characteristic zero, if
`∑_{i=1}^n X_i^n ∈ \overline{D_r}^{Zar}`, then `(n - 1)^2 / (4 * e) ≤ r`. -/
theorem zariski_border_det_powerSum_quadratic_lb.{u}
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (hn : 3 ≤ n)
    (hzar : InZariskiClosureDetRep K (powerSum K n n) r) :
    (n - 1 : ℝ) ^ 2 / (4 * Real.exp 1) ≤ (r : ℝ) := by
  have h := zariski_border_det_powerSum_general_lb hn (by omega : 2 ≤ n) hzar
  rwa [← sq] at h

/-- **Nonsymmetric Quadratic Border Determinantal Lower Bound over `ℂ` in the Zariski-Closure
Model**. -/
theorem zariski_border_det_powerSum_quadratic_lb_complex {n r : ℕ}
    (hn : 3 ≤ n)
    (hzar : InZariskiClosureDetRep ℂ (powerSum ℂ n n) r) :
    (n - 1 : ℝ) ^ 2 / (4 * Real.exp 1) ≤ (r : ℝ) :=
  zariski_border_det_powerSum_quadratic_lb hn hzar

/-- **Symmetric Quadratic Border Determinantal Lower Bound in the Zariski-Closure Model**:
For every `n ≥ 3` and every algebraically closed field `K` of characteristic zero, if
`∑_{i=1}^n X_i^n ∈ \overline{D_r^{sym}}^{Zar}`, then `(n - 1)^2 / (2 * e) ≤ r`. -/
theorem zariski_border_symDet_powerSum_quadratic_lb.{u}
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (hn : 3 ≤ n)
    (hzar : InZariskiClosureSymDetRep K (powerSum K n n) r) :
    (n - 1 : ℝ) ^ 2 / (2 * Real.exp 1) ≤ (r : ℝ) := by
  have h := zariski_border_symDet_powerSum_general_lb hn (by omega : 2 ≤ n) hzar
  rwa [← sq] at h

/-- **Symmetric Quadratic Border Determinantal Lower Bound over `ℂ` in the Zariski-Closure
Model**. -/
theorem zariski_border_symDet_powerSum_quadratic_lb_complex {n r : ℕ}
    (hn : 3 ≤ n)
    (hzar : InZariskiClosureSymDetRep ℂ (powerSum ℂ n n) r) :
    (n - 1 : ℝ) ^ 2 / (2 * Real.exp 1) ≤ (r : ℝ) :=
  zariski_border_symDet_powerSum_quadratic_lb hn hzar

/-- **Euclidean-Closure Nonsymmetric Quadratic Lower Bound over `ℂ`**. -/
theorem euclidean_border_det_powerSum_quadratic_lb {n r : ℕ}
    (hn : 3 ≤ n)
    (heuc : InEuclideanClosureDetRep (powerSum ℂ n n) r) :
    (n - 1 : ℝ) ^ 2 / (4 * Real.exp 1) ≤ (r : ℝ) :=
  zariski_border_det_powerSum_quadratic_lb hn
    (inEuclideanClosureDetRep_imp_inZariskiClosureDetRep heuc)

/-- **Euclidean-Closure Symmetric Quadratic Lower Bound over `ℂ`**. -/
theorem euclidean_border_symDet_powerSum_quadratic_lb {n r : ℕ}
    (hn : 3 ≤ n)
    (heuc : InEuclideanClosureSymDetRep (powerSum ℂ n n) r) :
    (n - 1 : ℝ) ^ 2 / (2 * Real.exp 1) ≤ (r : ℝ) :=
  zariski_border_symDet_powerSum_quadratic_lb hn
    (inEuclideanClosureSymDetRep_imp_inZariskiClosureSymDetRep heuc)

/-- **Laurent-Series Nonsymmetric Quadratic Lower Bound**. -/
theorem laurent_border_det_powerSum_quadratic_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (hn : 3 ≤ n)
    (hborder : HasLaurentBorderDetRep K (powerSum K n n) r) :
    (n - 1 : ℝ) ^ 2 / (4 * Real.exp 1) ≤ (r : ℝ) := by
  obtain ⟨hr2, hcomb⟩ :=
    hasLaurentBorderDetRep_powerSum_combinatorial_lb hn (by omega : 2 ≤ n) hborder
  have h := real_lb_of_conormalFlagBound_le hn (by omega : 2 ≤ n) (by omega) hcomb
  rwa [← sq] at h

/-- **Laurent-Series Symmetric Quadratic Lower Bound**. -/
theorem laurent_border_symDet_powerSum_quadratic_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (hn : 3 ≤ n)
    (hborder : HasLaurentBorderSymDetRep K (powerSum K n n) r) :
    (n - 1 : ℝ) ^ 2 / (2 * Real.exp 1) ≤ (r : ℝ) := by
  obtain ⟨_, hcomb⟩ :=
    hasLaurentBorderSymDetRep_powerSum_combinatorial_lb hn (by omega : 2 ≤ n) hborder
  have h := real_lb_of_symBound_le hn (by omega : 2 ≤ n) hcomb
  rwa [← sq] at h

/-- **General Nonsymmetric Algebraic-Border Lower Bound for `powerSum`**. -/
theorem border_det_powerSum_general_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hborder : HasBorderDetRep K (powerSum K m d) r) :
    ((m - 1 : ℝ) * (d - 1 : ℝ)) / (4 * Real.exp 1) ≤ (r : ℝ) := by
  obtain ⟨hr2, hcomb⟩ := hasBorderDetRep_powerSum_combinatorial_lb hm hd hborder
  exact real_lb_of_conormalFlagBound_le hm hd (by omega) hcomb

/-- **General Symmetric Algebraic-Border Lower Bound for `powerSum`**. -/
theorem border_symDet_powerSum_general_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hborder : HasBorderSymDetRep K (powerSum K m d) r) :
    ((m - 1 : ℝ) * (d - 1 : ℝ)) / (2 * Real.exp 1) ≤ (r : ℝ) := by
  obtain ⟨_, hcomb⟩ := hasBorderSymDetRep_powerSum_combinatorial_lb hm hd hborder
  exact real_lb_of_symBound_le hm hd hcomb

/-- Complex specialization of `border_det_powerSum_general_lb`. -/
theorem border_det_powerSum_general_lb_complex {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hborder : HasBorderDetRep ℂ (powerSum ℂ m d) r) :
    ((m - 1 : ℝ) * (d - 1 : ℝ)) / (4 * Real.exp 1) ≤ (r : ℝ) :=
  border_det_powerSum_general_lb hm hd hborder

/-- Complex specialization of `border_symDet_powerSum_general_lb`. -/
theorem border_symDet_powerSum_general_lb_complex {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hborder : HasBorderSymDetRep ℂ (powerSum ℂ m d) r) :
    ((m - 1 : ℝ) * (d - 1 : ℝ)) / (2 * Real.exp 1) ≤ (r : ℝ) :=
  border_symDet_powerSum_general_lb hm hd hborder

/-- **Nonsymmetric Quadratic Border Determinantal Lower Bound
(`border_det_powerSum_quadratic_lb`)**:
For every `n ≥ 3` and every algebraically closed field `K` of characteristic zero, every size-`r`
algebraic border determinantal representation of `∑_{i=1}^n X_i^n` satisfies
`(n - 1)^2 / (4 * e) ≤ r`. -/
theorem border_det_powerSum_quadratic_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (hn : 3 ≤ n)
    (hborder : HasBorderDetRep K (powerSum K n n) r) :
    (n - 1 : ℝ) ^ 2 / (4 * Real.exp 1) ≤ (r : ℝ) := by
  have h := border_det_powerSum_general_lb hn (by omega : 2 ≤ n) hborder
  rwa [← sq] at h

/-- **Nonsymmetric Quadratic Border Determinantal Lower Bound over `ℂ`
(`border_det_powerSum_quadratic_lb_complex`)**. -/
theorem border_det_powerSum_quadratic_lb_complex {n r : ℕ}
    (hn : 3 ≤ n)
    (hborder : HasBorderDetRep ℂ (powerSum ℂ n n) r) :
    (n - 1 : ℝ) ^ 2 / (4 * Real.exp 1) ≤ (r : ℝ) :=
  border_det_powerSum_quadratic_lb hn hborder

/-- **Symmetric Quadratic Border Determinantal Lower Bound
(`border_symDet_powerSum_quadratic_lb`)**:
For every `n ≥ 3` and every algebraically closed field `K` of characteristic zero, every size-`r`
symmetric algebraic border determinantal representation of `∑_{i=1}^n X_i^n` satisfies
`(n - 1)^2 / (2 * e) ≤ r`. -/
theorem border_symDet_powerSum_quadratic_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (hn : 3 ≤ n)
    (hborder : HasBorderSymDetRep K (powerSum K n n) r) :
    (n - 1 : ℝ) ^ 2 / (2 * Real.exp 1) ≤ (r : ℝ) := by
  have h := border_symDet_powerSum_general_lb hn (by omega : 2 ≤ n) hborder
  rwa [← sq] at h

/-- **Symmetric Quadratic Border Determinantal Lower Bound over `ℂ`
(`border_symDet_powerSum_quadratic_lb_complex`)**. -/
theorem border_symDet_powerSum_quadratic_lb_complex {n r : ℕ}
    (hn : 3 ≤ n)
    (hborder : HasBorderSymDetRep ℂ (powerSum ℂ n n) r) :
    (n - 1 : ℝ) ^ 2 / (2 * Real.exp 1) ≤ (r : ℝ) :=
  border_symDet_powerSum_quadratic_lb hn hborder

/-- **Exact-Model Quadratic Lower Bound (`det_powerSum_quadratic_lb`)**. -/
theorem det_powerSum_quadratic_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (hn : 3 ≤ n)
    (hrep : HasDetRep K (powerSum K n n) r) :
    (n - 1 : ℝ) ^ 2 / (4 * Real.exp 1) ≤ (r : ℝ) :=
  border_det_powerSum_quadratic_lb hn (hasDetRep_imp_hasBorderDetRep hrep)

/-- Complex specialization of `det_powerSum_quadratic_lb`. -/
theorem det_powerSum_quadratic_lb_complex {n r : ℕ}
    (hn : 3 ≤ n)
    (hrep : HasDetRep ℂ (powerSum ℂ n n) r) :
    (n - 1 : ℝ) ^ 2 / (4 * Real.exp 1) ≤ (r : ℝ) :=
  det_powerSum_quadratic_lb hn hrep

/-- **Exact Symmetric Quadratic Lower Bound (`symDet_powerSum_quadratic_lb`)**. -/
theorem symDet_powerSum_quadratic_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (hn : 3 ≤ n)
    (hrep : HasSymDetRep K (powerSum K n n) r) :
    (n - 1 : ℝ) ^ 2 / (2 * Real.exp 1) ≤ (r : ℝ) :=
  border_symDet_powerSum_quadratic_lb hn (hasSymDetRep_imp_hasBorderSymDetRep hrep)

/-- Complex specialization of `symDet_powerSum_quadratic_lb`. -/
theorem symDet_powerSum_quadratic_lb_complex {n r : ℕ}
    (hn : 3 ≤ n)
    (hrep : HasSymDetRep ℂ (powerSum ℂ n n) r) :
    (n - 1 : ℝ) ^ 2 / (2 * Real.exp 1) ≤ (r : ℝ) :=
  symDet_powerSum_quadratic_lb hn hrep

/-! ## 4. `ℕ∞` Complexity Function Bounds and `Cslib` Bridge -/

/-- `ℕ∞` lower bound on Zariski-closure border determinantal complexity
. -/
theorem borderDetComplexity_powerSum_lb.{u}
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 3 ≤ n) :
    ((Nat.ceil ((n - 1 : ℝ) ^ 2 / (4 * Real.exp 1)) : ℕ) : ℕ∞) ≤
      borderDetComplexity (powerSum K n n) := by
  unfold borderDetComplexity
  refine le_iInf fun r ↦ le_iInf fun hr ↦ ?_
  have hreal := zariski_border_det_powerSum_quadratic_lb hn hr
  exact_mod_cast Nat.ceil_le.mpr hreal

/-- `ℕ∞` lower bound on symmetric Zariski-closure border determinantal complexity
. -/
theorem borderSymDetComplexity_powerSum_lb.{u}
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 3 ≤ n) :
    ((Nat.ceil ((n - 1 : ℝ) ^ 2 / (2 * Real.exp 1)) : ℕ) : ℕ∞) ≤
      borderSymDetComplexity (powerSum K n n) := by
  unfold borderSymDetComplexity
  refine le_iInf fun r ↦ le_iInf fun hr ↦ ?_
  have hreal := zariski_border_symDet_powerSum_quadratic_lb hn hr
  exact_mod_cast Nat.ceil_le.mpr hreal

/-- `ℕ∞` lower bound directly on `Cslib.Circuits.Arithmetic.determinantalComplexity`
. -/
theorem cslib_determinantalComplexity_powerSum_lb.{u}
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 3 ≤ n) :
    ((Nat.ceil ((n - 1 : ℝ) ^ 2 / (4 * Real.exp 1)) : ℕ) : ℕ∞) ≤
      Cslib.Circuits.Arithmetic.determinantalComplexity (powerSum K n n) :=
  le_trans (borderDetComplexity_powerSum_lb hn)
    (borderDetComplexity_le_determinantalComplexity (powerSum K n n))

/-- Matching `Θ(n^2)` sandwich for `powerSum ℂ n n` across Zariski border, Euclidean border,
exact (`Cslib.Circuits.Arithmetic.determinantalComplexity`), symmetric border, and exact symmetric
complexity. -/
theorem powerSum_complexity_sandwich {n : ℕ} (hn : 3 ≤ n) :
    ((Nat.ceil ((n - 1 : ℝ) ^ 2 / (4 * Real.exp 1)) : ℕ) : ℕ∞) ≤
        borderDetComplexity (powerSum ℂ n n) ∧
      borderDetComplexity (powerSum ℂ n n) ≤
        euclideanBorderDetComplexity (powerSum ℂ n n) ∧
      Cslib.Circuits.Arithmetic.determinantalComplexity (powerSum ℂ n n) ≤
        ((n * (n - 1) + 1 : ℕ) : ℕ∞) ∧
      ((Nat.ceil ((n - 1 : ℝ) ^ 2 / (2 * Real.exp 1)) : ℕ) : ℕ∞) ≤
        borderSymDetComplexity (powerSum ℂ n n) ∧
      borderSymDetComplexity (powerSum ℂ n n) ≤
        euclideanBorderSymDetComplexity (powerSum ℂ n n) ∧
      symDeterminantalComplexity (powerSum ℂ n n) ≤
        ((2 * n * (n - 1) + 1 : ℕ) : ℕ∞) := by
  refine ⟨borderDetComplexity_powerSum_lb hn,
    borderDetComplexity_le_euclideanBorderDetComplexity _,
    determinantalComplexity_powerSum_le ℂ (by omega),
    borderSymDetComplexity_powerSum_lb hn,
    borderSymDetComplexity_le_euclideanBorderSymDetComplexity _,
    ?_⟩
  unfold symDeterminantalComplexity
  exact iInf₂_le (2 * n * (n - 1) + 1) (hasSymDetRep_powerSum ℂ (by omega))

/-! ## 5. Non-Vacuity, Sharpness, and Positive-Characteristic Counterexample Witnesses -/

/-- **Concrete Non-Vacuity & Sharpness Sandwich Witnesses (`powerSum_complex_witnesses`)**:
1. For `X₀³ + X₁³ + X₂³` (`n = 3`), our explicit companion constructions yield
   `HasDetRep ℂ (powerSum ℂ 3 3) 7`, `HasBorderDetRep ℂ (powerSum ℂ 3 3) 7`,
   `InEuclideanClosureDetRep (powerSum ℂ 3 3) 7`, `InZariskiClosureDetRep ℂ (powerSum ℂ 3 3) 7`,
   `HasSymDetRep ℂ (powerSum ℂ 3 3) 13`, and `HasBorderSymDetRep ℂ (powerSum ℂ 3 3) 13`, while the
   Zariski-closure lower bounds certify `¬ InZariskiClosureDetRep ℂ (powerSum ℂ 3 3) 2` and
   `¬ InZariskiClosureSymDetRep ℂ (powerSum ℂ 3 3) 2` (and hence also for algebraic border).
2. At `n = 15`, `HasBorderDetRep ℂ (powerSum ℂ 15 15) 211` holds while
   `¬ InZariskiClosureDetRep ℂ (powerSum ℂ 15 15) 17` and
   `¬ InZariskiClosureSymDetRep ℂ (powerSum ℂ 15 15) 35`.
3. In characteristic `37`, `HasSymDetRep (ZMod 37) (powerSum (ZMod 37) 37 37) 37` holds while
   `¬ InZariskiClosureDetRep ℂ (powerSum ℂ 37 37) 37`, witnessing that the characteristic-zero
   hypothesis is essential for the quadratic lower bound. -/
theorem powerSum_complex_witnesses :
    HasDetRep ℂ (powerSum ℂ 3 3) 7 ∧
    HasBorderDetRep ℂ (powerSum ℂ 3 3) 7 ∧
    InEuclideanClosureDetRep (powerSum ℂ 3 3) 7 ∧
    InZariskiClosureDetRep ℂ (powerSum ℂ 3 3) 7 ∧
    HasSymDetRep ℂ (powerSum ℂ 3 3) 13 ∧
    HasBorderSymDetRep ℂ (powerSum ℂ 3 3) 13 ∧
    HasDetRep ℂ (powerSum ℂ 3 3) 13 ∧
    ¬ InZariskiClosureDetRep ℂ (powerSum ℂ 3 3) 2 ∧
    ¬ InZariskiClosureSymDetRep ℂ (powerSum ℂ 3 3) 2 ∧
    ¬ HasBorderDetRep ℂ (powerSum ℂ 3 3) 2 ∧
    ¬ HasBorderSymDetRep ℂ (powerSum ℂ 3 3) 2 ∧
    HasBorderDetRep ℂ (powerSum ℂ 15 15) 211 ∧
    ¬ InZariskiClosureDetRep ℂ (powerSum ℂ 15 15) 17 ∧
    ¬ InZariskiClosureSymDetRep ℂ (powerSum ℂ 15 15) 35 ∧
    ¬ HasBorderDetRep ℂ (powerSum ℂ 15 15) 17 ∧
    ¬ HasBorderSymDetRep ℂ (powerSum ℂ 15 15) 35 ∧
    HasSymDetRep (ZMod 37) (powerSum (ZMod 37) 37 37) 37 ∧
    ¬ InZariskiClosureDetRep ℂ (powerSum ℂ 37 37) 37 := by
  have hd3 : HasDetRep ℂ (powerSum ℂ 3 3) 7 := hasDetRep_powerSum ℂ (m := 3) (d := 3) (by omega)
  have hsd3 : HasSymDetRep ℂ (powerSum ℂ 3 3) 13 :=
    hasSymDetRep_powerSum ℂ (m := 3) (d := 3) (by omega)
  have hd15 : HasDetRep ℂ (powerSum ℂ 15 15) 211 :=
    hasDetRep_powerSum ℂ (m := 15) (d := 15) (by omega)
  have hexp_ub : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hnz3 : ¬ InZariskiClosureDetRep ℂ (powerSum ℂ 3 3) 2 := by
    intro hz2
    have ⟨_, hcomb⟩ := inZariskiClosureDetRep_powerSum_combinatorial_lb (m := 3) (d := 3) (r := 2)
      (by omega) (by omega) hz2
    have hsh : conormalFlagBound 2 3 = 3 := by decide
    rw [hsh] at hcomb
    norm_num at hcomb
  have hnsz3 : ¬ InZariskiClosureSymDetRep ℂ (powerSum ℂ 3 3) 2 := by
    intro hsz2
    have ⟨_, hcomb⟩ :=
      inZariskiClosureSymDetRep_powerSum_combinatorial_lb (m := 3) (d := 3) (r := 2)
        (by omega) (by omega) hsz2
    have hch : (2 : ℕ).choose 2 = 1 := by decide
    rw [hch] at hcomb
    norm_num at hcomb
  have hnz15 : ¬ InZariskiClosureDetRep ℂ (powerSum ℂ 15 15) 17 := by
    intro hz17
    have hlb := zariski_border_det_powerSum_quadratic_lb_complex (n := 15) (r := 17) (by omega) hz17
    have h4e_pos : (0 : ℝ) < 4 * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
    have hmul := (div_le_iff₀ h4e_pos).mp hlb
    norm_num at hmul
    linarith
  have hnsz15 : ¬ InZariskiClosureSymDetRep ℂ (powerSum ℂ 15 15) 35 := by
    intro hsz35
    have hlb :=
      zariski_border_symDet_powerSum_quadratic_lb_complex (n := 15) (r := 35) (by omega) hsz35
    have h2e_pos : (0 : ℝ) < 2 * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
    have hmul := (div_le_iff₀ h2e_pos).mp hlb
    norm_num at hmul
    linarith
  have hchar37 : HasSymDetRep (ZMod 37) (powerSum (ZMod 37) 37 37) 37 := by
    have : Fact (Nat.Prime 37) := ⟨by decide⟩
    simpa only [pow_one] using hasSymDetRep_powerSum_charP (ZMod 37) 37 1
  have hnz37 : ¬ InZariskiClosureDetRep ℂ (powerSum ℂ 37 37) 37 := by
    intro hz37
    have hlb := zariski_border_det_powerSum_quadratic_lb_complex (n := 37) (r := 37) (by omega) hz37
    have h4e_pos : (0 : ℝ) < 4 * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
    have hmul := (div_le_iff₀ h4e_pos).mp hlb
    norm_num at hmul
    linarith
  refine ⟨hd3, hasDetRep_imp_hasBorderDetRep hd3,
    hasBorderDetRep_imp_inEuclideanClosureDetRep (by omega) (hasDetRep_imp_hasBorderDetRep hd3),
    hasDetRep_imp_inZariskiClosureDetRep hd3, hsd3, hasSymDetRep_imp_hasBorderSymDetRep hsd3,
    hasSymDetRep_imp_hasDetRep hsd3, hnz3, hnsz3,
    fun hb2 ↦ hnz3 (hasBorderDetRep_imp_inZariskiClosureDetRep (by omega) hb2),
    fun hsb2 ↦ hnsz3 (hasBorderSymDetRep_imp_inZariskiClosureSymDetRep (by omega) hsb2),
    hasDetRep_imp_hasBorderDetRep hd15, hnz15, hnsz15,
    fun hb17 ↦ hnz15 (hasBorderDetRep_imp_inZariskiClosureDetRep (by omega) hb17),
    fun hsb35 ↦ hnsz15 (hasBorderSymDetRep_imp_inZariskiClosureSymDetRep (by omega) hsb35),
    hchar37, hnz37⟩

end CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal

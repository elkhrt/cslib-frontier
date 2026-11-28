module

public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Query Lower Bounds on Large Subsets of the Boolean Cube

This module establishes polynomial-method and Fourier-analytic quantum query lower bounds for
promise problems defined on dense subsets `S ⊆ {0, 1}^N`:

1. A Plancherel / Cauchy–Schwarz degree lower bound (`card_le_of_mem_lowDegree_large_subset`) for
   bounded real polynomials approximating a Boolean function on a large subset `S`.
2. An `Ω(N)` quantum query lower bound (`high_fourier_hard_on_large_subset`) for any Boolean
   function with top Fourier coefficient `|f̂([N])| ≥ √(1 / (2N))` on subsets of density at least
   `1 - 1 / N²` with error `≤ 1 / (2 N²)`.
3. Sharp `N / 2` quantum query lower bounds for `parity` on subsets of density `≥ 4 / 5` with error
   `≤ 1 / 3` (`parity_hard_on_large_subset`), and for odd/even `majority` and `strictMajority` on
   subsets of density `≥ 1 - 1 / (2 N²)` with error `≤ 1 / (2 N²)`
   (`majority_and_strict_hard_on_large_subset`).
4. Binomial majority polynomial amplification (`binMajPoly`) yielding `Ω(N / log N)` quantum query
   lower bounds at constant error `1 / 3` for even `majority` and `strictMajority` on subsets of
   density `≥ 1 - 2 / N²`.

## Main definitions

* `CslibFrontier.Quantum.QuantumQueryComputesOn`: bounded-error quantum query computation on a
  subset of the Boolean cube.
* `CslibFrontier.Quantum.strictMajority`: strict majority function on `N` bits.
* `CslibFrontier.Quantum.binMajPoly`: odd-degree binomial majority amplification polynomial.

## Main results

* `CslibFrontier.Quantum.card_le_of_mem_lowDegree_large_subset`
* `CslibFrontier.Quantum.high_fourier_hard_on_large_subset`
* `CslibFrontier.Quantum.parity_hard_on_large_subset`
* `CslibFrontier.Quantum.majority_and_strict_hard_on_large_subset`
* `CslibFrontier.Quantum.majority_hard_on_large_subset_one_third`
* `CslibFrontier.Quantum.strictMajority_hard_on_large_subset_one_third`
-/

public section

namespace CslibFrontier.Quantum

open Cslib Cslib.BitString Cslib.Quantum Filter Finset Real
open scoped BigOperators Nat Topology

/-- A `T`-query quantum algorithm computes `f : BooleanFunction N` on a subset `D ⊆ BitString N`
with worst-case error at most `ε`. -/
@[expose] def QuantumQueryComputesOn (N T : ℕ) (D : Set (BitString N))
    (f : BooleanFunction N) (ε : ℝ) : Prop :=
  ∃ (k : ℕ) (U : ℕ → State N (Fin k) →ₗᵢ[ℂ] State N (Fin k))
    (ψ₀ : State N (Fin k)) (S : Finset (Fin N × Bool × Fin k)),
    ‖ψ₀‖ = 1 ∧ ∀ x ∈ D, |measureProb (Cslib.Quantum.run U ψ₀ x T) S - bitVal ℝ (f x)| ≤ ε

/-- Strict majority on `N` bits: evaluates to `true` iff strictly more than `N / 2` bits are
`true`. -/
@[expose] def strictMajority (N : ℕ) : BooleanFunction N :=
  threshold N (N / 2 + 1)

private theorem majority_eq_strictMajority (m : ℕ) :
    majority (2 * m + 1) = strictMajority (2 * m + 1) := by
  funext x
  simp only [majority, strictMajority, threshold_apply, decide_eq_decide]
  omega

private theorem finset_sum_mul_sq_le {α : Type*} (s : Finset α) (u v : α → ℝ) :
    (∑ a ∈ s, u a * v a) ^ 2 ≤ (∑ a ∈ s, u a ^ 2) * (∑ a ∈ s, v a ^ 2) := by
  have hnonneg : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (u a * v b - u b * v a) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexpand : ∑ a ∈ s, ∑ b ∈ s, (u a * v b - u b * v a) ^ 2 =
      2 * ((∑ a ∈ s, u a ^ 2) * (∑ a ∈ s, v a ^ 2) - (∑ a ∈ s, u a * v a) ^ 2) := by
    have hpt (a b : α) :
        (u a * v b - u b * v a) ^ 2 =
          u a ^ 2 * v b ^ 2 + u b ^ 2 * v a ^ 2 - 2 * (u a * v a) * (u b * v b) := by ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

private theorem pi_lt_four_wallis : Real.pi < 4 := by
  have h := Real.Wallis.le_W 1
  have hW1 : Real.Wallis.W 1 = 4 / 3 := by simp [Real.Wallis.W]; norm_num
  rw [hW1] at h; norm_num at h; linarith

private theorem odd_majority_top_coeff_gt (m : ℕ) :
    2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)) <
      fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) univ ^ 2 := by
  have hcard : #(univ : Finset (Fin (2 * m + 1))) = 2 * m + 1 := by simp
  have htop : fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) univ ^ 2 =
      (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
    rw [fourierCoeff_signVal_majority_of_card_eq m m hcard]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, div_one]
    rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul, div_pow,
      pow_succ, ← pow_mul, mul_comm m 2, pow_mul]
  rw [htop]
  have hprod : (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 *
      ((2 * m + 1 : ℝ) * Real.Wallis.W m) = 1 := by
    rw [Real.Wallis.W_eq_factorial_ratio m]
    have hch : ((2 * m).choose m : ℝ) * (m ! : ℝ) * (m ! : ℝ) = ((2 * m)! : ℝ) := by
      exact_mod_cast (by simpa [show 2 * m - m = m by omega] using
        Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m))
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    have h4' : (2 : ℝ) ^ (4 * m) = ((2 : ℝ) ^ (2 * m)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rw [h4, h4']
    have hfac1 : ((m ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac2 : (((2 * m)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
    have h2m : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    calc ((2 * m).choose m : ℝ) ^ 2 * ((m ! : ℝ) ^ 4)
        = (((2 * m).choose m : ℝ) * (m ! : ℝ) * (m ! : ℝ)) ^ 2 := by ring
      _ = ((2 * m)! : ℝ) ^ 2 := by rw [hch]
  have hW_lt : Real.Wallis.W m < Real.pi / 2 := by
    have hmono : StrictMono Real.Wallis.W := strictMono_nat_of_lt_succ fun k => by
      rw [Real.Wallis.W_succ k]
      have hW : 0 < Real.Wallis.W k := Real.Wallis.W_pos k
      have h1 : (0 : ℝ) < (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) := by positivity
      have hgt : 1 < (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) *
          ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) := by
        rw [div_mul_div_comm, one_lt_div h1]; nlinarith
      nlinarith
    have hle : Real.Wallis.W (m + 1) ≤ Real.pi / 2 :=
      ge_of_tendsto Real.Wallis.tendsto_W_nhds_pi_div_two
        (eventually_atTop.mpr ⟨m + 1, fun k hk => hmono.monotone hk⟩)
    exact lt_of_lt_of_le (hmono (Nat.lt_succ_self m)) hle
  have hpi : 0 < Real.pi := Real.pi_pos
  have hW : 0 < Real.Wallis.W m := Real.Wallis.W_pos m
  have hN : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hden : (0 : ℝ) < (2 * (m : ℝ) + 1) * Real.Wallis.W m := by positivity
  have hlt : (2 * (m : ℝ) + 1) * Real.Wallis.W m < Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2 := by
    push_cast; nlinarith
  have hinv : 2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)) <
      ((2 * (m : ℝ) + 1) * Real.Wallis.W m)⁻¹ := by
    rw [show 2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)) =
        (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)⁻¹ by field_simp]
    exact inv_strictAnti₀ hden hlt
  rw [eq_inv_of_mul_eq_one_left hprod]
  exact hinv

/-- Master Fourier degree lower bound on large subsets: if a degree-`D` real polynomial `p` takes
values in `[0, 1]` on `{0, 1} ^ N` and approximates `f` within `ε` on `S` with correlation margin
squared exceeding `1 - f̂([N]) ^ 2`, then `N ≤ D`. -/
theorem card_le_of_mem_lowDegree_large_subset {N D : ℕ} {f : BooleanFunction N}
    {S : Finset (BitString N)} {p : BitString N → ℝ} {ε : ℝ}
    (hp_deg : p ∈ lowDegree ℝ (Fin N) D)
    (hp_range : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hp_acc : ∀ x ∈ S, |p x - bitVal ℝ (f x)| ≤ ε)
    (hpos : 0 ≤ (1 - 2 * ε) * (S.card : ℝ) / (2 : ℝ) ^ N -
      ((2 : ℝ) ^ N - (S.card : ℝ)) / (2 : ℝ) ^ N)
    (hgap : 1 - fourierCoeff (fun x => signVal (f x)) univ ^ 2 <
      ((1 - 2 * ε) * (S.card : ℝ) / (2 : ℝ) ^ N -
        ((2 : ℝ) ^ N - (S.card : ℝ)) / (2 : ℝ) ^ N) ^ 2) :
    N ≤ D := by
  by_contra hlt
  have hDN : D < N := Nat.lt_of_not_ge hlt
  let Q : BitString N → ℝ := fun x => 1 - 2 * p x
  have hQ_deg : Q ∈ lowDegree ℝ (Fin N) D := by
    have hQeq : Q = 1 - (2 : ℝ) • p := funext fun _ => rfl
    rw [hQeq]
    exact one_sub_mem_lowDegree (Submodule.smul_mem _ (2 : ℝ) hp_deg)
  have hQ_abs (x : BitString N) : |Q x| ≤ 1 := by
    have ⟨h0, h1⟩ := hp_range x
    rw [abs_le]; constructor <;> dsimp only [Q] <;> linarith
  have hQ_top : fourierCoeff Q univ = 0 :=
    fourierCoeff_eq_zero_of_mem_lowDegree hQ_deg (by simpa using hDN)
  have hupper : (𝔼 x : BitString N, Q x * signVal (f x)) ^ 2 ≤
      1 - fourierCoeff (fun x => signVal (f x)) univ ^ 2 := by
    rw [expect_mul_eq_sum_fourierCoeff_mul]
    have hsplit : ∑ B : Finset (Fin N),
        fourierCoeff Q B * fourierCoeff (fun x => signVal (f x)) B =
        ∑ B ∈ univ.erase univ,
          fourierCoeff Q B * fourierCoeff (fun x => signVal (f x)) B := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ univ), hQ_top, zero_mul, zero_add]
    rw [hsplit]
    have hcs := finset_sum_mul_sq_le (univ.erase (univ : Finset (Fin N)))
      (fourierCoeff Q) (fourierCoeff fun x => signVal (f x))
    have hQ_parseval : ∑ B ∈ univ.erase (univ : Finset (Fin N)), fourierCoeff Q B ^ 2 ≤ 1 :=
      sum_fourierCoeff_sq_le_one_of_abs_le_one hQ_abs _
    have hf_parseval : ∑ B ∈ univ.erase (univ : Finset (Fin N)),
        fourierCoeff (fun x => signVal (f x)) B ^ 2 =
        1 - fourierCoeff (fun x => signVal (f x)) univ ^ 2 := by
      have htot := sum_fourierCoeff_sq_signVal f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (univ : Finset (Fin N)))] at htot
      linarith
    have hf_nonneg : 0 ≤ 1 - fourierCoeff (fun x => signVal (f x)) univ ^ 2 := by
      rw [← hf_parseval]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ B ∈ univ.erase univ,
            fourierCoeff Q B * fourierCoeff (fun x => signVal (f x)) B) ^ 2
        ≤ (∑ B ∈ univ.erase univ, fourierCoeff Q B ^ 2) *
          (∑ B ∈ univ.erase univ, fourierCoeff (fun x => signVal (f x)) B ^ 2) := hcs
      _ ≤ 1 * (1 - fourierCoeff (fun x => signVal (f x)) univ ^ 2) := by
          rw [hf_parseval]; exact mul_le_mul_of_nonneg_right hQ_parseval hf_nonneg
      _ = 1 - fourierCoeff (fun x => signVal (f x)) univ ^ 2 := one_mul _
  have hgood (x : BitString N) (hx : x ∈ S) : 1 - 2 * ε ≤ Q x * signVal (f x) := by
    have hacc := abs_le.mp (hp_acc x hx)
    cases hfx : f x <;> simp only [hfx, bitVal_false, bitVal_true, signVal_false, signVal_true,
      Q] at hacc ⊢ <;> linarith
  have hbad (x : BitString N) : -1 ≤ Q x * signVal (f x) := by
    have h1 : |Q x * signVal (f x)| ≤ 1 := by
      rw [abs_mul, abs_signVal, mul_one]; exact hQ_abs x
    exact (abs_le.mp h1).1
  have hlower : (1 - 2 * ε) * (S.card : ℝ) / (2 : ℝ) ^ N -
      ((2 : ℝ) ^ N - (S.card : ℝ)) / (2 : ℝ) ^ N ≤
      𝔼 x : BitString N, Q x * signVal (f x) := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (BitString N) : ℝ) = (2 : ℝ) ^ N := by simp [BitString]
    rw [hcard, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hS : (1 - 2 * ε) * (S.card : ℝ) ≤ ∑ x ∈ S, Q x * signVal (f x) := by
      calc (1 - 2 * ε) * (S.card : ℝ) = ∑ _x ∈ S, (1 - 2 * ε) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ S, Q x * signVal (f x) := Finset.sum_le_sum fun x hx => hgood x hx
    have hScard : ((univ \ S).card : ℝ) = (2 : ℝ) ^ N - (S.card : ℝ) := by
      have hsub : (univ \ S).card = (univ : Finset (BitString N)).card - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ]
      have huniv : (univ : Finset (BitString N)).card = 2 ^ N := by simp [BitString]
      have hle : S.card ≤ 2 ^ N := huniv ▸ Finset.card_le_univ S
      rw [hsub, huniv, Nat.cast_sub hle]; simp
    have hcompl : -((2 : ℝ) ^ N - (S.card : ℝ)) ≤ ∑ x ∈ univ \ S, Q x * signVal (f x) := by
      calc -((2 : ℝ) ^ N - (S.card : ℝ)) = ∑ _x ∈ univ \ S, (-1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hScard]; ring
        _ ≤ ∑ x ∈ univ \ S, Q x * signVal (f x) := Finset.sum_le_sum fun x _ => hbad x
    linarith
  have hlower_sq : ((1 - 2 * ε) * (S.card : ℝ) / (2 : ℝ) ^ N -
      ((2 : ℝ) ^ N - (S.card : ℝ)) / (2 : ℝ) ^ N) ^ 2 ≤
      (𝔼 x : BitString N, Q x * signVal (f x)) ^ 2 := by nlinarith
  linarith

/-- Any `QuantumQueryComputesOn N T D f ε` algorithm yields a `[0, 1]`-valued polynomial of degree
at most `2 * T` approximating `f` within `ε` on `D`. -/
theorem exists_lowDegree_of_quantumQueryComputesOn {N T : ℕ} {D : Set (BitString N)}
    {f : BooleanFunction N} {ε : ℝ} (h : QuantumQueryComputesOn N T D f ε) :
    ∃ p : BitString N → ℝ, p ∈ lowDegree ℝ (Fin N) (2 * T) ∧
      (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ x ∈ D, |p x - bitVal ℝ (f x)| ≤ ε := by
  obtain ⟨k, U, ψ₀, Out, hψ₀, hcomp⟩ := h
  refine ⟨fun x => measureProb (Cslib.Quantum.run U ψ₀ x T) Out,
    measureProb_run_mem_lowDegree U ψ₀ T Out, fun x => ⟨measureProb_nonneg _ _, ?_⟩, hcomp⟩
  have hle := measureProb_le_measureProb_univ (Cslib.Quantum.run U ψ₀ x T) Out
  rw [measureProb_univ, Cslib.Quantum.norm_run, hψ₀, one_pow] at hle
  exact hle

/-- Parameterized degree lower bound for functions with top Fourier coefficient squared at least
`1 / (2 * N)` approximated within `1 / (2 * N ^ 2)` on a subset of density `≥ 1 - c / N ^ 2`. -/
theorem card_le_of_mem_lowDegree_high_fourier_param {N D : ℕ} {f : BooleanFunction N}
    {S : Finset (BitString N)} {p : BitString N → ℝ} {c ε : ℝ}
    (hc : 0 ≤ c) (hN : 8 * c + 4 ≤ (N : ℝ))
    (hS : (2 : ℝ) ^ N * (1 - c / (N : ℝ) ^ 2) ≤ (S.card : ℝ))
    (hfourier : 1 / (2 * (N : ℝ)) ≤ fourierCoeff (fun x => signVal (f x)) univ ^ 2)
    (hε : ε ≤ 1 / (2 * (N : ℝ) ^ 2))
    (hp_deg : p ∈ lowDegree ℝ (Fin N) D)
    (hp_range : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hp_acc : ∀ x ∈ S, |p x - bitVal ℝ (f x)| ≤ ε) :
    N ≤ D := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have h2Npos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hfrac : 1 - c / (N : ℝ) ^ 2 ≤ (S.card : ℝ) / (2 : ℝ) ^ N := by
    rw [le_div_iff₀ h2Npos]; linarith
  have hmargin : 1 - (2 * c + 1) / (N : ℝ) ^ 2 ≤
      (1 - 2 * ε) * (S.card : ℝ) / (2 : ℝ) ^ N -
        ((2 : ℝ) ^ N - (S.card : ℝ)) / (2 : ℝ) ^ N := by
    have h1 : 1 - 1 / (N : ℝ) ^ 2 ≤ 1 - 2 * ε := by
      have h2ε : 2 * ε ≤ 2 * (1 / (2 * (N : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hε (by norm_num : (0 : ℝ) ≤ 2)
      have hsimp : 2 * (1 / (2 * (N : ℝ) ^ 2)) = 1 / (N : ℝ) ^ 2 := by field_simp
      linarith
    have hfrac_nonneg : 0 ≤ 1 - c / (N : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_one hN2pos]; nlinarith
    have hrew : (1 - 2 * ε) * (S.card : ℝ) / (2 : ℝ) ^ N -
        ((2 : ℝ) ^ N - (S.card : ℝ)) / (2 : ℝ) ^ N =
        (1 - 2 * ε) * ((S.card : ℝ) / (2 : ℝ) ^ N) - (1 - (S.card : ℝ) / (2 : ℝ) ^ N) := by
      field_simp
    rw [hrew]
    have hprod : (1 - 1 / (N : ℝ) ^ 2) * (1 - c / (N : ℝ) ^ 2) ≤
        (1 - 2 * ε) * ((S.card : ℝ) / (2 : ℝ) ^ N) :=
      mul_le_mul h1 hfrac hfrac_nonneg
        (by have : 1 / (N : ℝ) ^ 2 ≤ 1 := by rw [div_le_one hN2pos]; nlinarith
            linarith)
    have hprod_expand : 1 - (c + 1) / (N : ℝ) ^ 2 ≤
        (1 - 1 / (N : ℝ) ^ 2) * (1 - c / (N : ℝ) ^ 2) := by
      have hterm : 0 ≤ (1 / (N : ℝ) ^ 2) * (c / (N : ℝ) ^ 2) := by positivity
      have heq : (1 - 1 / (N : ℝ) ^ 2) * (1 - c / (N : ℝ) ^ 2) =
          1 - (c + 1) / (N : ℝ) ^ 2 + (1 / (N : ℝ) ^ 2) * (c / (N : ℝ) ^ 2) := by
        field_simp; ring
      linarith
    have hsub : 1 - (S.card : ℝ) / (2 : ℝ) ^ N ≤ c / (N : ℝ) ^ 2 := by linarith
    have heq2 : 1 - (2 * c + 1) / (N : ℝ) ^ 2 = 1 - (c + 1) / (N : ℝ) ^ 2 - c / (N : ℝ) ^ 2 := by
      field_simp; ring
    linarith
  have hmargin_nonneg : 0 ≤ 1 - (2 * c + 1) / (N : ℝ) ^ 2 := by
    rw [sub_nonneg, div_le_one hN2pos]; nlinarith
  have hsq_strict : 1 - (4 * c + 2) / (N : ℝ) ^ 2 < (1 - (2 * c + 1) / (N : ℝ) ^ 2) ^ 2 := by
    have hpos_sq : 0 < ((2 * c + 1) / (N : ℝ) ^ 2) ^ 2 := by positivity
    have heq : (1 - (2 * c + 1) / (N : ℝ) ^ 2) ^ 2 =
        1 - (4 * c + 2) / (N : ℝ) ^ 2 + ((2 * c + 1) / (N : ℝ) ^ 2) ^ 2 := by
      field_simp; ring
    linarith
  have hcomp_bound : (4 * c + 2) / (N : ℝ) ^ 2 ≤ 1 / (2 * (N : ℝ)) := by
    rw [div_le_div_iff₀ hN2pos (by positivity)]; nlinarith
  refine card_le_of_mem_lowDegree_large_subset hp_deg hp_range hp_acc (by linarith) ?_
  have hsq_mono : (1 - (2 * c + 1) / (N : ℝ) ^ 2) ^ 2 ≤
      ((1 - 2 * ε) * (S.card : ℝ) / (2 : ℝ) ^ N -
        ((2 : ℝ) ^ N - (S.card : ℝ)) / (2 : ℝ) ^ N) ^ 2 := by nlinarith
  linarith

/-- Quantum query lower bound on large subsets for functions with top Fourier coefficient
`|f̂([N])| ≥ √(1 / (2 * N))`. -/
theorem high_fourier_hard_on_large_subset {N T : ℕ} (hN : 12 ≤ N)
    {S : Finset (BitString N)} {f : BooleanFunction N} {ε : ℝ}
    (hS : (2 : ℝ) ^ N * (1 - 1 / (N : ℝ) ^ 2) ≤ (S.card : ℝ))
    (hfourier : Real.sqrt (1 / (2 * (N : ℝ))) ≤ |fourierCoeff (fun x => signVal (f x)) univ|)
    (hε : ε ≤ 1 / (2 * (N : ℝ) ^ 2))
    (halg : QuantumQueryComputesOn N T (S : Set (BitString N)) f ε) :
    N ≤ 2 * T := by
  obtain ⟨p, hp_deg, hp_range, hp_acc⟩ := exists_lowDegree_of_quantumQueryComputesOn halg
  have hsq : 1 / (2 * (N : ℝ)) ≤ fourierCoeff (fun x => signVal (f x)) univ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfourier 2
    rw [Real.sq_sqrt (by positivity), sq_abs] at h1
    exact h1
  exact card_le_of_mem_lowDegree_high_fourier_param (c := 1) (by norm_num)
    (by norm_num; exact_mod_cast hN) hS hsq hε hp_deg hp_range (fun x hx => hp_acc x hx)

/-- Quantum query lower bound `N ≤ 2 * T` for computing `parity N` with error `≤ 1 / 3` on any
subset `S ⊆ {0, 1} ^ N` of density at least `4 / 5`. -/
theorem parity_hard_on_large_subset {N T : ℕ} {S : Finset (BitString N)}
    (hS : (4 / 5 : ℝ) * (2 : ℝ) ^ N ≤ (S.card : ℝ))
    (halg : QuantumQueryComputesOn N T (S : Set (BitString N)) (parity N) (1 / 3)) :
    N ≤ 2 * T := by
  obtain ⟨p, hp_deg, hp_range, hp_acc⟩ := exists_lowDegree_of_quantumQueryComputesOn halg
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hfrac : (4 / 5 : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ N := by rw [le_div_iff₀ h2N]; linarith
  have hmargin : (1 / 15 : ℝ) ≤
      (1 - 2 * (1 / 3 : ℝ)) * (S.card : ℝ) / (2 : ℝ) ^ N -
        ((2 : ℝ) ^ N - (S.card : ℝ)) / (2 : ℝ) ^ N := by
    have hrew : (1 - 2 * (1 / 3 : ℝ)) * (S.card : ℝ) / (2 : ℝ) ^ N -
        ((2 : ℝ) ^ N - (S.card : ℝ)) / (2 : ℝ) ^ N =
        (4 / 3 : ℝ) * ((S.card : ℝ) / (2 : ℝ) ^ N) - 1 := by field_simp; ring
    rw [hrew]; linarith
  have htop : fourierCoeff (fun x => signVal (parity N x)) univ = 1 := by
    have heq : (fun x : BitString N => signVal (parity N x)) = chi ℝ univ :=
      funext fun x => by rw [chi_eq_signVal_parityOn]; rfl
    rw [heq, fourierCoeff_chi]; simp
  refine card_le_of_mem_lowDegree_large_subset hp_deg hp_range (fun x hx => hp_acc x hx)
    (by linarith) ?_
  rw [htop]; norm_num; nlinarith

private theorem odd_majority_degree_bound_param {m D : ℕ} {S : Finset (BitString (2 * m + 1))}
    {p : BitString (2 * m + 1) → ℝ} {c ε : ℝ}
    (hc : 0 ≤ c) (hm : 8 * c + 4 ≤ ((2 * m + 1 : ℕ) : ℝ))
    (hS : (2 : ℝ) ^ (2 * m + 1) * (1 - c / ((2 * m + 1 : ℕ) : ℝ) ^ 2) ≤ (S.card : ℝ))
    (hε : ε ≤ 1 / (2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2))
    (hp_deg : p ∈ lowDegree ℝ (Fin (2 * m + 1)) D)
    (hp_range : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hp_acc : ∀ x ∈ S, |p x - bitVal ℝ (majority (2 * m + 1) x)| ≤ ε) :
    2 * m + 1 ≤ D := by
  have hpi4 : Real.pi < 4 := pi_lt_four_wallis
  have htop := odd_majority_top_coeff_gt m
  have hNpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hbound : 1 / (2 * ((2 * m + 1 : ℕ) : ℝ)) ≤
      fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) univ ^ 2 := by
    have hcmp : 1 / (2 * ((2 * m + 1 : ℕ) : ℝ)) ≤ 2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (mul_pos Real.pi_pos hNpos)]; nlinarith
    linarith
  exact card_le_of_mem_lowDegree_high_fourier_param hc hm hS hbound hε hp_deg hp_range hp_acc

private theorem comp_snoc_mem_lowDegree {N D : ℕ} {p : BitString (N + 1) → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin (N + 1)) D) (b : Bool) :
    (fun y : BitString N => p (Fin.snoc y b)) ∈ lowDegree ℝ (Fin N) D := by
  induction hp using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    by_cases hlast : Fin.last N ∈ S
    · cases b
      · have hzero : (fun y : BitString N => monomial ℝ S (Fin.snoc y false)) = 0 := by
          funext y; rw [monomial_apply]; simp only [Pi.zero_apply, ite_eq_right_iff]
          intro hall; have := hall (Fin.last N) hlast; simp [Fin.snoc_last] at this
        rw [hzero]; exact Submodule.zero_mem _
      · let S' : Finset (Fin N) := Finset.univ.filter fun i => i.castSucc ∈ S
        have heq : (fun y : BitString N => monomial ℝ S (Fin.snoc y true)) = monomial ℝ S' := by
          funext y; rw [monomial_apply, monomial_apply]
          have hiff : (∀ j ∈ S, Fin.snoc (α := fun _ => Bool) y true j = true) ↔
              ∀ i ∈ S', y i = true := by
            constructor
            · intro h i hi
              simpa [Fin.snoc_castSucc] using h i.castSucc (Finset.mem_filter.mp hi).2
            · intro h j hj
              refine Fin.lastCases (by simp [Fin.snoc_last]) (fun i hi => ?_) j hj
              simpa [Fin.snoc_castSucc] using h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          by_cases h : ∀ i ∈ S', y i = true
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
        have hcard : #S' ≤ D := by
          have hinj : S'.image Fin.castSucc ⊆ S := by
            intro j hj; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            exact (Finset.mem_filter.mp hi).2
          have := Finset.card_le_card hinj
          rw [Finset.card_image_of_injective _ (Fin.castSucc_injective N)] at this
          exact this.trans hS
        rw [heq]; exact monomial_mem_lowDegree hcard
    · let S' : Finset (Fin N) := Finset.univ.filter fun i => i.castSucc ∈ S
      have heq : (fun y : BitString N => monomial ℝ S (Fin.snoc y b)) = monomial ℝ S' := by
        funext y; rw [monomial_apply, monomial_apply]
        have hiff : (∀ j ∈ S, Fin.snoc (α := fun _ => Bool) y b j = true) ↔
            ∀ i ∈ S', y i = true := by
          constructor
          · intro h i hi
            simpa [Fin.snoc_castSucc] using h i.castSucc (Finset.mem_filter.mp hi).2
          · intro h j hj
            refine Fin.lastCases (fun h => absurd h hlast) (fun i hi => ?_) j hj
            simpa [Fin.snoc_castSucc] using h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        by_cases h : ∀ i ∈ S', y i = true
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      have hcard : #S' ≤ D := by
        have hinj : S'.image Fin.castSucc ⊆ S := by
          intro j hj; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          exact (Finset.mem_filter.mp hi).2
        have := Finset.card_le_card hinj
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective N)] at this
        exact this.trans hS
      rw [heq]; exact monomial_mem_lowDegree hcard
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ihg ihh => exact Submodule.add_mem _ ihg ihh
  | smul c _ _ ihg => exact Submodule.smul_mem _ c ihg

private theorem weight_snoc {N : ℕ} (y : BitString N) (b : Bool) :
    weight (Fin.snoc (α := fun _ => Bool) y b) = weight y + b.toNat := by
  have hpart : (univ : Finset (Fin (N + 1))).filter
        (fun i => Fin.snoc (α := fun _ => Bool) y b i = true) =
      ((univ : Finset (Fin N)).filter (fun i => y i = true)).map Fin.castSuccEmb ∪
        if b = true then {Fin.last N} else ∅ := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> cases b <;>
      simp [Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last]
  have hdisj : Disjoint
      (((univ : Finset (Fin N)).filter (fun i => y i = true)).map Fin.castSuccEmb)
      (if b = true then {Fin.last N} else ∅) := by
    cases b <;> simp [Fin.castSucc_ne_last]
  rw [weight, hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  cases b <;> simp [weight]

private theorem card_filter_snoc_ge {N : ℕ} (B : Finset (BitString (N + 1))) (b : Bool) :
    (B.card : ℝ) - (2 : ℝ) ^ N ≤
      (((univ : Finset (BitString N)).filter
        fun y => Fin.snoc (α := fun _ => Bool) y b ∈ B).card : ℝ) := by
  let B_eq : Finset (BitString (N + 1)) := B.filter fun x => x (Fin.last N) = b
  let B_ne : Finset (BitString (N + 1)) := B.filter fun x => ¬ (x (Fin.last N) = b)
  have hsplit : B.card = B_eq.card + B_ne.card := by
    simpa [B_eq, B_ne] using (Finset.card_filter_add_card_filter_not
      (s := B) (p := fun x => x (Fin.last N) = b)).symm
  have hsnoc_inj :
      Function.Injective (fun y : BitString N => Fin.snoc (α := fun _ => Bool) y b) := by
    intro y₁ y₂ h; funext i; simpa [Fin.snoc_castSucc] using congrFun h i.castSucc
  have hB_eq : B_eq.card =
      ((univ : Finset (BitString N)).filter
        fun y => Fin.snoc (α := fun _ => Bool) y b ∈ B).card := by
    have himg : B_eq = ((univ : Finset (BitString N)).filter
        fun y => Fin.snoc (α := fun _ => Bool) y b ∈ B).image
        (fun y => Fin.snoc (α := fun _ => Bool) y b) := by
      ext x
      simp only [B_eq, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxB, hxlast⟩
        refine ⟨Fin.init x, ?_, ?_⟩
        · have : Fin.snoc (α := fun _ => Bool) (Fin.init x) b = x := by
            rw [← hxlast]; exact Fin.snoc_init_self x
          rwa [this]
        · rw [← hxlast]; exact Fin.snoc_init_self x
      · rintro ⟨y, hyB, rfl⟩; exact ⟨hyB, by simp [Fin.snoc_last]⟩
    rw [himg, Finset.card_image_of_injective _ hsnoc_inj]
  have hB_ne : B_ne.card ≤ 2 ^ N := by
    have hinj : B_ne.card ≤ ((univ : Finset (BitString N)).image
        (fun y => Fin.snoc (α := fun _ => Bool) y (!b))).card := by
      refine Finset.card_le_card fun x hx => ?_
      have hxlast : x (Fin.last N) = !b := by
        have hne := (Finset.mem_filter.mp hx).2
        cases h1 : x (Fin.last N) <;> cases b <;> simp_all
      exact Finset.mem_image.mpr ⟨Fin.init x, Finset.mem_univ _, by
        rw [← hxlast]; exact Fin.snoc_init_self x⟩
    have hcard_img : ((univ : Finset (BitString N)).image
        (fun y => Fin.snoc (α := fun _ => Bool) y (!b))).card = 2 ^ N := by
      rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => by
        funext i; simpa [Fin.snoc_castSucc] using congrFun h i.castSucc)]
      simp [BitString]
    omega
  have hnat : B.card ≤ ((univ : Finset (BitString N)).filter
      fun y => Fin.snoc (α := fun _ => Bool) y b ∈ B).card + 2 ^ N := by omega
  have hcast : (B.card : ℝ) ≤
      (((univ : Finset (BitString N)).filter
        fun y => Fin.snoc (α := fun _ => Bool) y b ∈ B).card : ℝ) + (2 : ℝ) ^ N := by
    exact_mod_cast hnat
  linarith

private theorem even_majority_degree_bound_param {m D : ℕ} {B : Finset (BitString (2 * m + 2))}
    {p : BitString (2 * m + 2) → ℝ} {c ε : ℝ}
    (hc : 0 ≤ c) (hm : 16 * c + 4 ≤ ((2 * m + 1 : ℕ) : ℝ))
    (hB : (2 : ℝ) ^ (2 * m + 2) * (1 - c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) ≤ (B.card : ℝ))
    (hε : ε ≤ 1 / (2 * ((2 * m + 2 : ℕ) : ℝ) ^ 2))
    (hp_deg : p ∈ lowDegree ℝ (Fin (2 * m + 2)) D)
    (hp_range : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hp_acc : ∀ x ∈ B, |p x - bitVal ℝ (majority (2 * m + 2) x)| ≤ ε) :
    2 * m + 1 ≤ D := by
  let S' : Finset (BitString (2 * m + 1)) := univ.filter fun y => Fin.snoc y false ∈ B
  have hS' : (2 : ℝ) ^ (2 * m + 1) * (1 - (2 * c) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) ≤ (S'.card : ℝ) := by
    have hslice := card_filter_snoc_ge B false
    have hpow : (2 : ℝ) ^ (2 * m + 2) = 2 * (2 : ℝ) ^ (2 * m + 1) := by rw [pow_succ']
    have hinv : c / ((2 * m + 2 : ℕ) : ℝ) ^ 2 ≤ c / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_left hc (by positivity) ?_
      have : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      nlinarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 1) := by positivity
    have hstep1 : (2 : ℝ) ^ (2 * m + 1) * (1 - 2 * c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) ≤
        (B.card : ℝ) - (2 : ℝ) ^ (2 * m + 1) := by
      rw [hpow] at hB
      have halg : 2 * (2 : ℝ) ^ (2 * m + 1) * (1 - c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) -
          (2 : ℝ) ^ (2 * m + 1) =
          (2 : ℝ) ^ (2 * m + 1) * (1 - 2 * c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by ring
      linarith
    have hstep2 : (2 : ℝ) ^ (2 * m + 1) * (1 - (2 * c) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (2 * m + 1) * (1 - 2 * c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ h2pos.le
      have : 2 * (c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) ≤ 2 * (c / ((2 * m + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)
      linarith [mul_div_assoc (2 : ℝ) c (((2 * m + 2 : ℕ) : ℝ) ^ 2),
        mul_div_assoc (2 : ℝ) c (((2 * m + 1 : ℕ) : ℝ) ^ 2)]
    linarith
  have hε' : ε ≤ 1 / (2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
    refine hε.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    have : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    nlinarith
  refine odd_majority_degree_bound_param (c := 2 * c) (by linarith) (by linarith) hS' hε'
    (comp_snoc_mem_lowDegree hp_deg false) (fun y => hp_range (Fin.snoc y false)) ?_
  intro y hy
  have hacc := hp_acc (Fin.snoc y false) (Finset.mem_filter.mp hy).2
  have hmaj : majority (2 * m + 2) (Fin.snoc y false) = majority (2 * m + 1) y := by
    simp only [majority, threshold_apply, weight_snoc, Bool.toNat_false, add_zero]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
  rwa [hmaj] at hacc

private theorem even_strictMajority_degree_bound_param {m D : ℕ}
    {B : Finset (BitString (2 * m + 2))} {p : BitString (2 * m + 2) → ℝ} {c ε : ℝ}
    (hc : 0 ≤ c) (hm : 16 * c + 4 ≤ ((2 * m + 1 : ℕ) : ℝ))
    (hB : (2 : ℝ) ^ (2 * m + 2) * (1 - c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) ≤ (B.card : ℝ))
    (hε : ε ≤ 1 / (2 * ((2 * m + 2 : ℕ) : ℝ) ^ 2))
    (hp_deg : p ∈ lowDegree ℝ (Fin (2 * m + 2)) D)
    (hp_range : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hp_acc : ∀ x ∈ B, |p x - bitVal ℝ (strictMajority (2 * m + 2) x)| ≤ ε) :
    2 * m + 1 ≤ D := by
  let S' : Finset (BitString (2 * m + 1)) := univ.filter fun y => Fin.snoc y true ∈ B
  have hS' : (2 : ℝ) ^ (2 * m + 1) * (1 - (2 * c) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) ≤ (S'.card : ℝ) := by
    have hslice := card_filter_snoc_ge B true
    have hpow : (2 : ℝ) ^ (2 * m + 2) = 2 * (2 : ℝ) ^ (2 * m + 1) := by rw [pow_succ']
    have hinv : c / ((2 * m + 2 : ℕ) : ℝ) ^ 2 ≤ c / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_left hc (by positivity) ?_
      have : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      nlinarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 1) := by positivity
    have hstep1 : (2 : ℝ) ^ (2 * m + 1) * (1 - 2 * c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) ≤
        (B.card : ℝ) - (2 : ℝ) ^ (2 * m + 1) := by
      rw [hpow] at hB
      have halg : 2 * (2 : ℝ) ^ (2 * m + 1) * (1 - c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) -
          (2 : ℝ) ^ (2 * m + 1) =
          (2 : ℝ) ^ (2 * m + 1) * (1 - 2 * c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by ring
      linarith
    have hstep2 : (2 : ℝ) ^ (2 * m + 1) * (1 - (2 * c) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (2 * m + 1) * (1 - 2 * c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ h2pos.le
      have : 2 * (c / ((2 * m + 2 : ℕ) : ℝ) ^ 2) ≤ 2 * (c / ((2 * m + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)
      linarith [mul_div_assoc (2 : ℝ) c (((2 * m + 2 : ℕ) : ℝ) ^ 2),
        mul_div_assoc (2 : ℝ) c (((2 * m + 1 : ℕ) : ℝ) ^ 2)]
    linarith
  have hε' : ε ≤ 1 / (2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
    refine hε.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    have : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    nlinarith
  refine odd_majority_degree_bound_param (c := 2 * c) (by linarith) (by linarith) hS' hε'
    (comp_snoc_mem_lowDegree hp_deg true) (fun y => hp_range (Fin.snoc y true)) ?_
  intro y hy
  have hacc := hp_acc (Fin.snoc y true) (Finset.mem_filter.mp hy).2
  have hmaj : strictMajority (2 * m + 2) (Fin.snoc y true) = majority (2 * m + 1) y := by
    simp only [strictMajority, majority, threshold_apply, weight_snoc, Bool.toNat_true]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
  rwa [hmaj] at hacc

/-- Quantum query lower bound `N ≤ 2 * T` for computing `majority N` or `strictMajority N`
(`N ≥ 13`) with error `≤ 1 / (2 * N ^ 2)` on any subset of density `≥ 1 - 1 / (2 * N ^ 2)`. -/
theorem majority_and_strict_hard_on_large_subset {N T : ℕ} (hN : 13 ≤ N)
    {S : Finset (BitString N)} {ε : ℝ}
    (hS : (2 : ℝ) ^ N * (1 - 1 / (2 * (N : ℝ) ^ 2)) ≤ (S.card : ℝ))
    (hε : ε ≤ 1 / (2 * (N : ℝ) ^ 2)) :
    (QuantumQueryComputesOn N T (S : Set (BitString N)) (majority N) ε → N ≤ 2 * T) ∧
    (QuantumQueryComputesOn N T (S : Set (BitString N)) (strictMajority N) ε → N ≤ 2 * T) := by
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨m, rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, N = 2 * m + 2 := ⟨k - 1, by omega⟩
    have hS' : (2 : ℝ) ^ (2 * m + 2) * (1 - (1 / 2 : ℝ) / ((2 * m + 2 : ℕ) : ℝ) ^ 2) ≤
        (S.card : ℝ) := by convert hS using 2; ring
    constructor
    · intro halg
      obtain ⟨p, hp_deg, hp_range, hp_acc⟩ := exists_lowDegree_of_quantumQueryComputesOn halg
      have hodd := even_majority_degree_bound_param (c := 1 / 2) (by norm_num)
        (by norm_num; exact_mod_cast (show 12 ≤ 2 * m + 1 by omega)) hS' hε hp_deg hp_range
        (fun x hx => hp_acc x hx)
      omega
    · intro halg
      obtain ⟨p, hp_deg, hp_range, hp_acc⟩ := exists_lowDegree_of_quantumQueryComputesOn halg
      have hodd := even_strictMajority_degree_bound_param (c := 1 / 2) (by norm_num)
        (by norm_num; exact_mod_cast (show 12 ≤ 2 * m + 1 by omega)) hS' hε hp_deg hp_range
        (fun x hx => hp_acc x hx)
      omega
  · have hS' : (2 : ℝ) ^ (2 * m + 1) * (1 - 1 / ((2 * m + 1 : ℕ) : ℝ) ^ 2) ≤ (S.card : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 1) := by positivity
      have hle : 1 / (2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        nlinarith [sq_nonneg ((2 * m + 1 : ℕ) : ℝ)]
      have : (2 : ℝ) ^ (2 * m + 1) * (1 - 1 / ((2 * m + 1 : ℕ) : ℝ) ^ 2) ≤
          (2 : ℝ) ^ (2 * m + 1) * (1 - 1 / (2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
      linarith
    have h12 : (12 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 12 ≤ 2 * m + 1 by omega)
    constructor
    · intro halg
      obtain ⟨p, hp_deg, hp_range, hp_acc⟩ := exists_lowDegree_of_quantumQueryComputesOn halg
      exact odd_majority_degree_bound_param (c := 1) (by norm_num) (by linarith) hS' hε hp_deg
        hp_range (fun x hx => hp_acc x hx)
    · intro halg
      rw [(majority_eq_strictMajority m).symm] at halg
      obtain ⟨p, hp_deg, hp_range, hp_acc⟩ := exists_lowDegree_of_quantumQueryComputesOn halg
      exact odd_majority_degree_bound_param (c := 1) (by norm_num) (by linarith) hS' hε hp_deg
        hp_range (fun x hx => hp_acc x hx)

/-- Binomial majority amplification polynomial of degree `2 * r + 1`. -/
@[expose] def binMajPoly (r : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
    (((2 * r + 1).choose j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * r + 1 - j)

private theorem binMajPoly_mem_Icc (r : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    binMajPoly r t ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ t := ht.1; have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  constructor
  · exact Finset.sum_nonneg fun j _ => by positivity
  · have hbinom : ∑ j ∈ Finset.range (2 * r + 2),
        (((2 * r + 1).choose j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * r + 1 - j) = 1 := by
      have h := add_pow t (1 - t) (2 * r + 1); rw [add_sub_cancel, one_pow] at h
      exact (Finset.sum_congr rfl fun j _ => by ring).trans h.symm
    rw [← hbinom]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => by positivity)
    simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega

private theorem binMajPoly_one_sub (r : ℕ) (t : ℝ) :
    binMajPoly r (1 - t) = 1 - binMajPoly r t := by
  have hbinom : ∑ j ∈ Finset.range (2 * r + 2),
      (((2 * r + 1).choose j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * r + 1 - j) = 1 := by
    have h := add_pow t (1 - t) (2 * r + 1); rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun j _ => by ring).trans h.symm
  have hsplit : Finset.range (2 * r + 2) =
      Finset.range (r + 1) ∪ Finset.Icc (r + 1) (2 * r + 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Icc (r + 1) (2 * r + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2; omega
  have hlow : binMajPoly r (1 - t) =
      ∑ j ∈ Finset.range (r + 1),
        (((2 * r + 1).choose j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * r + 1 - j) := by
    unfold binMajPoly
    refine Finset.sum_bij (fun j _ => 2 * r + 1 - j)
      (fun j hj => by simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ h => by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk => by
        simp only [Finset.mem_range] at hk
        exact ⟨2 * r + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj => by
        simp only [Finset.mem_Icc] at hj
        rw [Nat.choose_symm hj.2, show 2 * r + 1 - (2 * r + 1 - j) = j by omega,
          show 1 - (1 - t) = t by ring]; ring)
  rw [hsplit, Finset.sum_union hdisj] at hbinom
  unfold binMajPoly at hlow ⊢; linarith

private theorem binMajPoly_le_of_le_one_third (r : ℕ) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1 / 3) :
    binMajPoly r t ≤ (8 / 9 : ℝ) ^ r := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hprod_le : t * (1 - t) ≤ 2 / 9 := by nlinarith
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc (r + 1) (2 * r + 1)) :
      t ^ j * (1 - t) ^ (2 * r + 1 - j) ≤ (Real.sqrt (2 / 9)) ^ (2 * r + 1) := by
    simp only [Finset.mem_Icc] at hj
    have hsq : (t ^ j * (1 - t) ^ (2 * r + 1 - j)) ^ 2 ≤ (2 / 9 : ℝ) ^ (2 * r + 1) := by
      have hsplit : (t ^ j * (1 - t) ^ (2 * r + 1 - j)) ^ 2 =
          (t * (1 - t)) ^ (2 * (2 * r + 1 - j)) * (t ^ 2) ^ (2 * j - (2 * r + 1)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, mul_right_comm, ← pow_add]
        congr 2 <;> omega
      have ht2 : t ^ 2 ≤ t * (1 - t) := by nlinarith
      rw [hsplit]
      calc (t * (1 - t)) ^ (2 * (2 * r + 1 - j)) * (t ^ 2) ^ (2 * j - (2 * r + 1))
          ≤ (t * (1 - t)) ^ (2 * (2 * r + 1 - j)) * (t * (1 - t)) ^ (2 * j - (2 * r + 1)) := by
            gcongr
        _ = (t * (1 - t)) ^ (2 * r + 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ (2 / 9 : ℝ) ^ (2 * r + 1) := pow_le_pow_left₀ (by positivity) hprod_le _
    have hrhs_sq : ((Real.sqrt (2 / 9)) ^ (2 * r + 1)) ^ 2 = (2 / 9 : ℝ) ^ (2 * r + 1) := by
      rw [← pow_mul, mul_comm (2 * r + 1) 2, pow_mul, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (t ^ j * (1 - t) ^ (2 * r + 1 - j)),
      pow_nonneg h0 j, pow_nonneg h1t (2 * r + 1 - j),
      pow_nonneg (Real.sqrt_nonneg (2 / 9 : ℝ)) (2 * r + 1)]
  have hsum_choose : ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
      (((2 * r + 1).choose j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * r + 1) := by
    have htot : ∑ j ∈ Finset.range (2 * r + 2), (((2 * r + 1).choose j : ℕ) : ℝ) =
        (2 : ℝ) ^ (2 * r + 1) := by exact_mod_cast Nat.sum_range_choose (2 * r + 1)
    rw [← htot]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
    simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
  calc binMajPoly r t
      = ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
          (((2 * r + 1).choose j : ℕ) : ℝ) * (t ^ j * (1 - t) ^ (2 * r + 1 - j)) :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
          (((2 * r + 1).choose j : ℕ) : ℝ) * (Real.sqrt (2 / 9)) ^ (2 * r + 1) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hterm j hj) (by positivity)
    _ = (∑ j ∈ Finset.Icc (r + 1) (2 * r + 1), (((2 * r + 1).choose j : ℕ) : ℝ)) *
          (Real.sqrt (2 / 9)) ^ (2 * r + 1) := by rw [Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ (2 * r + 1) * (Real.sqrt (2 / 9)) ^ (2 * r + 1) :=
        mul_le_mul_of_nonneg_right hsum_choose (by positivity)
    _ = (2 * Real.sqrt (2 / 9)) ^ (2 * r + 1) := by rw [← mul_pow]
    _ = ((2 * Real.sqrt (2 / 9)) ^ 2) ^ r * (2 * Real.sqrt (2 / 9)) := by rw [pow_succ, pow_mul]
    _ = (8 / 9 : ℝ) ^ r * (2 * Real.sqrt (2 / 9)) := by
        congr 2; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    _ ≤ (8 / 9 : ℝ) ^ r * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsq : (2 * Real.sqrt (2 / 9)) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (2 / 9 : ℝ)]
    _ = (8 / 9 : ℝ) ^ r := mul_one _

private theorem binMajPoly_comp_mem_lowDegree {N D : ℕ} {p : BitString N → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin N) D) (r : ℕ) :
    (fun x => binMajPoly r (p x)) ∈ lowDegree ℝ (Fin N) ((2 * r + 1) * D) := by
  have heq : (fun x => binMajPoly r (p x)) =
      ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
        ((((2 * r + 1).choose j : ℕ) : ℝ) •
          ((p ^ j) * ((1 - p) ^ (2 * r + 1 - j)))) := by
    funext x
    simp only [binMajPoly, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.sub_apply, Pi.one_apply, smul_eq_mul, mul_assoc]
  rw [heq]
  refine sum_mem_lowDegree _ fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  refine Submodule.smul_mem _ _ ?_
  have hmul := mul_mem_lowDegree (pow_mem_lowDegree hp j)
    (pow_mem_lowDegree (one_sub_mem_lowDegree hp) (2 * r + 1 - j))
  refine lowDegree_mono (le_of_eq ?_) hmul
  calc j * D + (2 * r + 1 - j) * D = (j + (2 * r + 1 - j)) * D := by ring
    _ = (2 * r + 1) * D := by congr 1; omega

private theorem eight_ninths_pow_log_le {N : ℕ} (hN : 1 ≤ N) :
    (8 / 9 : ℝ) ^ (6 * (2 * Nat.log 2 N + 3)) ≤ 1 / (2 * (N : ℝ) ^ 2) := by
  have h6 : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
  have hlog : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hlogR : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast hlog.le
  calc (8 / 9 : ℝ) ^ (6 * (2 * Nat.log 2 N + 3))
      = ((8 / 9 : ℝ) ^ 6) ^ (2 * Nat.log 2 N + 3) := by rw [pow_mul]
    _ ≤ (1 / 2 : ℝ) ^ (2 * Nat.log 2 N + 3) := pow_le_pow_left₀ (by positivity) h6 _
    _ = 1 / (2 * ((2 : ℝ) ^ (Nat.log 2 N + 1)) ^ 2) := by
        rw [one_div_pow, ← pow_mul, ← pow_succ']; congr 2; ring
    _ ≤ 1 / (2 * (N : ℝ) ^ 2) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith

/-- Amplified `1 / 3`-error quantum query lower bound for even `majority` (`N ≥ 38`, density
`≥ 1 - 2 / N ^ 2`): `N ≤ (24 * Nat.log 2 N + 37) * (2 * T)`. -/
theorem majority_hard_on_large_subset_one_third {m T : ℕ} (hm : 18 ≤ m)
    {S : Finset (BitString (2 * m + 2))}
    (hS : (2 : ℝ) ^ (2 * m + 2) * (1 - 2 / ((2 * m + 2 : ℕ) : ℝ) ^ 2) ≤ (S.card : ℝ))
    (halg : QuantumQueryComputesOn (2 * m + 2) T (S : Set (BitString (2 * m + 2)))
      (majority (2 * m + 2)) (1 / 3)) :
    2 * m + 2 ≤ (24 * Nat.log 2 (2 * m + 2) + 37) * (2 * T) := by
  obtain ⟨p, hp_deg, hp_range, hp_acc⟩ := exists_lowDegree_of_quantumQueryComputesOn halg
  let r := 6 * (2 * Nat.log 2 (2 * m + 2) + 3)
  let q : BitString (2 * m + 2) → ℝ := fun x => binMajPoly r (p x)
  have hq_deg : q ∈ lowDegree ℝ (Fin (2 * m + 2)) ((2 * r + 1) * (2 * T)) :=
    binMajPoly_comp_mem_lowDegree hp_deg r
  have hq_range (x : BitString (2 * m + 2)) : q x ∈ Set.Icc (0 : ℝ) 1 :=
    binMajPoly_mem_Icc r (hp_range x)
  have hq_acc (x : BitString (2 * m + 2)) (hx : x ∈ S) :
      |q x - bitVal ℝ (majority (2 * m + 2) x)| ≤ 1 / (2 * ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by
    have hacc := abs_le.mp (hp_acc x hx)
    have hpow := eight_ninths_pow_log_le (N := 2 * m + 2) (by omega)
    have ⟨hp0, hp1⟩ := hp_range x
    have ⟨hq0, hq1⟩ := hq_range x
    cases hfx : majority (2 * m + 2) x
    · simp only [hfx, bitVal_false, sub_zero] at hacc ⊢
      rw [abs_of_nonneg hq0]
      exact (binMajPoly_le_of_le_one_third r hp0 (by linarith)).trans hpow
    · simp only [hfx, bitVal_true] at hacc ⊢
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have hsym : 1 - q x = binMajPoly r (1 - p x) := by
        dsimp only [q]; linarith [binMajPoly_one_sub r (p x)]
      rw [hsym]
      exact (binMajPoly_le_of_le_one_third r (by linarith) (by linarith)).trans hpow
  have hodd := even_majority_degree_bound_param (c := 2) (by norm_num)
    (by norm_num; exact_mod_cast (show 36 ≤ 2 * m + 1 by omega)) hS le_rfl hq_deg hq_range hq_acc
  have hr : 2 * r + 1 = 24 * Nat.log 2 (2 * m + 2) + 37 := by dsimp [r]; omega
  rw [hr] at hodd
  have heven : (24 * Nat.log 2 (2 * m + 2) + 37) * (2 * T) =
      2 * ((24 * Nat.log 2 (2 * m + 2) + 37) * T) := by ring
  omega

/-- Amplified `1 / 3`-error quantum query lower bound for even `strictMajority` (`N ≥ 38`, density
`≥ 1 - 2 / N ^ 2`): `N ≤ (24 * Nat.log 2 N + 37) * (2 * T)`. -/
theorem strictMajority_hard_on_large_subset_one_third {m T : ℕ} (hm : 18 ≤ m)
    {S : Finset (BitString (2 * m + 2))}
    (hS : (2 : ℝ) ^ (2 * m + 2) * (1 - 2 / ((2 * m + 2 : ℕ) : ℝ) ^ 2) ≤ (S.card : ℝ))
    (halg : QuantumQueryComputesOn (2 * m + 2) T (S : Set (BitString (2 * m + 2)))
      (strictMajority (2 * m + 2)) (1 / 3)) :
    2 * m + 2 ≤ (24 * Nat.log 2 (2 * m + 2) + 37) * (2 * T) := by
  obtain ⟨p, hp_deg, hp_range, hp_acc⟩ := exists_lowDegree_of_quantumQueryComputesOn halg
  let r := 6 * (2 * Nat.log 2 (2 * m + 2) + 3)
  let q : BitString (2 * m + 2) → ℝ := fun x => binMajPoly r (p x)
  have hq_deg : q ∈ lowDegree ℝ (Fin (2 * m + 2)) ((2 * r + 1) * (2 * T)) :=
    binMajPoly_comp_mem_lowDegree hp_deg r
  have hq_range (x : BitString (2 * m + 2)) : q x ∈ Set.Icc (0 : ℝ) 1 :=
    binMajPoly_mem_Icc r (hp_range x)
  have hq_acc (x : BitString (2 * m + 2)) (hx : x ∈ S) :
      |q x - bitVal ℝ (strictMajority (2 * m + 2) x)| ≤ 1 / (2 * ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by
    have hacc := abs_le.mp (hp_acc x hx)
    have hpow := eight_ninths_pow_log_le (N := 2 * m + 2) (by omega)
    have ⟨hp0, hp1⟩ := hp_range x
    have ⟨hq0, hq1⟩ := hq_range x
    cases hfx : strictMajority (2 * m + 2) x
    · simp only [hfx, bitVal_false, sub_zero] at hacc ⊢
      rw [abs_of_nonneg hq0]
      exact (binMajPoly_le_of_le_one_third r hp0 (by linarith)).trans hpow
    · simp only [hfx, bitVal_true] at hacc ⊢
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have hsym : 1 - q x = binMajPoly r (1 - p x) := by
        dsimp only [q]; linarith [binMajPoly_one_sub r (p x)]
      rw [hsym]
      exact (binMajPoly_le_of_le_one_third r (by linarith) (by linarith)).trans hpow
  have hodd := even_strictMajority_degree_bound_param (c := 2) (by norm_num)
    (by norm_num; exact_mod_cast (show 36 ≤ 2 * m + 1 by omega)) hS le_rfl hq_deg hq_range hq_acc
  have hr : 2 * r + 1 = 24 * Nat.log 2 (2 * m + 2) + 37 := by dsimp [r]; omega
  rw [hr] at hodd
  have heven : (24 * Nat.log 2 (2 * m + 2) + 37) * (2 * T) =
      2 * ((24 * Nat.log 2 (2 * m + 2) + 37) * T) := by ring
  omega

end CslibFrontier.Quantum

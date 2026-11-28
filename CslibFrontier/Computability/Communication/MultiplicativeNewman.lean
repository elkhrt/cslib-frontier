module

public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative-Error Newman's Theorem and Nonnegative-Rank Lower Bound

This module establishes two general results in randomized two-party communication complexity over
`Cslib.Communication`:

1. **Multiplicative-error Newman's theorem**: converting a public-coin randomized protocol of error
   `ε > 0` on `n`-bit inputs to a private-coin protocol of error `ε * (1 + δ)` (`0 < δ ≤ 1`) incurs
   only `⌈log₂(⌊6 ln 2 · n / (δ² ε)⌋ + 1)⌉` additional bits of communication, improving the
   additive-error `O(log(n / δ²))` overhead to `O(log(n / (δ² ε)))` in the small-error regime.
2. **Nonnegative-rank lower bound for private-coin protocols**: the acceptance probability matrix
   of any private-coin protocol of depth `d` has nonnegative rank at most `2 ^ d`, yielding a
   `log₂` lower bound on private-coin communication complexity from approximate nonnegative rank.

## Main results

* `CslibFrontier.Communication.privateCoin_ecomplexity_le_publicCoin_add_mul_clog`:
  multiplicative-error Newman's theorem for `Cslib.Communication.PrivateCoin` and
  `Cslib.Communication.PublicCoin`.
* `CslibFrontier.Communication.privateCoin_ecomplexity_le_publicCoin_half_error`:
  error-doubling specialization `R^pri_ε(F) ≤ R^pub_{ε/2}(F) + ⌈log₂(⌊12 ln 2 · n / ε⌋ + 1)⌉`.
* `CslibFrontier.Communication.protocol_indicator_nonneg_decomp`:
  every deterministic `Protocol` of depth `d` has a nonnegative rank-one decomposition of its
  acceptance indicator matrix into at most `2 ^ d` terms.
* `CslibFrontier.Communication.privateCoin_acceptMatrix_nonnegRank_le`:
  the acceptance probability matrix of a private-coin protocol of depth `d` has nonnegative rank
  at most `2 ^ d`.
-/

public section

namespace CslibFrontier.Communication

open Cslib Cslib.Communication Cslib.Probability Matrix Finset
open scoped ENNReal

/-- **Multiplicative-error Newman's theorem** for `Cslib.Communication.PrivateCoin`:
for any `F : BitString n → BitString n → Bool`, `ε > 0`, and `δ ∈ (0, 1]`,
`R^pri_{ε(1+δ)}(F) ≤ R^pub_ε(F) + ⌈log₂(⌊6 ln 2 · n / (δ² ε)⌋ + 1)⌉`. -/
theorem privateCoin_ecomplexity_le_publicCoin_add_mul_clog {n : ℕ}
    (F : BitString n → BitString n → Bool) {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Cslib.Communication.PrivateCoin.ecomplexityFun (ε * (1 + δ)) F ≤
      Cslib.Communication.PublicCoin.ecomplexityFun ε F +
        Nat.clog 2 (⌊6 * Real.log 2 * (n : ℝ) / (δ ^ 2 * ε)⌋₊ + 1) := by
  classical
  cases hpub : Cslib.Communication.PublicCoin.ecomplexityFun ε F using ENat.recTopCoe with
  | top => simp
  | coe c =>
    obtain ⟨μ, hμ, hc⟩ := Cslib.Communication.PublicCoin.ecomplexity_le_iff.mp hpub.le
    set k : ℕ := Nat.clog 2 (⌊6 * Real.log 2 * (n : ℝ) / (δ ^ 2 * ε)⌋₊ + 1)
    let err : Protocol (BitString n) (BitString n) Bool → BitString n × BitString n → Bool :=
      fun p q => decide (p.run q.1 q.2 ≠ F q.1 q.2)
    let ν : PMF (BitString n × BitString n → Bool) := μ.map err
    let S : PMF (BitString k → BitString n × BitString n → Bool) := PMF.pi fun _ => ν
    let bad (q : BitString n × BitString n) :
        Set (BitString k → BitString n × BitString n → Bool) :=
      {s | (1 + δ) * ((2 ^ k : ℝ) * ε) ≤ ∑ i : BitString k, if s i q then (1 : ℝ) else 0}
    have hpow_gt : 6 * Real.log 2 * (n : ℝ) / (δ ^ 2 * ε) < (2 : ℝ) ^ k := by
      have h1 : 6 * Real.log 2 * (n : ℝ) / (δ ^ 2 * ε) <
          (⌊6 * Real.log 2 * (n : ℝ) / (δ ^ 2 * ε)⌋₊ + 1 : ℕ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have h2 : ⌊6 * Real.log 2 * (n : ℝ) / (δ ^ 2 * ε)⌋₊ + 1 ≤ 2 ^ k :=
        Nat.le_pow_clog one_lt_two _
      exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
    have hbad : ∀ q : BitString n × BitString n,
        (S.toOuterMeasure (bad q)).toReal ≤ Real.exp (-(δ ^ 2 * ((2 : ℝ) ^ k * ε) / 3)) := by
      intro q
      have hmean_one : ∑ a, (ν a).toReal * (if a q then (1 : ℝ) else 0) ≤ ε := by
        have hev : ν.toOuterMeasure {a | a q = true} =
            μ.toOuterMeasure {p | ¬(F q.1 q.2 = p.run q.1 q.2)} := by
          rw [PMF.toOuterMeasure_map_apply]
          congr 1; ext p
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, err, decide_eq_true_eq, ne_eq]
          exact ne_comm
        refine le_trans (le_of_eq ?_) (hμ q.1 (Set.mem_univ _) q.2 (Set.mem_univ _))
        rw [Cslib.Communication.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, ← hev,
          PMF.toOuterMeasure_apply_toReal]
        exact Finset.sum_congr rfl fun a _ => by by_cases ha : a q <;> simp [ha]
      have hmean : ∑ _i : BitString k, ∑ a,
          (ν a).toReal * (if a q then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ k * ε := by
        have hcardk : (Fintype.card (BitString k) : ℝ) = (2 : ℝ) ^ k := by simp
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardk]
        exact mul_le_mul_of_nonneg_left hmean_one (by positivity)
      exact Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one (fun _ : BitString k => ν)
        (fun _ a => if a q then (1 : ℝ) else 0)
        (fun _ _ _ => by split_ifs <;> simp) hmean hδ0.le hδ1
    have hunion : (S.toOuterMeasure (⋃ q ∈ (Finset.univ : Finset (BitString n × BitString n)),
        bad q)).toReal < 1 := by
      have hcard : (Fintype.card (BitString n × BitString n) : ℝ) =
          Real.exp (2 * Real.log 2 * (n : ℝ)) := by
        simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_add, ← two_mul, show (2 : ℝ) ^ (2 * n) = Real.exp (Real.log ((2 : ℝ) ^ (2 * n)))
          from (Real.exp_log (by positivity)).symm, Real.log_pow]
        congr 1; push_cast; ring
      have hexp : 2 * Real.log 2 * (n : ℝ) < δ ^ 2 * ((2 : ℝ) ^ k * ε) / 3 := by
        have hmul := (div_lt_iff₀ (by positivity)).mp hpow_gt
        linarith
      calc (S.toOuterMeasure (⋃ q ∈ (Finset.univ : Finset (BitString n × BitString n)),
              bad q)).toReal
          ≤ ∑ q : BitString n × BitString n, (S.toOuterMeasure (bad q)).toReal :=
            Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le S Finset.univ bad
        _ ≤ ∑ _q : BitString n × BitString n, Real.exp (-(δ ^ 2 * ((2 : ℝ) ^ k * ε) / 3)) :=
            Finset.sum_le_sum fun q _ => hbad q
        _ = Real.exp (2 * Real.log 2 * (n : ℝ) + -(δ ^ 2 * ((2 : ℝ) ^ k * ε) / 3)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← Real.exp_add]
        _ < 1 := by rw [Real.exp_lt_one_iff]; linarith
    obtain ⟨s, hs, hgood⟩ : ∃ s ∈ S.support,
        s ∉ ⋃ q ∈ (Finset.univ : Finset (BitString n × BitString n)), bad q := by
      by_contra! h
      rw [(PMF.toOuterMeasure_apply_eq_one_iff S _).mpr h, ENNReal.toReal_one] at hunion
      exact lt_irrefl _ hunion
    choose p hp hps using fun i : BitString k =>
      (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_pi_iff _ s).mp hs i)
    let P : Cslib.Communication.PrivateCoin k 0 (BitString n) (BitString n) Bool :=
      Protocol.aliceSend k Prod.snd fun m => (p m).comap Prod.fst Prod.fst
    have hP_solves : P.Solves (ε * (1 + δ)) (fun x y b => F x y = b) Set.univ Set.univ := by
      intro x _ y _
      have hnotbad : s ∉ bad (x, y) := fun hb =>
        hgood (Set.mem_biUnion (Finset.mem_univ (x, y)) hb)
      simp only [bad, Set.mem_ofPred_eq, not_le] at hnotbad
      rw [Cslib.Communication.PrivateCoin.errorProb, PMF.toOuterMeasure_apply_toReal,
        Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, Set.mem_ofPred_eq, P, Protocol.run_aliceSend,
        Protocol.run_comap, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
      have hsum : (∑ i : BitString k,
            if ¬F x y = (p i).run x y then
              (((Fintype.card (BitString k) : ℝ≥0∞) *
                (Fintype.card (BitString 0) : ℝ≥0∞))⁻¹).toReal
            else 0) =
          ((2 : ℝ) ^ k)⁻¹ * ∑ i : BitString k, if s i (x, y) then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hps i]
        by_cases hne : F x y = (p i).run x y
        · simp [err, hne]
        · simp [err, hne, Ne.symm hne]
      rw [hsum, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hP_depth : P.depth ≤ k + c :=
      Protocol.depth_aliceSend_le fun m => by
        simpa using (Cslib.Communication.PublicCoin.depth_le_depth (hp m)).trans hc
    refine (Cslib.Communication.PrivateCoin.ecomplexity_le_depth hP_solves).trans ?_
    exact_mod_cast (by omega : P.depth ≤ c + k)

/-- Error-doubling specialization of multiplicative Newman's theorem (`δ = 1`, base error `ε / 2`):
`R^pri_ε(F) ≤ R^pub_{ε/2}(F) + ⌈log₂(⌊12 ln 2 · n / ε⌋ + 1)⌉`. -/
theorem privateCoin_ecomplexity_le_publicCoin_half_error {n : ℕ}
    (F : BitString n → BitString n → Bool) {ε : ℝ} (hε : 0 < ε) :
    Cslib.Communication.PrivateCoin.ecomplexityFun ε F ≤
      Cslib.Communication.PublicCoin.ecomplexityFun (ε / 2) F +
        Nat.clog 2 (⌊12 * Real.log 2 * (n : ℝ) / ε⌋₊ + 1) := by
  have h := privateCoin_ecomplexity_le_publicCoin_add_mul_clog F
    (ε := ε / 2) (δ := 1) (by positivity) one_pos le_rfl
  have hεeq : ε / 2 * (1 + 1) = ε := by ring
  have hfrac : 6 * Real.log 2 * (n : ℝ) / ((1 : ℝ) ^ 2 * (ε / 2)) =
      12 * Real.log 2 * (n : ℝ) / ε := by ring
  rwa [hεeq, hfrac] at h

/-- Every deterministic `Protocol` of depth `d` has a nonnegative rank-one decomposition of its
acceptance indicator matrix into at most `2 ^ d` nonnegative terms. -/
theorem protocol_indicator_nonneg_decomp {X Y : Type*} (p : Protocol X Y Bool) :
    ∃ (r : ℕ) (f : X → Fin r → ℝ) (g : Fin r → Y → ℝ),
      r ≤ 2 ^ p.depth ∧
      (∀ x k, 0 ≤ f x k) ∧
      (∀ k y, 0 ≤ g k y) ∧
      (∀ x y, (if p.run x y = true then (1 : ℝ) else 0) = ∑ k : Fin r, f x k * g k y) := by
  induction p with
  | output b =>
    refine ⟨1, fun _ _ => if b = true then 1 else 0, fun _ _ => 1,
      by simp [Protocol.depth], fun _ _ => by dsimp only; split_ifs <;> norm_num,
      fun _ _ => zero_le_one, fun _ _ => by cases b <;> simp [Protocol.run]⟩
  | alice send p₀ p₁ ih₀ ih₁ =>
    obtain ⟨r₀, f₀, g₀, hr₀, hf₀, hg₀, hrun₀⟩ := ih₀
    obtain ⟨r₁, f₁, g₁, hr₁, hf₁, hg₁, hrun₁⟩ := ih₁
    let e : Fin r₀ ⊕ Fin r₁ ≃ Fin (r₀ + r₁) := finSumFinEquiv
    refine ⟨r₀ + r₁,
      fun x k => Sum.elim (fun a => if send x = false then f₀ x a else 0)
        (fun b => if send x = true then f₁ x b else 0) (e.symm k),
      fun k y => Sum.elim (fun a => g₀ a y) (fun b => g₁ b y) (e.symm k), ?_, ?_, ?_, ?_⟩
    · simp only [Protocol.depth, pow_succ]
      have h0 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (le_max_left p₀.depth p₁.depth)
      have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (le_max_right p₀.depth p₁.depth)
      omega
    · intro x k
      dsimp only
      cases h : e.symm k with
      | inl a => dsimp only [Sum.elim]; split_ifs <;> [exact hf₀ x a; exact le_rfl]
      | inr b => dsimp only [Sum.elim]; split_ifs <;> [exact hf₁ x b; exact le_rfl]
    · intro k y
      dsimp only
      cases h : e.symm k with
      | inl a => simpa [h] using hg₀ a y
      | inr b => simpa [h] using hg₁ b y
    · intro x y
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Protocol.run]
      rcases Bool.eq_false_or_eq_true (send x) with hs | hs <;> simp [hs, hrun₀ x y, hrun₁ x y]
  | bob send p₀ p₁ ih₀ ih₁ =>
    obtain ⟨r₀, f₀, g₀, hr₀, hf₀, hg₀, hrun₀⟩ := ih₀
    obtain ⟨r₁, f₁, g₁, hr₁, hf₁, hg₁, hrun₁⟩ := ih₁
    let e : Fin r₀ ⊕ Fin r₁ ≃ Fin (r₀ + r₁) := finSumFinEquiv
    refine ⟨r₀ + r₁,
      fun x k => Sum.elim (fun a => f₀ x a) (fun b => f₁ x b) (e.symm k),
      fun k y => Sum.elim (fun a => if send y = false then g₀ a y else 0)
        (fun b => if send y = true then g₁ b y else 0) (e.symm k), ?_, ?_, ?_, ?_⟩
    · simp only [Protocol.depth, pow_succ]
      have h0 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (le_max_left p₀.depth p₁.depth)
      have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (le_max_right p₀.depth p₁.depth)
      omega
    · intro x k
      dsimp only
      cases h : e.symm k with
      | inl a => simpa [h] using hf₀ x a
      | inr b => simpa [h] using hf₁ x b
    · intro k y
      dsimp only
      cases h : e.symm k with
      | inl a => dsimp only [Sum.elim]; split_ifs <;> [exact hg₀ a y; exact le_rfl]
      | inr b => dsimp only [Sum.elim]; split_ifs <;> [exact hg₁ b y; exact le_rfl]
    · intro x y
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Protocol.run]
      rcases Bool.eq_false_or_eq_true (send y) with hs | hs <;> simp [hs, hrun₀ x y, hrun₁ x y]

/-- The acceptance probability matrix of any private-coin protocol of depth `d` has nonnegative
rank at most `2 ^ d`. -/
theorem privateCoin_acceptMatrix_nonnegRank_le {X Y : Type*} {a b : ℕ}
    (P : Cslib.Communication.PrivateCoin a b X Y Bool) :
    (Matrix.of fun x y => ((PMF.uniformOfFintype (BitString a × BitString b)).toOuterMeasure
      {r | P.run (x, r.1) (y, r.2) = true}).toReal).nonnegRank ≤ 2 ^ P.depth := by
  classical
  obtain ⟨r, f, g, hr, hf, hg, hrun⟩ := protocol_indicator_nonneg_decomp P
  let M' : Matrix X Y ℝ := Matrix.of fun x y =>
    ((PMF.uniformOfFintype (BitString a × BitString b)).toOuterMeasure
      {r | P.run (x, r.1) (y, r.2) = true}).toReal
  have hfac : M'.HasNonnegFactorization (Fin r) := by
    let T : Matrix X (Fin r) ℝ := Matrix.of fun x k =>
      ((2 : ℝ) ^ a)⁻¹ * ∑ rA : BitString a, f (x, rA) k
    let U : Matrix (Fin r) Y ℝ := Matrix.of fun k y =>
      ((2 : ℝ) ^ b)⁻¹ * ∑ rB : BitString b, g k (y, rB)
    refine ⟨T, U, fun x k => mul_nonneg (by positivity) (Finset.sum_nonneg fun rA _ => hf _ _),
      fun k y => mul_nonneg (by positivity) (Finset.sum_nonneg fun rB _ => hg _ _), ?_⟩
    ext x y
    simp only [M', Matrix.of_apply, PMF.toOuterMeasure_apply_toReal, Set.mem_ofPred_eq,
      PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
    have hprob :
        ∑ p : BitString a × BitString b,
          (if P.run (x, p.1) (y, p.2) = true then
            (((Fintype.card (BitString a) : ℝ≥0∞) * (Fintype.card (BitString b) : ℝ≥0∞))⁻¹).toReal
          else 0) =
        ((2 : ℝ) ^ a)⁻¹ * ((2 : ℝ) ^ b)⁻¹ *
          ∑ rA : BitString a, ∑ rB : BitString b,
            if P.run (x, rA) (y, rB) = true then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rA _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rB _ => ?_
      by_cases hp : P.run (x, rA) (y, rB) = true
      · simp [hp, mul_comm]
      · simp [hp]
    rw [hprob]
    simp_rw [hrun]
    simp only [Matrix.mul_apply, T, U, Matrix.of_apply]
    have hswap : ((2 : ℝ) ^ a)⁻¹ * ((2 : ℝ) ^ b)⁻¹ *
        ∑ rA : BitString a, ∑ rB : BitString b, ∑ k : Fin r, f (x, rA) k * g k (y, rB) =
        ∑ k : Fin r, (((2 : ℝ) ^ a)⁻¹ * ∑ rA : BitString a, f (x, rA) k) *
          (((2 : ℝ) ^ b)⁻¹ * ∑ rB : BitString b, g k (y, rB)) := by
      have h1 : ∀ rA : BitString a,
          ∑ rB : BitString b, ∑ k : Fin r, f (x, rA) k * g k (y, rB) =
          ∑ k : Fin r, f (x, rA) k * ∑ rB : BitString b, g k (y, rB) := by
        intro rA
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul]; ring
    exact hswap.symm
  calc M'.nonnegRank ≤ Fintype.card (Fin r) := hfac.nonnegRank_le
    _ = r := by simp
    _ ≤ (2 ^ P.depth : ℕ) := by exact_mod_cast hr

end CslibFrontier.Communication

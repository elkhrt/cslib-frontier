/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Algebra.Field.ZMod
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.ReedMullerBias
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BEHL Bias Concentration for Low-Degree Polynomials over `𝔽₂`

Formalizes `behl_bias_concentration`: for all `r ≥ 1`, `k ≥ 8192 * r`, and any fixed
`h : BitString k → ZMod 2`, a uniform random polynomial `P ∈ lowDegree (ZMod 2) (Fin k) r`
satisfies `Pr[|signBias (h + P)| ≥ 2^(-k / (64 r))] ≤ 2^(-(k / (64 r))^r)`.

The proof proceeds by strong induction on `r`, using:
* `r = 1`: Parseval's identity (`card_lowDegree_one_add_bias_ge_le`).
* `r ≥ 2`: binary degree halving `r = r₁ + r₂` (`r₁ = r / 2`, `r₂ = r - r₁`) on a coordinate
  split `k = k₁ + k₂` (`k₁ = k / 16`), Wei's restriction dimension bound
  (`exists_linearIndependent_eval_of_card_ge`), surjective row-evaluation fiber counting, and a
  union bound over linearly independent `t`-tuples.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis.LowDegree

open Cslib Cslib.BitString
open Finset Module

/-! ### Helper Lemmas: Bitstring Splitting, Fiber Counting, Binomial Bounds -/

private def mergeBits {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k)
    (x₁ : BitString k₁) (x₂ : BitString k₂) : BitString k := fun i =>
  if h : i.1 < k₁ then x₁ ⟨i.1, h⟩ else x₂ ⟨i.1 - k₁, by omega⟩

private def splitBitEquiv {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) :
    BitString k ≃ BitString k₁ × BitString k₂ where
  toFun x := (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨k₁ + j.1, by omega⟩)
  invFun p := mergeBits hk p.1 p.2
  left_inv x := funext fun i => by
    dsimp only [mergeBits]
    by_cases h : i.1 < k₁
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := by
    ext i
    · simp only [mergeBits, i.2, ↓reduceDIte]
    · have hnot : ¬ k₁ + i.1 < k₁ := by omega
      simp only [mergeBits, hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

private lemma signBias_split {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) (f : BitString k → ZMod 2) :
    signBias f =
      (∑ x₁ : BitString k₁, signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)) /
        (2 ^ k₁ : ℝ) := by
  simp only [signBias_eq, Fintype.card_fin]
  rw [← Finset.sum_div, div_div, ← pow_add, add_comm k₂ k₁, hk]
  congr 1
  have hsum : ∑ y : BitString k, (if f y = 1 then (-1 : ℝ) else 1) =
      ∑ p : BitString k₁ × BitString k₂,
        (if f (mergeBits hk p.1 p.2) = 1 then (-1 : ℝ) else 1) :=
    Fintype.sum_equiv (splitBitEquiv hk) _ _ fun y => by
      have hy : mergeBits hk (splitBitEquiv hk y).1 (splitBitEquiv hk y).2 = y :=
        (splitBitEquiv hk).left_inv y
      rw [hy]
  rw [hsum, Fintype.sum_prod_type]

private lemma card_filter_row_bias_ge {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k)
    (f : BitString k → ZMod 2) {η : ℝ} (hη : 0 < η)
    (hf : η ≤ |signBias f|) :
    (η / 2) * (2 ^ k₁ : ℝ) ≤
      (#(Finset.univ.filter fun x₁ : BitString k₁ =>
          η / 2 ≤ |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)|) : ℝ) := by
  classical
  let S := Finset.univ.filter fun x₁ : BitString k₁ =>
    η / 2 ≤ |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)|
  have h2k1_pos : (0 : ℝ) < (2 ^ k₁ : ℝ) := by positivity
  have h1 : (2 ^ k₁ : ℝ) * η ≤
      ∑ x₁ : BitString k₁, |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)| := by
    rw [signBias_split hk f, abs_div, abs_of_pos h2k1_pos] at hf
    have hmul := mul_le_mul_of_nonneg_left hf h2k1_pos.le
    rw [mul_div_cancel₀ _ h2k1_pos.ne'] at hmul
    exact hmul.trans (Finset.abs_sum_le_sum_abs _ _)
  have hsplit : ∑ x₁ : BitString k₁, |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)| =
      (∑ x₁ ∈ S, |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)|) +
      (∑ x₁ ∈ Finset.univ \ S, |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)|) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hS_le : ∑ x₁ ∈ S, |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)| ≤
      (S.card : ℝ) := by
    calc
      ∑ x₁ ∈ S, |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)|
        ≤ ∑ _x₁ ∈ S, (1 : ℝ) := Finset.sum_le_sum fun x₁ _ => abs_signBias_le_one _
      _ = (S.card : ℝ) := by simp
  have hcomp_card : (Finset.univ \ S).card ≤ 2 ^ k₁ := by
    calc
      (Finset.univ \ S).card ≤ (Finset.univ : Finset (BitString k₁)).card :=
        Finset.card_le_card Finset.sdiff_subset
      _ = 2 ^ k₁ := by simp
  have hC_le : ∑ x₁ ∈ Finset.univ \ S, |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)| ≤
      (2 ^ k₁ : ℝ) * (η / 2) := by
    calc
      ∑ x₁ ∈ Finset.univ \ S, |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)|
        ≤ ∑ _x₁ ∈ Finset.univ \ S, (η / 2) := Finset.sum_le_sum fun x₁ hx => by
            have hnot : x₁ ∉ S := (Finset.mem_sdiff.mp hx).2
            have hlt : ¬ η / 2 ≤ |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)| :=
              fun hm => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            exact (not_le.mp hlt).le
      _ = ((Finset.univ \ S).card : ℝ) * (η / 2) := by simp [nsmul_eq_mul]
      _ ≤ (2 ^ k₁ : ℝ) * (η / 2) := by
            gcongr; exact_mod_cast hcomp_card
  have htot : (2 ^ k₁ : ℝ) * η ≤ (S.card : ℝ) + (2 ^ k₁ : ℝ) * (η / 2) :=
    h1.trans (hsplit ▸ add_le_add hS_le hC_le)
  linarith

private lemma prod_range_sub_eq_factorial (r : ℕ) :
    ∏ i ∈ Finset.range r, (r - i) = Nat.factorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ', tsub_zero, Nat.factorial_succ]
    simp only [Nat.succ_sub_succ_eq_sub, ih]
    ring

private lemma div_pow_le_choose {m r : ℕ} (hrm : r ≤ m) (hr : 1 ≤ r) :
    ((m : ℝ) / (r : ℝ)) ^ r ≤ (m.choose r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdesc : (m.choose r : ℝ) * (r.factorial : ℝ) =
      ∏ i ∈ Finset.range r, ((m - i : ℕ) : ℝ) := by
    have hnat : m.choose r * r.factorial = m.descFactorial r := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose m r).symm
    have hnat2 : m.choose r * r.factorial = ∏ i ∈ Finset.range r, (m - i) :=
      hnat.trans (Nat.descFactorial_eq_prod_range m r)
    exact_mod_cast hnat2
  have hfact : (r.factorial : ℝ) = ∏ i ∈ Finset.range r, ((r - i : ℕ) : ℝ) := by
    exact_mod_cast (prod_range_sub_eq_factorial r).symm
  have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hratio : (m.choose r : ℝ) =
      ∏ i ∈ Finset.range r, ((m - i : ℕ) : ℝ) / ((r - i : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, ← hdesc, ← hfact, mul_div_cancel_right₀ _ hfact_pos.ne']
  rw [hratio]
  calc
    ((m : ℝ) / (r : ℝ)) ^ r = ∏ _i ∈ Finset.range r, ((m : ℝ) / (r : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range r, ((m - i : ℕ) : ℝ) / ((r - i : ℕ) : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
        have hir : i < r := Finset.mem_range.mp hi
        have him : i ≤ m := hir.le.trans hrm
        have hri_pos : (0 : ℝ) < ((r - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hir)
        rw [div_le_div_iff₀ hr_pos hri_pos, Nat.cast_sub him, Nat.cast_sub hir.le]
        have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have hrm_r : (r : ℝ) ≤ m := Nat.cast_le.mpr hrm
        nlinarith

/-- Surjective `ZMod 2`-linear maps onto `Fin t → V` induce the product measure on fibers. -/
theorem fiber_prob_linear_surj {U V : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype U] [Fintype V] [DecidableEq V]
    [Nonempty V] {t : ℕ} (L : U →ₗ[ZMod 2] (Fin t → V)) (hsurj : Function.Surjective L)
    (B : Fin t → Finset V) :
    (#(Finset.univ.filter fun u : U => ∀ j : Fin t, L u j ∈ B j) : ℝ) /
        (Fintype.card U : ℝ) =
      ∏ j : Fin t, ((B j).card : ℝ) / (Fintype.card V : ℝ) := by
  classical
  let K := LinearMap.ker L
  have hfib_card : ∀ w : Fin t → V,
      #(Finset.univ.filter fun u : U => L u = w) = Fintype.card K := fun w => by
    obtain ⟨u₀, hu₀⟩ := hsurj w
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      ({ toFun := fun u => ⟨u.1 - u₀, LinearMap.mem_ker.mpr (by
          rw [map_sub, (Finset.mem_filter.mp u.2).2, hu₀, sub_self])⟩
         invFun := fun v => ⟨v.1 + u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, LinearMap.mem_ker.mp v.2, zero_add, hu₀]⟩⟩
         left_inv := fun u => Subtype.ext (sub_add_cancel u.1 u₀)
         right_inv := fun v => Subtype.ext (add_sub_cancel_right v.1 u₀) } :
        (Finset.univ.filter fun u : U => L u = w) ≃ K)
  have hcard_U : Fintype.card U = (Fintype.card V) ^ t * Fintype.card K := by
    have hpart : (Finset.univ : Finset U) =
        (Finset.univ : Finset (Fin t → V)).biUnion fun w =>
          Finset.univ.filter fun u : U => L u = w := by
      ext u; simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t → V))
        (fun w => Finset.univ.filter fun u : U => L u = w) := by
      intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
    calc
      Fintype.card U = (Finset.univ : Finset U).card := rfl
      _ = ∑ w : Fin t → V, #(Finset.univ.filter fun u : U => L u = w) := by
          conv_lhs => rw [hpart, Finset.card_biUnion hdisj]
      _ = ∑ _w : Fin t → V, Fintype.card K := Finset.sum_congr rfl fun w _ => hfib_card w
      _ = Fintype.card (Fin t → V) * Fintype.card K := by simp
      _ = (Fintype.card V) ^ t * Fintype.card K := by simp [Fintype.card_fin]
  let S_W : Finset (Fin t → V) := Fintype.piFinset B
  have hpart_W : (Finset.univ.filter fun u : U => ∀ j : Fin t, L u j ∈ B j) =
      S_W.biUnion fun w => Finset.univ.filter fun u : U => L u = w := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Fintype.mem_piFinset, S_W]
    exact ⟨fun hu => ⟨L u, hu, rfl⟩, fun ⟨w, hw, heq⟩ j => heq ▸ hw j⟩
  have hdisj_W : Set.PairwiseDisjoint (S_W : Set (Fin t → V))
      (fun w => Finset.univ.filter fun u : U => L u = w) := by
    intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hnum : #(Finset.univ.filter fun u : U => ∀ j : Fin t, L u j ∈ B j) =
      (∏ j : Fin t, (B j).card) * Fintype.card K := by
    rw [hpart_W, Finset.card_biUnion hdisj_W]
    calc
      ∑ w ∈ S_W, #(Finset.univ.filter fun u : U => L u = w)
        = ∑ _w ∈ S_W, Fintype.card K := Finset.sum_congr rfl fun w _ => hfib_card w
      _ = S_W.card * Fintype.card K := by simp
      _ = (∏ j : Fin t, (B j).card) * Fintype.card K := by rw [Fintype.card_piFinset]
  have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hnum, hcard_U, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod,
    mul_div_mul_right _ _ hK_pos.ne']
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Monomial Basis Decomposition and Matrix Conditioning -/

/-- Monomial basis linear equivalence for `lowDegree (ZMod 2) (Fin k) r`. -/
@[expose] noncomputable def monoEquiv (r k : ℕ) :
    ({T : Finset (Fin k) // #T ≤ r} → ZMod 2) ≃ₗ[ZMod 2] lowDegree (ZMod 2) (Fin k) r :=
  LinearEquiv.ofBijective
    { toFun := fun c => ⟨∑ T, c T • monomial (ZMod 2) T.1,
        Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (monomial_mem_lowDegree T.2)⟩
      map_add' := fun c₁ c₂ => Subtype.ext (funext fun x => by
        simp [Finset.sum_add_distrib, add_smul])
      map_smul' := fun a c => Subtype.ext (funext fun x => by
        simp [Finset.smul_sum, smul_smul]) }
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hli : LinearIndependent (ZMod 2)
          (fun T : {T : Finset (Fin k) // #T ≤ r} => monomial (ZMod 2) T.1) :=
        (linearIndependent_monomial (K := ZMod 2) (ι := Fin k)).comp Subtype.val
          Subtype.val_injective
      exact funext (Fintype.linearIndependent_iff.mp hli c (congrArg Subtype.val hc)),
    by
      intro ⟨p, hp⟩
      have hmem : ∀ q : BitString k → ZMod 2, q ∈ lowDegree (ZMod 2) (Fin k) r →
          ∃ c : {T : Finset (Fin k) // #T ≤ r} → ZMod 2,
            ∑ T, c T • monomial (ZMod 2) T.1 = q := by
        intro q hq
        rw [lowDegree] at hq
        induction hq using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨T, hT, rfl⟩ := hu
          refine ⟨Pi.single ⟨T, hT⟩ 1, ?_⟩
          rw [Finset.sum_eq_single ⟨T, hT⟩]
          · simp
          · intro b _ hb; simp [hb]
          · intro hmem_u; exact absurd (Finset.mem_univ _) hmem_u
        | zero => exact ⟨0, by simp⟩
        | add _ _ _ _ ih1 ih2 =>
          obtain ⟨c₁, hc₁⟩ := ih1
          obtain ⟨c₂, hc₂⟩ := ih2
          refine ⟨c₁ + c₂, ?_⟩
          funext x
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib]
          rw [← hc₁, ← hc₂]
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        | smul a p _ ih =>
          obtain ⟨c, hc⟩ := ih
          refine ⟨a • c, ?_⟩
          funext x
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          calc
            ∑ T, a * c T * monomial (ZMod 2) T.1 x
              = ∑ T, a * (c T * monomial (ZMod 2) T.1 x) :=
                  Finset.sum_congr rfl fun T _ => by ring
            _ = a * ∑ T, c T * monomial (ZMod 2) T.1 x := (Finset.mul_sum _ _ _).symm
            _ = a * p x := by
                  congr 1
                  have hpx := congrFun hc x
                  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpx
      obtain ⟨c, hc⟩ := hmem p hp
      exact ⟨c, Subtype.ext hc⟩⟩

/-- Evaluation of `monoEquiv r k c`. -/
theorem monoEquiv_apply (r k : ℕ) (c : {T : Finset (Fin k) // #T ≤ r} → ZMod 2) :
    (monoEquiv r k c).1 = ∑ T, c T • monomial (ZMod 2) T.1 := rfl

private def leftEmb {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) : Fin k₁ ↪ Fin k :=
  ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩

private def rightEmb {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) : Fin k₂ ↪ Fin k :=
  ⟨fun j => ⟨k₁ + j.1, by omega⟩, fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩

private lemma leftEmb_apply {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) (i : Fin k₁) :
    (leftEmb hk i).1 = i.1 := rfl

private lemma rightEmb_apply {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) (j : Fin k₂) :
    (rightEmb hk j).1 = k₁ + j.1 := rfl

private def pairToSet {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r)
    (T₁ : {T : Finset (Fin k₁) // #T ≤ r₁}) (T₂ : {T : Finset (Fin k₂) // #T ≤ r₂}) :
    {T : Finset (Fin k) // #T ≤ r} :=
  ⟨T₁.1.map (leftEmb hk) ∪ T₂.1.map (rightEmb hk), by
    have hcard : #(T₁.1.map (leftEmb hk) ∪ T₂.1.map (rightEmb hk)) ≤ #T₁.1 + #T₂.1 := by
      refine (Finset.card_union_le _ _).trans_eq ?_
      simp [Finset.card_map]
    exact hcard.trans ((Nat.add_le_add T₁.2 T₂.2).trans hr)⟩

private lemma pairToSet_injective {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r) :
    Function.Injective (fun p :
        {T : Finset (Fin k₁) // #T ≤ r₁} × {T : Finset (Fin k₂) // #T ≤ r₂} =>
      pairToSet hk hr p.1 p.2) := by
  rintro ⟨T₁, T₂⟩ ⟨U₁, U₂⟩ heq
  have hset : T₁.1.map (leftEmb hk) ∪ T₂.1.map (rightEmb hk) =
      U₁.1.map (leftEmb hk) ∪ U₂.1.map (rightEmb hk) := congrArg Subtype.val heq
  have hT1 : T₁ = U₁ := Subtype.ext <| by
    ext i
    have hmem : (leftEmb hk i) ∈ T₁.1.map (leftEmb hk) ∪ T₂.1.map (rightEmb hk) ↔
        (leftEmb hk i) ∈ U₁.1.map (leftEmb hk) ∪ U₂.1.map (rightEmb hk) := by rw [hset]
    simp only [Finset.mem_union, Finset.mem_map] at hmem
    have hl : ∀ (V₂ : Finset (Fin k₂)), ¬∃ j ∈ V₂, rightEmb hk j = leftEmb hk i := by
      rintro V₂ ⟨j, _, hj⟩
      have hjv : (rightEmb hk j).1 = (leftEmb hk i).1 := congrArg Fin.val hj
      have hi_lt : i.1 < k₁ := i.2
      rw [rightEmb_apply, leftEmb_apply] at hjv
      omega
    simpa [hl T₂.1, hl U₂.1] using hmem
  have hT2 : T₂ = U₂ := Subtype.ext <| by
    ext j
    have hmem : (rightEmb hk j) ∈ T₁.1.map (leftEmb hk) ∪ T₂.1.map (rightEmb hk) ↔
        (rightEmb hk j) ∈ U₁.1.map (leftEmb hk) ∪ U₂.1.map (rightEmb hk) := by rw [hset]
    simp only [Finset.mem_union, Finset.mem_map] at hmem
    have hr' : ∀ (V₁ : Finset (Fin k₁)), ¬∃ i ∈ V₁, leftEmb hk i = rightEmb hk j := by
      rintro V₁ ⟨i, _, hi⟩
      have hiv : (leftEmb hk i).1 = (rightEmb hk j).1 := congrArg Fin.val hi
      have hi_lt : i.1 < k₁ := i.2
      rw [leftEmb_apply, rightEmb_apply] at hiv
      omega
    simpa [hr' T₁.1, hr' U₁.1] using hmem
  exact Prod.ext hT1 hT2

private lemma monomial_pairToSet {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r)
    (T₁ : {T : Finset (Fin k₁) // #T ≤ r₁}) (T₂ : {T : Finset (Fin k₂) // #T ≤ r₂})
    (x₁ : BitString k₁) (x₂ : BitString k₂) :
    monomial (ZMod 2) (pairToSet hk hr T₁ T₂).1 (mergeBits hk x₁ x₂) =
      monomial (ZMod 2) T₁.1 x₁ * monomial (ZMod 2) T₂.1 x₂ := by
  have hdisj : Disjoint (T₁.1.map (leftEmb hk)) (T₂.1.map (rightEmb hk)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hx₂
    have hjv : (rightEmb hk j).1 = (leftEmb hk i).1 := congrArg Fin.val hj
    have hi_lt : i.1 < k₁ := i.2
    rw [rightEmb_apply, leftEmb_apply] at hjv
    omega
  simp only [pairToSet, monomial, Finset.prod_union hdisj, Finset.prod_map]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [mergeBits, leftEmb_apply, Fin.isLt, ↓reduceDIte]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [mergeBits, rightEmb_apply]
    split_ifs with h
    · omega
    · simp [h]

private noncomputable def decompEquiv {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r) :
    (({T : {T : Finset (Fin k) // #T ≤ r} //
        T ∉ Finset.univ.image fun p :
            {T : Finset (Fin k₁) // #T ≤ r₁} × {T : Finset (Fin k₂) // #T ≤ r₂} =>
          pairToSet hk hr p.1 p.2} → ZMod 2) ×
      ({T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2)) ≃
      lowDegree (ZMod 2) (Fin k) r := by
  classical
  let M_all := {T : Finset (Fin k) // #T ≤ r}
  let M₁ := {T : Finset (Fin k₁) // #T ≤ r₁}
  let M₂ := {T : Finset (Fin k₂) // #T ≤ r₂}
  let cross : Finset M_all := Finset.univ.image fun p : M₁ × M₂ => pairToSet hk hr p.1 p.2
  let rest := {T : M_all // T ∉ cross}
  let comb (u : rest → ZMod 2) (A : M₁ → M₂ → ZMod 2) : lowDegree (ZMod 2) (Fin k) r :=
    ⟨(∑ T : rest, u T • monomial (ZMod 2) T.1.1) +
        ∑ T₁ : M₁, ∑ T₂ : M₂, A T₁ T₂ • monomial (ZMod 2) (pairToSet hk hr T₁ T₂).1,
      Submodule.add_mem _
        (Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (monomial_mem_lowDegree T.1.2))
        (Submodule.sum_mem _ fun T₁ _ => Submodule.sum_mem _ fun T₂ _ =>
          Submodule.smul_mem _ _ (monomial_mem_lowDegree (pairToSet hk hr T₁ T₂).2))⟩
  let hsum_equiv : (rest ⊕ (M₁ × M₂)) ≃ M_all := by
    let f : rest ⊕ (M₁ × M₂) → M_all := Sum.elim Subtype.val fun p => pairToSet hk hr p.1 p.2
    refine Equiv.ofBijective f ⟨?_, ?_⟩
    · rintro (⟨T₁, h1⟩ | ⟨a₁, b₁⟩) (⟨T₂, h2⟩ | ⟨a₂, b₂⟩) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · have hmem : T₁ ∈ cross := by
          change T₁ = pairToSet hk hr a₂ b₂ at h
          rw [h]
          exact Finset.mem_image.mpr ⟨⟨a₂, b₂⟩, Finset.mem_univ _, rfl⟩
        exact absurd hmem h1
      · have hmem : T₂ ∈ cross := by
          change pairToSet hk hr a₁ b₁ = T₂ at h
          rw [← h]
          exact Finset.mem_image.mpr ⟨⟨a₁, b₁⟩, Finset.mem_univ _, rfl⟩
        exact absurd hmem h2
      · exact congrArg Sum.inr (pairToSet_injective hk hr h)
    · intro T
      by_cases hT : T ∈ cross
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hT
        exact ⟨Sum.inr p, hp⟩
      · exact ⟨Sum.inl ⟨T, hT⟩, rfl⟩
  let e1 : (rest → ZMod 2) × (M₁ → M₂ → ZMod 2) ≃ (rest ⊕ (M₁ × M₂) → ZMod 2) :=
    { toFun := fun p => Sum.elim p.1 (fun q => p.2 q.1 q.2)
      invFun := fun g => (fun T => g (Sum.inl T), fun T₁ T₂ => g (Sum.inr (T₁, T₂)))
      left_inv := fun ⟨u, A⟩ => rfl
      right_inv := fun g => funext fun s => by cases s <;> rfl }
  let e2 : (rest ⊕ (M₁ × M₂) → ZMod 2) ≃ (M_all → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ => ZMod 2) hsum_equiv
  let e := e1.trans (e2.trans (monoEquiv r k).toEquiv)
  have hcomb_eq (u : rest → ZMod 2) (A : M₁ → M₂ → ZMod 2) : comb u A = e (u, A) := by
    refine Subtype.ext ?_
    change (∑ T : rest, u T • monomial (ZMod 2) T.1.1) +
        ∑ T₁ : M₁, ∑ T₂ : M₂, A T₁ T₂ • monomial (ZMod 2) (pairToSet hk hr T₁ T₂).1 =
      ∑ T : M_all, e2 (e1 (u, A)) T • monomial (ZMod 2) T.1
    have hrew : ∑ T : M_all, e2 (e1 (u, A)) T • monomial (ZMod 2) T.1 =
        ∑ s : rest ⊕ (M₁ × M₂), e1 (u, A) s • monomial (ZMod 2) (hsum_equiv s).1 := by
      rw [← Fintype.sum_equiv hsum_equiv]
      intro s
      congr 1
      simp [e2, Equiv.piCongrLeft']
    rw [hrew, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
  refine
    { toFun := fun ⟨u, A⟩ => comb u A
      invFun := e.symm
      left_inv := fun ⟨u, A⟩ => by
        dsimp only
        rw [hcomb_eq]
        exact e.left_inv (u, A)
      right_inv := fun P => by
        dsimp only
        have hstep : (fun x : (rest → ZMod 2) × (M₁ → M₂ → ZMod 2) => comb x.1 x.2) (e.symm P) =
            e (e.symm P) := hcomb_eq _ _
        exact hstep.trans (e.apply_symm_apply P) }

private noncomputable def polyRow {k₁ k₂ r₁ r₂ : ℕ}
    (A : {T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2)
    (x₁ : BitString k₁) : lowDegree (ZMod 2) (Fin k₂) r₂ :=
  ⟨∑ T₁, monomial (ZMod 2) T₁.1 x₁ • ∑ T₂, A T₁ T₂ • monomial (ZMod 2) T₂.1,
    Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun T₂ _ => Submodule.smul_mem _ _ (monomial_mem_lowDegree T₂.2))⟩

private noncomputable def evalRows {k₁ k₂ r₁ r₂ t : ℕ} (xs : Fin t → BitString k₁) :
    ({T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2) →ₗ[ZMod 2]
      (Fin t → lowDegree (ZMod 2) (Fin k₂) r₂) where
  toFun A j := polyRow A (xs j)
  map_add' A₁ A₂ := funext fun j => Subtype.ext <| funext fun x₂ => by
    simp only [polyRow, Pi.add_apply, Submodule.coe_add, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c A := funext fun j => Subtype.ext <| funext fun x₂ => by
    simp only [polyRow, Pi.smul_apply, smul_eq_mul, SetLike.val_smul, Finset.sum_apply,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_congr rfl fun T₂ _ => by ring

private lemma evalRows_surjective {k₁ k₂ r₁ r₂ t : ℕ} (xs : Fin t → BitString k₁)
    (hli : LinearIndependent (ZMod 2) (fun j => evalMonoVec k₁ r₁ (xs j))) :
    Function.Surjective (evalRows (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs) := by
  classical
  let M : Matrix (Fin t) {T : Finset (Fin k₁) // #T ≤ r₁} (ZMod 2) :=
    Matrix.of fun j T₁ => evalMonoVec k₁ r₁ (xs j) T₁
  have hspan_eq : LinearMap.range M.transpose.mulVecLin =
      Submodule.span (ZMod 2) (Set.range fun j => evalMonoVec k₁ r₁ (xs j)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      have hvec : M.transpose.mulVecLin c = ∑ j : Fin t, c j • evalMonoVec k₁ r₁ (xs j) := by
        funext T₁
        simp [Matrix.mulVec, dotProduct, M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hvec]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, funext fun T₁ => ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.transpose_apply,
        Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro hj; exact absurd (Finset.mem_univ _) hj
  have hrank : M.rank = t := by
    have h1 : finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range fun j => evalMonoVec k₁ r₁ (xs j))) = t := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have h2 : M.rank = M.transpose.rank := (Matrix.rank_transpose M).symm
    change M.rank = finrank (ZMod 2) (LinearMap.range M.transpose.mulVecLin) at h2
    rw [hspan_eq, h1] at h2
    exact h2
  have hM_surj : Function.Surjective M.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    change M.rank = finrank (ZMod 2) (Fin t → ZMod 2)
    rw [hrank, Module.finrank_fin_fun]
  intro g
  let coeff (j : Fin t) := (monoEquiv r₂ k₂).symm (g j)
  have hcol : ∀ T₂ : {T : Finset (Fin k₂) // #T ≤ r₂},
      ∃ v : {T : Finset (Fin k₁) // #T ≤ r₁} → ZMod 2, M.mulVecLin v = fun j => coeff j T₂ :=
    fun T₂ => hM_surj (fun j => coeff j T₂)
  choose v_of hv_eq using hcol
  refine ⟨fun T₁ T₂ => v_of T₂ T₁, funext fun j => ?_⟩
  have hgj : g j = monoEquiv r₂ k₂ (coeff j) := ((monoEquiv r₂ k₂).apply_symm_apply (g j)).symm
  rw [hgj]
  refine Subtype.ext <| funext fun x₂ => ?_
  simp only [evalRows, polyRow, LinearMap.coe_mk, AddHom.coe_mk, monoEquiv_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T₂ _ => ?_
  have hrow : ∑ T₁, monomial (ZMod 2) T₁.1 (xs j) * (v_of T₂ T₁ * monomial (ZMod 2) T₂.1 x₂) =
      (∑ T₁, monomial (ZMod 2) T₁.1 (xs j) * v_of T₂ T₁) * monomial (ZMod 2) T₂.1 x₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T₁ _ => by ring
  rw [hrow]
  have heval : ∑ T₁, monomial (ZMod 2) T₁.1 (xs j) * v_of T₂ T₁ = coeff j T₂ := by
    have h0 := congrFun (hv_eq T₂) j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, evalMonoVec_apply] using h0
  rw [heval]

/-! ### Arithmetic Helpers for Induction Step -/

private lemma behl_thresh_ge3 {r k r₂ k₂ : ℕ} (hr₂_pos : 1 ≤ r₂) (h3 : 3 * r₂ ≤ 2 * r)
    (hk : 8192 * r ≤ k) (hk₂_real : (15 : ℝ) / 16 * k ≤ k₂) :
    (2 : ℝ) ^ (-(k₂ : ℝ) / (64 * (r₂ : ℝ))) ≤ (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) / 2 := by
  have hr_pos : 0 < r := by omega
  have hr_r : (r₂ : ℝ) ≤ 2 / 3 * r := by
    have : (3 * r₂ : ℝ) ≤ 2 * r := by exact_mod_cast h3
    linarith
  have hkr : (8192 : ℝ) ≤ (k : ℝ) / (r : ℝ) := (le_div_iff₀ (by positivity)).mpr
    (by exact_mod_cast hk)
  have hdiv : (45 : ℝ) / 32 * ((k : ℝ) / (64 * (r : ℝ))) ≤ (k₂ : ℝ) / (64 * (r₂ : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      (45 : ℝ) / 32 * ((k : ℝ) / (64 * r)) * (64 * r₂)
        = 45 / 32 * (k / r) * r₂ := by field_simp
      _ ≤ 45 / 32 * (k / r) * (2 / 3 * r) := by gcongr
      _ = 15 / 16 * k := by field_simp; ring
      _ ≤ k₂ := hk₂_real
  have hlow : 128 ≤ (k : ℝ) / (64 * (r : ℝ)) := by
    rw [show (k : ℝ) / (64 * (r : ℝ)) = ((k : ℝ) / (r : ℝ)) / 64 by ring]
    linarith
  have hstep : (k : ℝ) / (64 * (r : ℝ)) + 1 ≤ (k₂ : ℝ) / (64 * (r₂ : ℝ)) := by linarith
  rw [show (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) / 2 =
      (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ)) - 1) by
    rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
  rw [neg_div, neg_div]
  linarith

private lemma behl_arith_r2 {k k₁ k₂ t : ℕ} (_hk_sum : k₁ + k₂ = k) (hk_ge : 16384 ≤ k)
    (hk₁_le_real : (k₁ : ℝ) ≤ (k : ℝ) / 16) (hk₂_real : (15 : ℝ) / 16 * k ≤ k₂)
    (ht_ge2 : (k : ℝ) / 32 ≤ t) :
    ((2 ^ k₁ : ℝ) * (1 / (((2 : ℝ) ^ (-(k : ℝ) / (64 * ((2 : ℕ) : ℝ))) / 2) ^ 2 *
        (2 ^ k₂ : ℝ)))) ^ t ≤
      (2 : ℝ) ^ (-((k : ℝ) / (64 * ((2 : ℕ) : ℝ))) ^ 2) := by
  have hk_big2 : (16384 : ℝ) ≤ k := by exact_mod_cast hk_ge
  let η : ℝ := (2 : ℝ) ^ (-(k : ℝ) / (64 * ((2 : ℕ) : ℝ)))
  have hη2 : (η / 2) ^ 2 = (2 : ℝ) ^ (-(k : ℝ) / 64 - 2) := by
    have hhalf : η / 2 = (2 : ℝ) ^ (-(k : ℝ) / 128 - 1) := by
      dsimp only [η]
      rw [Nat.cast_ofNat, div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hhalf, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hp_le : (2 ^ k₁ : ℝ) * (1 / ((η / 2) ^ 2 * (2 ^ k₂ : ℝ))) ≤
      (2 : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [mul_one_div, ← Real.rpow_natCast 2 k₁, ← Real.rpow_natCast 2 k₂, hη2,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    linarith
  have hpow_le : ((2 ^ k₁ : ℝ) * (1 / ((η / 2) ^ 2 * (2 ^ k₂ : ℝ)))) ^ t ≤
      ((2 : ℝ) ^ (-(k : ℝ) / 2)) ^ t :=
    pow_le_pow_left₀ (by positivity) hp_le t
  refine hpow_le.trans ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℝ) / 2)) t,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
  norm_num
  nlinarith

private lemma behl_arith_ge3 {r k r₁ r₂ k₁ k₂ m t : ℕ}
    (hr₁_pos : 1 ≤ r₁) (hr₂_ge2 : 2 ≤ r₂) (hr_sum : r₁ + r₂ = r)
    (hr₁_le : 2 * r₁ ≤ r) (hr₂_le : 3 * r₂ ≤ 2 * r)
    (hk : 8192 * r ≤ k) (hk₁_le_real : (k₁ : ℝ) ≤ (k : ℝ) / 16)
    (hk₂_real : (15 : ℝ) / 16 * k ≤ k₂) (hm_ge : (k : ℝ) / 32 ≤ m)
    (ht_ge : ((m : ℝ) / (r₁ : ℝ)) ^ r₁ ≤ t) :
    ((2 ^ k₁ : ℝ) * (2 : ℝ) ^ (-((k₂ : ℝ) / (64 * (r₂ : ℝ))) ^ r₂)) ^ t ≤
      (2 : ℝ) ^ (-((k : ℝ) / (64 * (r : ℝ))) ^ r) := by
  have hr_pos : 0 < r := by omega
  have hr₂_pos : 1 ≤ r₂ := by omega
  let u : ℝ := (k₂ : ℝ) / (64 * (r₂ : ℝ))
  have hu_ge : 180 ≤ u := by
    have hr_r : (r₂ : ℝ) ≤ 2 / 3 * r := by
      have : (3 * r₂ : ℝ) ≤ 2 * r := by exact_mod_cast hr₂_le
      linarith
    have hk_r : (8192 : ℝ) * r ≤ k := by exact_mod_cast hk
    dsimp only [u]
    rw [le_div_iff₀ (by positivity)]
    calc
      180 * (64 * (r₂ : ℝ)) ≤ 180 * (64 * (2 / 3 * r)) := by gcongr
      _ = 15 / 16 * (8192 * r) := by ring
      _ ≤ 15 / 16 * k := by gcongr
      _ ≤ k₂ := hk₂_real
  have h16r_le : (16 : ℝ) * r₂ ≤ u ^ (r₂ - 1) := by
    have hpow2 : (r₂ : ℝ) ≤ (2 : ℝ) ^ (r₂ - 1) := by
      have hnat : ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ (n - 1) := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ihn =>
          cases n with
          | zero => simp
          | succ q =>
            have := ihn (by omega)
            simp only [Nat.add_sub_cancel] at this ⊢
            rw [pow_succ']
            omega
      exact_mod_cast hnat r₂ hr₂_pos
    have h180 : (16 : ℝ) * (2 : ℝ) ^ (r₂ - 1) ≤ (180 : ℝ) ^ (r₂ - 1) := by
      have h180_pow : (16 : ℝ) * (2 : ℝ) ^ (r₂ - 1) = (32 : ℝ) * (2 : ℝ) ^ (r₂ - 2) := by
        have hexp : r₂ - 1 = (r₂ - 2) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [h180_pow]
      have h180_pow2 : (180 : ℝ) ^ (r₂ - 1) = (180 : ℝ) * (180 : ℝ) ^ (r₂ - 2) := by
        have hexp : r₂ - 1 = (r₂ - 2) + 1 := by omega
        rw [hexp, pow_succ']
      rw [h180_pow2]
      have hp_mono : (2 : ℝ) ^ (r₂ - 2) ≤ (180 : ℝ) ^ (r₂ - 2) :=
        pow_le_pow_left₀ (by positivity) (by norm_num) _
      nlinarith
    have hu_pow : (180 : ℝ) ^ (r₂ - 1) ≤ u ^ (r₂ - 1) :=
      pow_le_pow_left₀ (by positivity) hu_ge _
    nlinarith
  have hk₁_le_half : (k₁ : ℝ) ≤ (1 / 2 : ℝ) * u ^ r₂ := by
    have h2k1 : 2 * (k₁ : ℝ) ≤ 16 * (r₂ : ℝ) * u := by
      have hk_eq_u : (k₂ : ℝ) = 64 * (r₂ : ℝ) * u := by
        dsimp only [u]; field_simp
      have hk_le_k2 : (k : ℝ) ≤ 16 / 15 * k₂ := by linarith
      calc
        2 * (k₁ : ℝ) ≤ (k : ℝ) / 8 := by linarith
        _ ≤ (16 / 15 * k₂) / 8 := by gcongr
        _ = 2 / 15 * (64 * (r₂ : ℝ) * u) := by rw [hk_eq_u]; ring
        _ ≤ 16 * (r₂ : ℝ) * u := by
            have hru : (0 : ℝ) ≤ (r₂ : ℝ) * u := by positivity
            nlinarith
    have hur2 : u ^ r₂ = u ^ (r₂ - 1) * u := by
      have hexp : r₂ = (r₂ - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
    have hmul : 16 * (r₂ : ℝ) * u ≤ u ^ r₂ := by
      rw [hur2]
      exact mul_le_mul_of_nonneg_right h16r_le (by positivity)
    linarith
  have h2k1_p : (2 ^ k₁ : ℝ) * (2 : ℝ) ^ (-u ^ r₂) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * u ^ r₂) := by
    rw [← Real.rpow_natCast 2 k₁, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    linarith
  have hpow_le : ((2 ^ k₁ : ℝ) * (2 : ℝ) ^ (-u ^ r₂)) ^ t ≤
      ((2 : ℝ) ^ (-(1 / 2 : ℝ) * u ^ r₂)) ^ t :=
    pow_le_pow_left₀ (by positivity) h2k1_p t
  refine hpow_le.trans ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ) * u ^ r₂)) t,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
  let w : ℝ := (k : ℝ) / (64 * (r : ℝ))
  have hm_div : 4 * w ≤ (m : ℝ) / (r₁ : ℝ) := by
    have hr₁_half : (r₁ : ℝ) ≤ (r : ℝ) / 2 := by
      have : 2 * (r₁ : ℝ) ≤ r := by exact_mod_cast hr₁_le
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc
      4 * w * (r₁ : ℝ) = (k / (16 * r)) * (r₁ : ℝ) := by dsimp only [w]; ring
      _ ≤ (k / (16 * r)) * ((r : ℝ) / 2) := by gcongr
      _ = (k : ℝ) / 32 := by field_simp; ring
      _ ≤ m := hm_ge
  have hu_div : (45 / 32 : ℝ) * w ≤ u := by
    have hr_r : (r₂ : ℝ) ≤ 2 / 3 * r := by
      have : (3 * r₂ : ℝ) ≤ 2 * r := by exact_mod_cast hr₂_le
      linarith
    dsimp only [u, w]
    rw [le_div_iff₀ (by positivity)]
    calc
      45 / 32 * ((k : ℝ) / (64 * r)) * (64 * r₂) = 45 / 32 * (k / r) * r₂ := by field_simp
      _ ≤ 45 / 32 * (k / r) * (2 / 3 * r) := by gcongr
      _ = 15 / 16 * k := by field_simp; ring
      _ ≤ k₂ := hk₂_real
  have hcomb_exp : w ^ r ≤ (1 / 2 : ℝ) * u ^ r₂ * (t : ℝ) := by
    have h1 : (4 * w) ^ r₁ ≤ (t : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hm_div r₁).trans ht_ge
    have h2 : ((45 / 32 : ℝ) * w) ^ r₂ ≤ u ^ r₂ :=
      pow_le_pow_left₀ (by positivity) hu_div r₂
    have hcoef : (1 : ℝ) ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ r₁ * (45 / 32 : ℝ) ^ r₂ := by
      have hc1 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ r₁ :=
        pow_le_pow_right₀ (by norm_num) hr₁_pos
      have hc2 : (45 / 32 : ℝ) ^ 2 ≤ (45 / 32 : ℝ) ^ r₂ :=
        pow_le_pow_right₀ (by norm_num) hr₂_ge2
      nlinarith
    calc
      w ^ r = w ^ r₁ * w ^ r₂ := by rw [← pow_add, hr_sum]
      _ ≤ ((1 / 2 : ℝ) * (4 : ℝ) ^ r₁ * (45 / 32 : ℝ) ^ r₂) * (w ^ r₁ * w ^ r₂) :=
          le_mul_of_one_le_left (by positivity) hcoef
      _ = (1 / 2 : ℝ) * (((45 / 32 : ℝ) * w) ^ r₂) * ((4 * w) ^ r₁) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (1 / 2 : ℝ) * u ^ r₂ * (t : ℝ) := by gcongr
  linarith

/-! ### Main Theorem: BEHL Bias Concentration -/

/-- **Ben-Eliezer–Hod–Lovett (BEHL) Bias Concentration Theorem**: for all `r ≥ 1`,
`k ≥ 8192 * r`, and any fixed function `h : BitString k → ZMod 2`, the fraction of polynomials
`P ∈ lowDegree (ZMod 2) (Fin k) r` whose sum `h + P` has bias at least `2^(-k / (64 r))`
is at most `2^(-(k / (64 r))^r)`. -/
theorem behl_bias_concentration (r k : ℕ) (hr : 1 ≤ r) (hk : 8192 * r ≤ k)
    (h : BitString k → ZMod 2) [Fintype (lowDegree (ZMod 2) (Fin k) r)] :
    (#(Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin k) r =>
        (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) ≤ |signBias (h + P.1)|) : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) (Fin k) r) : ℝ) ≤
      (2 : ℝ) ^ (-((k : ℝ) / (64 * (r : ℝ))) ^ r) := by
  classical
  induction r using Nat.strong_induction_on generalizing k with
  | ind r ih =>
    by_cases hr1 : r = 1
    · subst hr1
      let η : ℝ := (2 : ℝ) ^ (-(k : ℝ) / (64 * ((1 : ℕ) : ℝ)))
      have hη : 0 < η := by positivity
      have hparseval := card_lowDegree_one_add_bias_ge_le k h hη
      refine hparseval.trans ?_
      have hη2 : η ^ 2 = (2 : ℝ) ^ (-(k : ℝ) / 32) := by
        dsimp only [η]
        simp only [Nat.cast_one, mul_one]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have h2k : (2 ^ k : ℝ) = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      rw [hη2, h2k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), one_div,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
      simp only [Nat.cast_one, mul_one, pow_one]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hr2 : 2 ≤ r := by omega
    let r₁ : ℕ := r / 2
    let r₂ : ℕ := r - r₁
    have hr₁_pos : 1 ≤ r₁ := by omega
    have hr₂_pos : 1 ≤ r₂ := by omega
    have hr₂_lt : r₂ < r := by omega
    have hr_sum : r₁ + r₂ = r := by omega
    let k₁ : ℕ := k / 16
    let k₂ : ℕ := k - k₁
    have hk_sum : k₁ + k₂ = k := by omega
    have hk_ge : 16384 ≤ k := by omega
    let η : ℝ := (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ)))
    have hη_pos : 0 < η := by positivity
    let Rest := {T : {T : Finset (Fin k) // #T ≤ r} //
      T ∉ Finset.univ.image fun p :
          {T : Finset (Fin k₁) // #T ≤ r₁} × {T : Finset (Fin k₂) // #T ≤ r₂} =>
        pairToSet hk_sum hr_sum.le p.1 p.2}
    let U_rest := Rest → ZMod 2
    let U_cross := {T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2
    let eqv := decompEquiv hk_sum hr_sum.le
    change (#(Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin k) r =>
        η ≤ |signBias (h + P.1)|) : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) (Fin k) r) : ℝ) ≤ _
    let polyRest (u : U_rest) : BitString k → ZMod 2 :=
      ∑ T : Rest, u T • monomial (ZMod 2) T.1.1
    let polyCross (A : U_cross) : BitString k → ZMod 2 :=
      ∑ T₁, ∑ T₂, A T₁ T₂ • monomial (ZMod 2) (pairToSet hk_sum hr_sum.le T₁ T₂).1
    have hdecomp_val (u : U_rest) (A : U_cross) :
        (eqv (u, A)).1 = polyRest u + polyCross A := rfl
    have hpoly_split (A : U_cross) (x₁ : BitString k₁) (x₂ : BitString k₂) :
        polyCross A (mergeBits hk_sum x₁ x₂) = (polyRow A x₁).1 x₂ := by
      simp only [polyCross, polyRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun T₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₂ _ => ?_
      rw [monomial_pairToSet]
      ring
    have hcross_bound : ∀ h'' : BitString k → ZMod 2,
        (#(Finset.univ.filter fun A : U_cross => η ≤ |signBias (h'' + polyCross A)|) : ℝ) /
          (Fintype.card U_cross : ℝ) ≤
        (2 : ℝ) ^ (-((k : ℝ) / (64 * (r : ℝ))) ^ r) := by
      intro h''
      let ℓ : ℕ := Nat.ceil ((k : ℝ) / (64 * (r : ℝ))) + 1
      let m : ℕ := k₁ - ℓ
      have hkr_pos : 0 < (k : ℝ) / (64 * (r : ℝ)) := by positivity
      have hℓ_ge : (k : ℝ) / (64 * (r : ℝ)) + 1 ≤ ℓ := by
        have := Nat.le_ceil ((k : ℝ) / (64 * (r : ℝ)))
        push_cast [ℓ]
        linarith
      have hℓ_lt : (ℓ : ℝ) < (k : ℝ) / (64 * (r : ℝ)) + 2 := by
        have := Nat.ceil_lt_add_one hkr_pos.le
        push_cast [ℓ]
        linarith
      have hk₁_real : (k : ℝ) / 16 - 1 < k₁ := by
        have hnat : k < 16 * (k₁ + 1) := by omega
        have : (k : ℝ) < 16 * ((k₁ : ℝ) + 1) := by exact_mod_cast hnat
        linarith
      have hk₁_le_real : (k₁ : ℝ) ≤ (k : ℝ) / 16 := by
        have hnat : 16 * k₁ ≤ k := by omega
        have : 16 * (k₁ : ℝ) ≤ k := by exact_mod_cast hnat
        linarith
      have hk₂_real : (15 : ℝ) / 16 * (k : ℝ) ≤ k₂ := by
        have : (k₂ : ℝ) = (k : ℝ) - k₁ := by
          have hk1_le : k₁ ≤ k := by omega
          have hsub : k₂ = k - k₁ := rfl
          rw [hsub, Nat.cast_sub hk1_le]
        linarith
      have hℓ_le_k₁ : ℓ ≤ k₁ := by
        have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        have hk_r : (16384 : ℝ) ≤ k := by exact_mod_cast hk_ge
        have hkr64 : (k : ℝ) / (64 * r) ≤ (k : ℝ) / 128 := by gcongr; linarith
        have h1 : (ℓ : ℝ) < k₁ := by linarith
        exact (Nat.cast_lt.mp h1).le
      have hm_eq : (m : ℝ) = (k₁ : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓ_le_k₁
      have hm_le : (m : ℝ) ≤ (k₁ : ℝ) - 1 - (k : ℝ) / (64 * (r : ℝ)) := by linarith
      have hm_ge : (k : ℝ) / 32 ≤ m := by
        have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        have hkr2 : (k : ℝ) / (64 * r) ≤ (k : ℝ) / 128 := by gcongr; linarith
        have hk_r : (16384 : ℝ) ≤ k := by exact_mod_cast hk_ge
        linarith
      have hm_ge_two_pow : ∀ A : U_cross, η ≤ |signBias (h'' + polyCross A)| →
          2 ^ m ≤
            #(Finset.univ.filter fun x₁ : BitString k₁ =>
              η / 2 ≤ |signBias fun x₂ : BitString k₂ =>
                (h'' + polyCross A) (mergeBits hk_sum x₁ x₂)|) := by
        intro A hA
        have hS_real := card_filter_row_bias_ge hk_sum (h'' + polyCross A) hη_pos hA
        have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ (η / 2) * (2 ^ k₁ : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 m]
          have hrhs : (η / 2) * (2 ^ k₁ : ℝ) =
              (2 : ℝ) ^ ((k₁ : ℝ) - 1 - (k : ℝ) / (64 * (r : ℝ))) := by
            dsimp only [η]
            rw [← Real.rpow_natCast 2 k₁, div_eq_mul_inv,
              show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          rw [hrhs]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm_le
        have hS_real' : ((2 ^ m : ℕ) : ℝ) ≤ _ := h2m_le.trans hS_real
        exact_mod_cast hS_real'
      let t : ℕ := sumChoose m (r₁ : ℤ)
      let XS : Finset (Fin t → BitString k₁) :=
        Finset.univ.filter fun xs =>
          LinearIndependent (ZMod 2) (fun j => evalMonoVec k₁ r₁ (xs j))
      let badRows (xs : Fin t → BitString k₁) (j : Fin t) :
          Finset (lowDegree (ZMod 2) (Fin k₂) r₂) :=
        let h_j : BitString k₂ → ZMod 2 := fun x₂ => h'' (mergeBits hk_sum (xs j) x₂)
        Finset.univ.filter fun R : lowDegree (ZMod 2) (Fin k₂) r₂ =>
          η / 2 ≤ |signBias (h_j + R.1)|
      have hA_sub : (Finset.univ.filter fun A : U_cross => η ≤ |signBias (h'' + polyCross A)|) ⊆
          XS.biUnion fun xs =>
            Finset.univ.filter fun A : U_cross =>
              ∀ j : Fin t, evalRows (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs A j ∈ badRows xs j := by
        intro A hA
        have hAbias := (Finset.mem_filter.mp hA).2
        let S_A := Finset.univ.filter fun x₁ : BitString k₁ =>
          η / 2 ≤ |signBias fun x₂ : BitString k₂ =>
            (h'' + polyCross A) (mergeBits hk_sum x₁ x₂)|
        obtain ⟨xs, hxs_mem, hxs_li⟩ :=
          exists_linearIndependent_eval_of_card_ge k₁ r₁ m S_A (hm_ge_two_pow A hAbias)
        refine Finset.mem_biUnion.mpr ⟨xs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs_li⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩⟩⟩
        have hj := (Finset.mem_filter.mp (hxs_mem j)).2
        have hfn_eq : (fun x₂ : BitString k₂ => (h'' + polyCross A) (mergeBits hk_sum (xs j) x₂)) =
            (fun x₂ => h'' (mergeBits hk_sum (xs j) x₂)) +
              (evalRows (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs A j).1 := by
          funext x₂
          simp only [Pi.add_apply, evalRows, LinearMap.coe_mk, AddHom.coe_mk, hpoly_split]
        rwa [← hfn_eq]
      let p_bound : ℝ :=
        if r₂ = 1 then 1 / ((η / 2) ^ 2 * (2 ^ k₂ : ℝ))
        else (2 : ℝ) ^ (-((k₂ : ℝ) / (64 * (r₂ : ℝ))) ^ r₂)
      have hp_nonneg : 0 ≤ p_bound := by
        dsimp only [p_bound]
        split_ifs <;> positivity
      have hrow_prob : ∀ (xs : Fin t → BitString k₁) (j : Fin t),
          ((badRows xs j).card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin k₂) r₂) : ℝ) ≤
            p_bound := by
        intro xs j
        dsimp only [badRows, p_bound]
        split_ifs with hr₂_1
        · rw [hr₂_1]
          exact card_lowDegree_one_add_bias_ge_le k₂ _ (by positivity)
        · have hk₂_ih : 8192 * r₂ ≤ k₂ := by
            have h3 : 3 * r₂ ≤ 2 * r := by omega
            have hr_r : (r₂ : ℝ) ≤ 2 / 3 * r := by
              have : (3 * r₂ : ℝ) ≤ 2 * r := by exact_mod_cast h3
              linarith
            have hk_r : (8192 : ℝ) * r ≤ k := by exact_mod_cast hk
            have hreal : (8192 : ℝ) * r₂ ≤ k₂ := by linarith
            exact_mod_cast hreal
          have hih := ih r₂ hr₂_lt k₂ hr₂_pos hk₂_ih (fun x₂ => h'' (mergeBits hk_sum (xs j) x₂))
          have hthresh : (2 : ℝ) ^ (-(k₂ : ℝ) / (64 * (r₂ : ℝ))) ≤ η / 2 :=
            behl_thresh_ge3 hr₂_pos (by omega) hk hk₂_real
          have hcard_sub :
              (Finset.univ.filter fun R : lowDegree (ZMod 2) (Fin k₂) r₂ =>
                η / 2 ≤ |signBias ((fun x₂ => h'' (mergeBits hk_sum (xs j) x₂)) + R.1)|) ⊆
              (Finset.univ.filter fun R : lowDegree (ZMod 2) (Fin k₂) r₂ =>
                (2 : ℝ) ^ (-(k₂ : ℝ) / (64 * (r₂ : ℝ))) ≤
                  |signBias ((fun x₂ => h'' (mergeBits hk_sum (xs j) x₂)) + R.1)|) := by
            intro R hR
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hthresh.trans (Finset.mem_filter.mp hR).2⟩
          have hmono : (#(Finset.univ.filter fun R : lowDegree (ZMod 2) (Fin k₂) r₂ =>
                η / 2 ≤ |signBias ((fun x₂ => h'' (mergeBits hk_sum (xs j) x₂)) + R.1)|) : ℝ) /
              (Fintype.card (lowDegree (ZMod 2) (Fin k₂) r₂) : ℝ) ≤
              (#(Finset.univ.filter fun R : lowDegree (ZMod 2) (Fin k₂) r₂ =>
                (2 : ℝ) ^ (-(k₂ : ℝ) / (64 * (r₂ : ℝ))) ≤
                  |signBias ((fun x₂ => h'' (mergeBits hk_sum (xs j) x₂)) + R.1)|) : ℝ) /
              (Fintype.card (lowDegree (ZMod 2) (Fin k₂) r₂) : ℝ) := by
            gcongr
          exact hmono.trans hih
      have hunion : (#(Finset.univ.filter fun A : U_cross =>
            η ≤ |signBias (h'' + polyCross A)|) : ℝ) / (Fintype.card U_cross : ℝ) ≤
          ((2 ^ k₁ : ℝ) * p_bound) ^ t := by
        have hcard_le : (#(Finset.univ.filter fun A : U_cross =>
              η ≤ |signBias (h'' + polyCross A)|) : ℝ) ≤
            ∑ xs ∈ XS, (#(Finset.univ.filter fun A : U_cross =>
              ∀ j : Fin t, evalRows (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs A j ∈
                badRows xs j) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hA_sub).trans Finset.card_biUnion_le
        have hdiv : (#(Finset.univ.filter fun A : U_cross =>
              η ≤ |signBias (h'' + polyCross A)|) : ℝ) / (Fintype.card U_cross : ℝ) ≤
            ∑ xs ∈ XS, p_bound ^ t := by
          calc
            (#(Finset.univ.filter fun A : U_cross => η ≤ |signBias (h'' + polyCross A)|) : ℝ) /
                (Fintype.card U_cross : ℝ)
              ≤ (∑ xs ∈ XS, (#(Finset.univ.filter fun A : U_cross =>
                  ∀ j : Fin t, evalRows (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs A j ∈
                    badRows xs j) : ℝ)) /
                (Fintype.card U_cross : ℝ) := by gcongr
            _ = ∑ xs ∈ XS, (#(Finset.univ.filter fun A : U_cross =>
                  ∀ j : Fin t, evalRows (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs A j ∈
                    badRows xs j) : ℝ) /
                (Fintype.card U_cross : ℝ) := Finset.sum_div _ _ _
            _ ≤ ∑ xs ∈ XS, p_bound ^ t := by
                refine Finset.sum_le_sum fun xs hxs => ?_
                have hsurj := evalRows_surjective (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs
                  (Finset.mem_filter.mp hxs).2
                rw [fiber_prob_linear_surj
                  (evalRows (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs) hsurj (badRows xs)]
                calc
                  ∏ j : Fin t, ((badRows xs j).card : ℝ) /
                      (Fintype.card (lowDegree (ZMod 2) (Fin k₂) r₂) : ℝ)
                    ≤ ∏ _j : Fin t, p_bound :=
                        Finset.prod_le_prod₀ (fun j _ => by positivity)
                          fun j _ => hrow_prob xs j
                  _ = p_bound ^ t := by simp
        refine hdiv.trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
        have hXS_card : (XS.card : ℝ) ≤ (2 ^ k₁ : ℝ) ^ t := by
          have hsub : XS.card ≤ Fintype.card (Fin t → BitString k₁) := by
            simpa using Finset.card_le_univ XS
          have hft : (Fintype.card (Fin t → BitString k₁) : ℝ) = (2 ^ k₁ : ℝ) ^ t := by
            simp [Fintype.card_bool]
          exact (Nat.cast_le.mpr hsub).trans_eq hft
        exact mul_le_mul_of_nonneg_right hXS_card (pow_nonneg hp_nonneg t)
      refine hunion.trans ?_
      have hr₁_le_m : r₁ ≤ m := by
        have h1 : (r₁ : ℝ) ≤ r / 2 := by
          have : 2 * r₁ ≤ r := by omega
          have : 2 * (r₁ : ℝ) ≤ r := by exact_mod_cast this
          linarith
        have h2 : (8192 : ℝ) * r ≤ k := by exact_mod_cast hk
        have h3 : (r₁ : ℝ) ≤ m := by linarith
        exact_mod_cast h3
      have ht_ge : ((m : ℝ) / (r₁ : ℝ)) ^ r₁ ≤ t := by
        have hchoose_le : m.choose r₁ ≤ t := by
          dsimp only [t]
          rw [sumChoose_eq]
          simp only [show ¬(r₁ : ℤ) < 0 from by omega, ↓reduceIte, Int.toNat_natCast]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_self r₁))
        exact (div_pow_le_choose hr₁_le_m hr₁_pos).trans (by exact_mod_cast hchoose_le)
      by_cases hr₂_1 : r₂ = 1
      · have hr_eq2 : r = 2 := by omega
        subst hr_eq2
        have hr₁_eq1 : r₁ = 1 := rfl
        have ht_ge2 : (k : ℝ) / 32 ≤ t := by
          have : ((m : ℝ) / (r₁ : ℝ)) ^ 1 ≤ t := ht_ge
          rw [pow_one, hr₁_eq1, Nat.cast_one, div_one] at this
          linarith
        dsimp only [p_bound, η]
        simp only [hr₂_1, ↓reduceIte]
        exact behl_arith_r2 hk_sum hk_ge hk₁_le_real hk₂_real ht_ge2
      · have hr₂_ge2 : 2 ≤ r₂ := by omega
        dsimp only [p_bound]
        simp only [hr₂_1, ↓reduceIte]
        exact behl_arith_ge3 hr₁_pos hr₂_ge2 hr_sum (by omega) (by omega) hk hk₁_le_real
          hk₂_real hm_ge ht_ge
    have hcard_eq : Fintype.card (lowDegree (ZMod 2) (Fin k) r) =
        Fintype.card U_rest * Fintype.card U_cross := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr eqv.symm
    have hfilter_eq :
        #(Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin k) r =>
            η ≤ |signBias (h + P.1)|) =
          ∑ u : U_rest, #(Finset.univ.filter fun A : U_cross =>
            η ≤ |signBias ((h + polyRest u) + polyCross A)|) := by
      have hpart : #(Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin k) r =>
            η ≤ |signBias (h + P.1)|) =
          #(Finset.univ.filter fun p : U_rest × U_cross =>
            η ≤ |signBias ((h + polyRest p.1) + polyCross p.2)|) := by
        refine Finset.card_nbij (fun P => eqv.symm P) ?_ ?_ ?_
        · intro P hP
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
          have hPe : (eqv (eqv.symm P)).1 = P.1 := congrArg Subtype.val (eqv.apply_symm_apply P)
          rw [hdecomp_val] at hPe
          rwa [add_assoc, hPe]
        · intro a _ b _ heq; exact eqv.symm.injective heq
        · intro ⟨u, A⟩ hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨eqv (u, A), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
            eqv.symm_apply_apply _⟩
          rw [hdecomp_val, ← add_assoc]
          exact hp
      rw [hpart]
      have hbi : (Finset.univ.filter fun p : U_rest × U_cross =>
            η ≤ |signBias ((h + polyRest p.1) + polyCross p.2)|) =
          (Finset.univ : Finset U_rest).biUnion fun u =>
            (Finset.univ.filter fun A : U_cross =>
              η ≤ |signBias ((h + polyRest u) + polyCross A)|).map
              ⟨fun A => (u, A), fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
        ext ⟨u, A⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        exact ⟨fun hmem => ⟨u, A, hmem, rfl⟩, fun ⟨u', A', hmem, heq⟩ => by
          rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact hmem⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => Finset.card_map _
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨u, A⟩ h1 h2
        obtain ⟨_, _, h1e⟩ := Finset.mem_map.mp h1
        obtain ⟨_, _, h2e⟩ := Finset.mem_map.mp h2
        exact hne ((Prod.ext_iff.mp h1e).1.trans (Prod.ext_iff.mp h2e).1.symm)
    rw [hfilter_eq, hcard_eq, Nat.cast_sum, Nat.cast_mul]
    have hUrest_pos : (0 : ℝ) < (Fintype.card U_rest : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    calc
      (∑ u : U_rest, (#(Finset.univ.filter fun A : U_cross =>
            η ≤ |signBias ((h + polyRest u) + polyCross A)|) : ℝ)) /
          ((Fintype.card U_rest : ℝ) * (Fintype.card U_cross : ℝ))
        = (∑ u : U_rest, (#(Finset.univ.filter fun A : U_cross =>
            η ≤ |signBias ((h + polyRest u) + polyCross A)|) : ℝ) /
            (Fintype.card U_cross : ℝ)) / (Fintype.card U_rest : ℝ) := by
          rw [Finset.sum_div, Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [div_div, mul_comm (Fintype.card U_rest : ℝ) (Fintype.card U_cross : ℝ)]
      _ ≤ (∑ _u : U_rest, (2 : ℝ) ^ (-((k : ℝ) / (64 * (r : ℝ))) ^ r)) /
            (Fintype.card U_rest : ℝ) := by
          gcongr with u
          exact hcross_bound (h + polyRest u)
      _ = ((Fintype.card U_rest : ℝ) * (2 : ℝ) ^ (-((k : ℝ) / (64 * (r : ℝ))) ^ r)) /
            (Fintype.card U_rest : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 : ℝ) ^ (-((k : ℝ) / (64 * (r : ℝ))) ^ r) :=
          mul_div_cancel_left₀ _ hUrest_pos.ne'

end CslibFrontier.Foundations.BooleanAnalysis.LowDegree

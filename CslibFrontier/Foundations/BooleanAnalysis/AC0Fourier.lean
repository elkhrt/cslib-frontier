module

public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.DecisionTree.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Restriction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier `L₁` Bounds for Decision Trees and Constant-Depth `AC⁰` Circuits

Establishes the level-`k` Fourier `L₁` norm (`fourierL1Level`) of decision trees
(`fourierL1Level_decisionTree_le`) and unbounded fan-in constant-depth Boolean circuits
(`fourierL1Level_circuit_le`, `fourierL1Level_two_circuit_le`) directly from Håstad's switching
lemma (`Cslib.Circuits.Boolean.Unbounded.two_pow_mul_card_filter_exists_not_shallow_le`) and
Fourier restriction identities (`Cslib.BitString.fourierCoeff_expect_piecewise`).

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.fourierL1Level`: level-`k` Fourier `L₁` norm
  `∑_{|S| = k} |f̂(S)|`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.fourierL1Level_decisionTree_le`:
  `L_{1, k}(g ∘ t.eval) ≤ (t.depth).choose k` for every `[-1, 1]`-valued `g`.
* `CslibFrontier.Foundations.BooleanAnalysis.fourierL1Level_le_sqrt_choose`:
  Parseval + Cauchy–Schwarz bound `L_{1, k}(f) ≤ √(n.choose k)` for `[-1, 1]`-valued `f`.
* `CslibFrontier.Foundations.BooleanAnalysis.fourierL1Level_two_circuit_le`:
  unconditional level-2 Fourier `L₁` bound
  `L_{1, 2}(C) ≤ 8 * (16 * s + 1) ^ (2 * C.depth) * (s ^ 2 + 1)` with
  `s = max 2 (Nat.log 2 (C.size * n + 1) + 2)`.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

/-! ### Level-`k` Fourier `L₁` Norm and Parseval Bound -/

/-- The level-`k` Fourier `L₁` norm `∑_{|S| = k} |f̂(S)|` of a real function on `{0, 1}^ι`. -/
@[expose] noncomputable def fourierL1Level {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.powersetCard k, |Cslib.BitString.fourierCoeff f S|

theorem fourierL1Level_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (k : ℕ) : 0 ≤ fourierL1Level f k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Level-0 Fourier `L₁` norm is `|f̂(∅)|`. -/
theorem fourierL1Level_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : fourierL1Level f 0 = |Cslib.BitString.fourierCoeff f ∅| := by
  simp [fourierL1Level]

/-- Universal Cauchy–Schwarz + Parseval bound: for any `f : (ι → Bool) → [-1, 1]`,
`L_{1, k}(f) ≤ √((|ι|).choose k)`. -/
theorem fourierL1Level_le_sqrt_choose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (hf : ∀ x, |f x| ≤ 1) (k : ℕ) :
    fourierL1Level f k ≤ Real.sqrt ((Fintype.card ι).choose k : ℝ) := by
  have hsq : fourierL1Level f k ^ 2 ≤ ((Fintype.card ι).choose k : ℝ) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι).powersetCard k)
      (f := fun S => |Cslib.BitString.fourierCoeff f S|)
    have hcard : ((Finset.univ : Finset ι).powersetCard k).card = (Fintype.card ι).choose k := by
      rw [Finset.card_powersetCard, Finset.card_univ]
    have hparseval : (∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
        |Cslib.BitString.fourierCoeff f S| ^ 2) ≤ 1 := by
      simp_rw [sq_abs]
      exact Cslib.BitString.sum_fourierCoeff_sq_le_one_of_abs_le_one hf _
    calc fourierL1Level f k ^ 2
        ≤ (((Finset.univ : Finset ι).powersetCard k).card : ℝ) *
            ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
              |Cslib.BitString.fourierCoeff f S| ^ 2 := hcs
      _ ≤ (((Finset.univ : Finset ι).powersetCard k).card : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hparseval (Nat.cast_nonneg _)
      _ = ((Fintype.card ι).choose k : ℝ) := by rw [mul_one, hcard]
  exact Real.le_sqrt_of_sq_le hsq

/-! ### Level-`k` Fourier `L₁` Bound for Decision Trees -/

/-- If `f` does not depend on coordinate `i`, then `f̂(S) = 0` whenever `i ∈ S`. -/
private theorem fourierCoeff_eq_zero_of_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {i : ι} (hind : ∀ x b, f (Function.update x i b) = f x)
    {S : Finset ι} (hi : i ∈ S) : Cslib.BitString.fourierCoeff f S = 0 := by
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun x => Function.update x i (!x i)
      invFun := fun x => Function.update x i (!x i)
      left_inv := fun x => by
        funext j; by_cases h : j = i <;> simp [h]
      right_inv := fun x => by
        funext j; by_cases h : j = i <;> simp [h] }
  have hneg : Cslib.BitString.fourierCoeff f S = -Cslib.BitString.fourierCoeff f S := by
    unfold Cslib.BitString.fourierCoeff
    rw [Finset.expect_eq_sum_div_card, ← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    rw [← Equiv.sum_comp flip]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [flip, Equiv.coe_fn_mk]
    rw [hind x (!x i), Cslib.BitString.chi_update_of_mem hi,
      show chi ℝ S x = (-1 : ℝ) ^ (x i).toNat * chi ℝ (S.erase i) x by
        have h := Cslib.BitString.chi_update_of_mem (R := ℝ) hi x (x i)
        simpa [Function.update_eq_self] using h]
    cases x i <;> simp
  linarith

/-- **Decision-tree level-`k` Fourier `L₁` bound**: for every decision tree `t` and every
`[-1, 1]`-valued readout `g`, `L_{1, k}(g ∘ t.eval) ≤ (t.depth).choose k`. -/
theorem fourierL1Level_decisionTree_le {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (g : β → ℝ) (hg : ∀ b, |g b| ≤ 1) (t : DecisionTree ι β) (k : ℕ) :
    fourierL1Level (fun x => g (t.eval x)) k ≤ (t.depth.choose k : ℝ) := by
  suffices h : ∀ d : ℕ, ∀ (t : DecisionTree ι β), t.depth ≤ d → ∀ k : ℕ,
      fourierL1Level (fun x => g (t.eval x)) k ≤ (d.choose k : ℝ) from
    h t.depth t le_rfl k
  intro d
  induction d with
  | zero =>
    intro t hd k
    cases t with
    | leaf b =>
      cases k with
      | zero =>
        rw [fourierL1Level_zero, Nat.choose_zero_right, Nat.cast_one]
        simpa [Cslib.BitString.fourierCoeff, Finset.expect_const] using hg b
      | succ k =>
        rw [Nat.choose_zero_succ, Nat.cast_zero, fourierL1Level]
        refine le_of_eq (Finset.sum_eq_zero fun S hS => ?_)
        have hne : S ≠ ∅ := by
          intro h0; have := (Finset.mem_powersetCard.mp hS).2; simp [h0] at this
        have hcoeff : Cslib.BitString.fourierCoeff (fun _ : ι → Bool => g b) S = 0 := by
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          exact fourierCoeff_eq_zero_of_indep (fun _ _ => rfl) hi
        simp [hcoeff]
    | node i t₀ t₁ =>
      simp only [DecisionTree.depth_node] at hd; omega
  | succ d ih =>
    intro t hd k
    cases t with
    | leaf b =>
      cases k with
      | zero =>
        rw [fourierL1Level_zero, Nat.choose_zero_right, Nat.cast_one]
        simpa [Cslib.BitString.fourierCoeff, Finset.expect_const] using hg b
      | succ k =>
        have h0 : fourierL1Level (fun _ : ι → Bool => g b) (k + 1) = 0 := by
          rw [fourierL1Level]
          refine Finset.sum_eq_zero fun S hS => ?_
          have hne : S ≠ ∅ := by
            intro h0; have := (Finset.mem_powersetCard.mp hS).2; simp [h0] at this
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hcoeff : Cslib.BitString.fourierCoeff (fun _ : ι → Bool => g b) S = 0 :=
            fourierCoeff_eq_zero_of_indep (fun _ _ => rfl) hi
          simp [hcoeff]
        simp only [DecisionTree.eval_leaf]
        rw [h0]; positivity
    | node i t₀ t₁ =>
      simp only [DecisionTree.depth_node] at hd
      let t₀' := t₀.restrict (Function.update PartialAssignment.empty i (some false))
      let t₁' := t₁.restrict (Function.update PartialAssignment.empty i (some true))
      have hd₀ : t₀'.depth ≤ d := (DecisionTree.depth_restrict_le _ _).trans (by omega)
      have hd₁ : t₁'.depth ≤ d := (DecisionTree.depth_restrict_le _ _).trans (by omega)
      have heval_eq : (fun x => g ((DecisionTree.node i t₀ t₁).eval x)) =
          fun x => g ((DecisionTree.node i t₀' t₁').eval x) := by
        funext x
        simp only [DecisionTree.eval_node, t₀', t₁', DecisionTree.eval_restrict,
          PartialAssignment.fill_update_empty]
        cases hx : x i
        · simp [show Function.update x i false = x by rw [Function.update_eq_self_iff, hx]]
        · simp [show Function.update x i true = x by rw [Function.update_eq_self_iff, hx]]
      have hind₀ : ∀ x b, g (t₀'.eval (Function.update x i b)) = g (t₀'.eval x) := fun x b => by
        dsimp only [t₀']
        rw [DecisionTree.eval_restrict, DecisionTree.eval_restrict,
          PartialAssignment.fill_update_of_ne_none (by simp)]
      have hind₁ : ∀ x b, g (t₁'.eval (Function.update x i b)) = g (t₁'.eval x) := fun x b => by
        dsimp only [t₁']
        rw [DecisionTree.eval_restrict, DecisionTree.eval_restrict,
          PartialAssignment.fill_update_of_ne_none (by simp)]
      rw [heval_eq]
      cases k with
      | zero =>
        rw [fourierL1Level_zero, Nat.choose_zero_right, Nat.cast_one]
        calc |Cslib.BitString.fourierCoeff (fun x => g ((DecisionTree.node i t₀' t₁').eval x)) ∅|
            ≤ Finset.univ.expect (fun x => |g ((DecisionTree.node i t₀' t₁').eval x)|) :=
              Cslib.BitString.abs_fourierCoeff_le_expect_abs _ _
          _ ≤ Finset.univ.expect (fun _ : ι → Bool => (1 : ℝ)) := by
              simp only [Finset.expect_eq_sum_div_card]
              exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hg _) (by positivity)
          _ = 1 := Finset.expect_const Finset.univ_nonempty 1
      | succ k =>
        rw [fourierL1Level, ← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.powersetCard (k + 1)) (fun S => i ∈ S)]
        have hnotMem : (∑ S ∈ (Finset.univ.powersetCard (k + 1)).filter (fun S => i ∉ S),
            |Cslib.BitString.fourierCoeff (fun x => g ((DecisionTree.node i t₀' t₁').eval x)) S|) ≤
            (d.choose (k + 1) : ℝ) := by
          have hterm (S : Finset ι) (hi : i ∉ S) :
              |Cslib.BitString.fourierCoeff
                (fun x => g ((DecisionTree.node i t₀' t₁').eval x)) S| ≤
              (|Cslib.BitString.fourierCoeff (fun x => g (t₀'.eval x)) S| +
               |Cslib.BitString.fourierCoeff (fun x => g (t₁'.eval x)) S|) / 2 := by
            rw [DecisionTree.fourierCoeff_eval_node]
            have him : i ∈ symmDiff {i} S := by simp [Finset.mem_symmDiff, hi]
            rw [fourierCoeff_eq_zero_of_indep hind₀ him, fourierCoeff_eq_zero_of_indep hind₁ him,
              sub_self, zero_div, add_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
          calc _ ≤ ∑ S ∈ (Finset.univ.powersetCard (k + 1)).filter (fun S => i ∉ S),
                  (|Cslib.BitString.fourierCoeff (fun x => g (t₀'.eval x)) S| +
                   |Cslib.BitString.fourierCoeff (fun x => g (t₁'.eval x)) S|) / 2 :=
                Finset.sum_le_sum fun S hS => hterm S (Finset.mem_filter.mp hS).2
            _ ≤ ∑ S ∈ Finset.univ.powersetCard (k + 1),
                  (|Cslib.BitString.fourierCoeff (fun x => g (t₀'.eval x)) S| +
                   |Cslib.BitString.fourierCoeff (fun x => g (t₁'.eval x)) S|) / 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => by positivity
            _ = (fourierL1Level (fun x => g (t₀'.eval x)) (k + 1) +
                 fourierL1Level (fun x => g (t₁'.eval x)) (k + 1)) / 2 := by
                rw [← Finset.sum_div, Finset.sum_add_distrib]; rfl
            _ ≤ ((d.choose (k + 1) : ℝ) + (d.choose (k + 1) : ℝ)) / 2 :=
                div_le_div_of_nonneg_right (add_le_add (ih t₀' hd₀ (k + 1)) (ih t₁' hd₁ (k + 1)))
                  (by norm_num)
            _ = (d.choose (k + 1) : ℝ) := by ring
        have hmem : (∑ S ∈ (Finset.univ.powersetCard (k + 1)).filter (fun S => i ∈ S),
            |Cslib.BitString.fourierCoeff (fun x => g ((DecisionTree.node i t₀' t₁').eval x)) S|) ≤
            (d.choose k : ℝ) := by
          have hterm (S : Finset ι) (hi : i ∈ S) :
              |Cslib.BitString.fourierCoeff
                (fun x => g ((DecisionTree.node i t₀' t₁').eval x)) S| ≤
              (|Cslib.BitString.fourierCoeff (fun x => g (t₀'.eval x)) (S.erase i)| +
               |Cslib.BitString.fourierCoeff (fun x => g (t₁'.eval x)) (S.erase i)|) / 2 := by
            rw [DecisionTree.fourierCoeff_eval_node,
              fourierCoeff_eq_zero_of_indep hind₀ hi, fourierCoeff_eq_zero_of_indep hind₁ hi,
              add_zero, zero_div, zero_add]
            have hsd : symmDiff {i} S = S.erase i := by
              ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]
            rw [hsd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
          have hinj : ∑ S ∈ (Finset.univ.powersetCard (k + 1)).filter (fun S => i ∈ S),
              (|Cslib.BitString.fourierCoeff (fun x => g (t₀'.eval x)) (S.erase i)| +
               |Cslib.BitString.fourierCoeff (fun x => g (t₁'.eval x)) (S.erase i)|) / 2 ≤
              ∑ T ∈ Finset.univ.powersetCard k,
                (|Cslib.BitString.fourierCoeff (fun x => g (t₀'.eval x)) T| +
                 |Cslib.BitString.fourierCoeff (fun x => g (t₁'.eval x)) T|) / 2 := by
            let f_term (T : Finset ι) : ℝ :=
              (|Cslib.BitString.fourierCoeff (fun x => g (t₀'.eval x)) T| +
               |Cslib.BitString.fourierCoeff (fun x => g (t₁'.eval x)) T|) / 2
            have heq_img : ∑ S ∈ (Finset.univ.powersetCard (k + 1)).filter (fun S => i ∈ S),
                f_term (S.erase i) =
                ∑ T ∈ ((Finset.univ.powersetCard (k + 1)).filter (fun S => i ∈ S)).image
                  (fun S => S.erase i), f_term T := by
              symm
              refine Finset.sum_image fun S₁ h₁ S₂ h₂ heq => ?_
              have hi₁ := (Finset.mem_filter.mp h₁).2
              have hi₂ := (Finset.mem_filter.mp h₂).2
              rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
            have hsub : ((Finset.univ.powersetCard (k + 1)).filter (fun S => i ∈ S)).image
                (fun S => S.erase i) ⊆ Finset.univ.powersetCard k := by
              intro T hT
              obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
              obtain ⟨hSp, hiS⟩ := Finset.mem_filter.mp hS
              have hScard := (Finset.mem_powersetCard.mp hSp).2
              exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
                rw [Finset.card_erase_of_mem hiS, hScard]; omega⟩
            exact (le_of_eq heq_img).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ => by dsimp only [f_term]; positivity)
          calc _ ≤ ∑ S ∈ (Finset.univ.powersetCard (k + 1)).filter (fun S => i ∈ S),
                  (|Cslib.BitString.fourierCoeff (fun x => g (t₀'.eval x)) (S.erase i)| +
                   |Cslib.BitString.fourierCoeff (fun x => g (t₁'.eval x)) (S.erase i)|) / 2 :=
                Finset.sum_le_sum fun S hS => hterm S (Finset.mem_filter.mp hS).2
            _ ≤ ∑ T ∈ Finset.univ.powersetCard k,
                  (|Cslib.BitString.fourierCoeff (fun x => g (t₀'.eval x)) T| +
                   |Cslib.BitString.fourierCoeff (fun x => g (t₁'.eval x)) T|) / 2 := hinj
            _ = (fourierL1Level (fun x => g (t₀'.eval x)) k +
                 fourierL1Level (fun x => g (t₁'.eval x)) k) / 2 := by
                rw [← Finset.sum_div, Finset.sum_add_distrib]; rfl
            _ ≤ ((d.choose k : ℝ) + (d.choose k : ℝ)) / 2 :=
                div_le_div_of_nonneg_right (add_le_add (ih t₀' hd₀ k) (ih t₁' hd₁ k)) (by norm_num)
            _ = (d.choose k : ℝ) := by ring
        have hchoose :
            ((d + 1).choose (k + 1) : ℝ) = (d.choose k : ℝ) + (d.choose (k + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ d k
        linarith

/-! ### Averaging Fourier Coefficients over Uniform Partial Assignments -/

/-- For every `ℓ ≤ n` and every `S` of size `k ≤ ℓ`, averaging `f̂_ρ(S)` over all partial
assignments `ρ ∈ withFree (Fin n) ℓ` scales `f̂(S)` by `ℓ.choose k / n.choose k`. -/
theorem sum_withFree_fourierCoeff {n ℓ k : ℕ} (hℓn : ℓ ≤ n) (hkℓ : k ≤ ℓ)
    (f : BitString n → ℝ) {S : Finset (Fin n)} (hS : #S = k) :
    ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
      Cslib.BitString.fourierCoeff (fun x => f (ρ.fill x)) S =
      ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ) *
        ((ℓ.choose k : ℝ) / (n.choose k : ℝ)) * Cslib.BitString.fourierCoeff f S := by
  -- Fiber-counting identity: each `ρ ∈ withFree (Fin n) ℓ` arises as `outside J z` for
  -- `2 ^ ℓ` pairs `(J, z)` with `#J = ℓ` and `z : BitString n`.
  have hfiber :
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
        ∑ z : BitString n,
          Cslib.BitString.fourierCoeff (fun x => f ((PartialAssignment.outside J z).fill x)) S =
      (2 : ℝ) ^ ℓ * ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
        Cslib.BitString.fourierCoeff (fun x => f (ρ.fill x)) S := by
    rw [← Finset.sum_product']
    have hmap : ∀ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard ℓ) ×ˢ
        (Finset.univ : Finset (BitString n)),
        PartialAssignment.outside p.1 p.2 ∈ PartialAssignment.withFree (Fin n) ℓ := by
      intro ⟨J, z⟩ hp
      rw [PartialAssignment.mem_withFree, PartialAssignment.free_outside]
      exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hfree : #ρ.free = ℓ := PartialAssignment.mem_withFree.mp hρ
    have hconst : ∑ p ∈ (((Finset.univ : Finset (Fin n)).powersetCard ℓ) ×ˢ
          (Finset.univ : Finset (BitString n))).filter
            (fun p => PartialAssignment.outside p.1 p.2 = ρ),
          Cslib.BitString.fourierCoeff (fun x => f ((PartialAssignment.outside p.1 p.2).fill x)) S =
        ((((Finset.univ : Finset (Fin n)).powersetCard ℓ) ×ˢ
          (Finset.univ : Finset (BitString n))).filter
            (fun p => PartialAssignment.outside p.1 p.2 = ρ)).card *
          Cslib.BitString.fourierCoeff (fun x => f (ρ.fill x)) S := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hconst]
    congr 1
    -- Cardinality of the fiber equals `2 ^ ℓ`: `J = ρ.free`, `z` agrees with `ρ` outside `ρ.free`.
    have hcard_eq : ((((Finset.univ : Finset (Fin n)).powersetCard ℓ) ×ˢ
        (Finset.univ : Finset (BitString n))).filter
          (fun p => PartialAssignment.outside p.1 p.2 = ρ)).card = 2 ^ ℓ := by
      let fib := (((Finset.univ : Finset (Fin n)).powersetCard ℓ) ×ˢ
        (Finset.univ : Finset (BitString n))).filter
          (fun p => PartialAssignment.outside p.1 p.2 = ρ)
      have hbij : fib.card = (Finset.univ : Finset (ρ.free → Bool)).card := by
        refine Finset.card_bij (fun p _ => fun i : ρ.free => p.2 i.1) (fun _ _ => Finset.mem_univ _)
          ?_ ?_
        · intro ⟨J₁, z₁⟩ h₁ ⟨J₂, z₂⟩ h₂ heq
          have he₁ := (Finset.mem_filter.mp h₁).2
          have he₂ := (Finset.mem_filter.mp h₂).2
          have hJ₁ : J₁ = ρ.free := by rw [← he₁, PartialAssignment.free_outside]
          have hJ₂ : J₂ = ρ.free := by rw [← he₂, PartialAssignment.free_outside]
          refine Prod.ext (hJ₁.trans hJ₂.symm) (funext fun i => ?_)
          by_cases hi : i ∈ ρ.free
          · exact congrFun heq ⟨i, hi⟩
          · have h1 := congrFun he₁ i
            have h2 := congrFun he₂ i
            simp only [PartialAssignment.outside, hJ₁, hJ₂, ite_eq_right hi] at h1 h2
            exact Option.some.inj (h1.trans h2.symm)
        · intro g _
          let z : BitString n := fun i =>
            if hi : i ∈ ρ.free then g ⟨i, hi⟩ else (ρ i).getD false
          refine ⟨(ρ.free, z), ?_, funext fun ⟨i, hi⟩ => by dsimp only [z]; rw [dite_eq_left hi]⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hfree⟩, Finset.mem_univ _⟩, ?_⟩
          funext i
          by_cases hi : i ∈ ρ.free
          · simp [PartialAssignment.outside, hi, (PartialAssignment.mem_free.mp hi).symm]
          · have hne : ρ i ≠ none := fun h => hi (PartialAssignment.mem_free.mpr h)
            obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
            simp [PartialAssignment.outside, hi, z, hb]
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hfree]
    rw [hcard_eq, Nat.cast_pow, Nat.cast_ofNat]
  -- Evaluate the LHS using `fourierCoeff_expect_piecewise`.
  have hlhs :
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
        ∑ z : BitString n,
          Cslib.BitString.fourierCoeff (fun x => f ((PartialAssignment.outside J z).fill x)) S =
      (2 : ℝ) ^ n * ((n - k).choose (ℓ - k) : ℝ) * Cslib.BitString.fourierCoeff f S := by
    have hinner (J : Finset (Fin n)) :
        ∑ z : BitString n,
          Cslib.BitString.fourierCoeff (fun x => f ((PartialAssignment.outside J z).fill x)) S =
        (2 : ℝ) ^ n * (if S ⊆ J then Cslib.BitString.fourierCoeff f S else 0) := by
      have hexp : Finset.univ.expect (fun z : BitString n =>
            Cslib.BitString.fourierCoeff (fun x => f (J.piecewise x z)) S) =
          if S ⊆ J then Cslib.BitString.fourierCoeff f S else 0 := by
        rw [← Cslib.BitString.fourierCoeff_expect_piecewise]
        unfold Cslib.BitString.fourierCoeff
        simp only [Finset.expect_eq_sum_div_card]
        congr 1
        simp only [← Finset.sum_div, div_mul_eq_mul_div, Finset.sum_mul]
        exact congrArg (· / ((Finset.univ : Finset (BitString n)).card : ℝ)) Finset.sum_comm
      simp only [PartialAssignment.fill_outside]
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, div_eq_iff (by positivity)] at hexp
      linarith
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcnt : (((Finset.univ : Finset (Fin n)).powersetCard ℓ).filter (fun J => S ⊆ J)).card =
        (n - k).choose (ℓ - k) := by
      have hbij : (((Finset.univ : Finset (Fin n)).powersetCard ℓ).filter (fun J => S ⊆ J)).card =
          (Sᶜ.powersetCard (ℓ - k)).card := by
        refine Finset.card_bij (fun J _ => J \ S)
          (fun J hJ => by
            obtain ⟨hJ1, hSJ⟩ := Finset.mem_filter.mp hJ
            have hJlen := (Finset.mem_powersetCard.mp hJ1).2
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_compl_iff_disjoint_left.mpr
              disjoint_sdiff_self_right, by rw [Finset.card_sdiff_of_subset hSJ, hJlen, hS]⟩)
          (fun J₁ h₁ J₂ h₂ heq => by
            have h1 := (Finset.mem_filter.mp h₁).2
            have h2 := (Finset.mem_filter.mp h₂).2
            rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq])
          (fun T hT => by
            obtain ⟨hTc, hTlen⟩ := Finset.mem_powersetCard.mp hT
            have hdisj : Disjoint T S := Finset.subset_compl_iff_disjoint_right.mp hTc
            refine ⟨T ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hTlen, hS]; omega⟩,
              Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩)
      rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hS]
    rw [hcnt, mul_assoc]
  -- Combine `hfiber` and `hlhs` with `card_withFree` and `Nat.choose_mul`.
  have hcardW : ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ) =
      (n.choose ℓ : ℝ) * (2 : ℝ) ^ (n - ℓ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    push_cast; rfl
  have hcomb : (n.choose ℓ : ℝ) * (ℓ.choose k : ℝ) =
      (n.choose k : ℝ) * ((n - k).choose (ℓ - k) : ℝ) := by
    exact_mod_cast @Nat.choose_mul n ℓ k hkℓ
  have hnk_pos : (0 : ℝ) < (n.choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hkℓ.trans hℓn))
  have hpow : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (n - ℓ) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hℓn]
  have h2l_ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  rw [hcardW]
  have heq1 : (2 : ℝ) ^ ℓ * ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
      Cslib.BitString.fourierCoeff (fun x => f (ρ.fill x)) S =
      (2 : ℝ) ^ n * ((n - k).choose (ℓ - k) : ℝ) * Cslib.BitString.fourierCoeff f S :=
    hfiber.symm.trans hlhs
  apply mul_left_cancel₀ h2l_ne
  rw [heq1]
  field_simp [hnk_pos.ne']
  calc (2 : ℝ) ^ n * ((n - k).choose (ℓ - k) : ℝ) *
        Cslib.BitString.fourierCoeff f S * (n.choose k : ℝ)
      = (2 : ℝ) ^ n * ((n.choose k : ℝ) * ((n - k).choose (ℓ - k) : ℝ)) *
          Cslib.BitString.fourierCoeff f S := by ring
    _ = (2 : ℝ) ^ n * ((n.choose ℓ : ℝ) * (ℓ.choose k : ℝ)) *
          Cslib.BitString.fourierCoeff f S := by rw [hcomb]
    _ = Cslib.BitString.fourierCoeff f S * (2 : ℝ) ^ ℓ * (n.choose ℓ : ℝ) *
          (2 : ℝ) ^ (n - ℓ) * (ℓ.choose k : ℝ) := by rw [← hpow]; ring

/-! ### Level-`k` and Level-2 Fourier `L₁` Bounds for `AC⁰` Circuits -/

/-- **General level-`k` Fourier `L₁` bound for unbounded fan-in circuits** via Håstad's switching
lemma (`two_pow_mul_card_filter_exists_not_shallow_le`). -/
theorem fourierL1Level_circuit_le {n : ℕ} (C : Circuit Unbounded.signature n 1)
    {s k : ℕ} (hs : 2 ≤ s) (hn : s * (16 * s + 1) ^ C.depth ≤ n)
    (hk : k ≤ n / (16 * s + 1) ^ C.depth) :
    let f : BitString n → ℝ := fun x => signVal ((C.eval Unbounded.interpretation x) 0)
    let ℓ := n / (16 * s + 1) ^ C.depth
    ((ℓ.choose k : ℝ) / (n.choose k : ℝ)) * fourierL1Level f k ≤
      ((s - 1).choose k : ℝ) + ((C.size : ℝ) / (2 : ℝ) ^ s) * Real.sqrt (n.choose k : ℝ) := by
  intro f ℓ
  have hℓn : ℓ ≤ n := Nat.div_le_self _ _
  have hW_pos : 0 < (PartialAssignment.withFree (Fin n) ℓ).card := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hℓn) (by positivity)
  have hWR_pos : (0 : ℝ) < (PartialAssignment.withFree (Fin n) ℓ).card :=
    Nat.cast_pos.mpr hW_pos
  have havg : ((ℓ.choose k : ℝ) / (n.choose k : ℝ)) * fourierL1Level f k ≤
      ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ)⁻¹ *
        ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
          fourierL1Level (fun x => f (ρ.fill x)) k := by
    rw [fourierL1Level, Finset.mul_sum, Finset.mul_sum]
    have hsw : (∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
          ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ)⁻¹ *
            fourierL1Level (fun x => f (ρ.fill x)) k) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ)⁻¹ *
            ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
              |Cslib.BitString.fourierCoeff (fun x => f (ρ.fill x)) S| := by
      simp only [fourierL1Level, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsw]
    refine Finset.sum_le_sum fun S hS => ?_
    have hScard : #S = k := (Finset.mem_powersetCard.mp hS).2
    have hsum_eq := sum_withFree_fourierCoeff hℓn hk f hScard
    have hscale : ((ℓ.choose k : ℝ) / (n.choose k : ℝ)) * |Cslib.BitString.fourierCoeff f S| =
        |((PartialAssignment.withFree (Fin n) ℓ).card : ℝ)⁻¹ *
          ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
            Cslib.BitString.fourierCoeff (fun x => f (ρ.fill x)) S| := by
      rw [hsum_eq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hWR_pos.ne', one_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (ℓ.choose k : ℝ) / (n.choose k : ℝ))]
    rw [hscale, abs_mul, abs_of_pos (inv_pos.mpr hWR_pos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  -- Split `withFree` into shallow (`Good`) and deep (`Bad`) restrictions.
  let Bad := (PartialAssignment.withFree (Fin n) ℓ).filter fun ρ =>
    ∃ g, C.program.depths g ≤ C.depth ∧
      ¬ Shallow s ρ fun x => C.program.eval Unbounded.interpretation x g
  have hbad_card : (Bad.card : ℝ) ≤ ((C.size : ℝ) / (2 : ℝ) ^ s) *
      ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ) := by
    have hnat := Unbounded.two_pow_mul_card_filter_exists_not_shallow_le
      (p := C.program) hs hn C.depth le_rfl
    have hG : (#{g | C.program.depths g ≤ C.depth} : ℕ) ≤ C.size := by
      simpa [Circuit.size] using Finset.card_filter_le Finset.univ
        (fun g => C.program.depths g ≤ C.depth)
    have hnat2 : 2 ^ s * Bad.card ≤ C.size * (PartialAssignment.withFree (Fin n) ℓ).card :=
      hnat.trans (Nat.mul_le_mul_right _ hG)
    have hR : (2 : ℝ) ^ s * (Bad.card : ℝ) ≤
        (C.size : ℝ) * ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ) := by
      exact_mod_cast hnat2
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ s)]
    exact hR
  have hgood_bound (ρ : PartialAssignment (Fin n)) (hρ : ρ ∈ PartialAssignment.withFree (Fin n) ℓ)
      (hnb : ρ ∉ Bad) :
      fourierL1Level (fun x => f (ρ.fill x)) k ≤ ((s - 1).choose k : ℝ) := by
    have hall : ∀ g, C.program.depths g ≤ C.depth →
        Shallow s ρ fun x => C.program.eval Unbounded.interpretation x g := by
      intro g hg; by_contra hdeep
      exact hnb (Finset.mem_filter.mpr ⟨hρ, g, hg, hdeep⟩)
    have hout : Shallow s ρ fun x => (C.eval Unbounded.interpretation x) 0 :=
      Unbounded.shallow_output hs hall
    obtain ⟨t, ht, hd⟩ := hout.exists_tree
    have hfeq : (fun x => f (ρ.fill x)) = fun x => signVal (t.eval x) :=
      funext fun x => by simp [f, ht]
    rw [hfeq]
    have h1 := fourierL1Level_decisionTree_le signVal (fun b => by simp) t k
    have h2 : t.depth.choose k ≤ (s - 1).choose k := Nat.choose_le_choose k (by omega)
    exact h1.trans (by exact_mod_cast h2)
  have hbad_bound (ρ : PartialAssignment (Fin n)) :
      fourierL1Level (fun x => f (ρ.fill x)) k ≤ Real.sqrt (n.choose k : ℝ) := by
    simpa [Fintype.card_fin] using fourierL1Level_le_sqrt_choose (fun x => f (ρ.fill x))
      (fun x => by simp [f]) k
  refine havg.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (PartialAssignment.withFree (Fin n) ℓ) (· ∈ Bad),
    mul_add]
  have hbad_part : ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ)⁻¹ *
      ∑ ρ ∈ (PartialAssignment.withFree (Fin n) ℓ).filter (· ∈ Bad),
        fourierL1Level (fun x => f (ρ.fill x)) k ≤
      ((C.size : ℝ) / (2 : ℝ) ^ s) * Real.sqrt (n.choose k : ℝ) := calc
    _ ≤ ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ)⁻¹ *
          ∑ _ρ ∈ (PartialAssignment.withFree (Fin n) ℓ).filter (· ∈ Bad),
            Real.sqrt (n.choose k : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ => hbad_bound ρ) (by positivity)
    _ = ((Bad.card : ℝ) / ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ)) *
          Real.sqrt (n.choose k : ℝ) := by
          have hflt : (PartialAssignment.withFree (Fin n) ℓ).filter (· ∈ Bad) = Bad := by
            ext ρ; simp [Bad]
          rw [hflt, Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul, mul_assoc]
    _ ≤ ((C.size : ℝ) / (2 : ℝ) ^ s) * Real.sqrt (n.choose k : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          rw [div_le_iff₀ hWR_pos]
          exact hbad_card
  have hgood_part : ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ)⁻¹ *
      ∑ ρ ∈ (PartialAssignment.withFree (Fin n) ℓ).filter (· ∉ Bad),
        fourierL1Level (fun x => f (ρ.fill x)) k ≤ ((s - 1).choose k : ℝ) := calc
    _ ≤ ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ)⁻¹ *
          ∑ _ρ ∈ (PartialAssignment.withFree (Fin n) ℓ).filter (· ∉ Bad),
            ((s - 1).choose k : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ hρ =>
            hgood_bound ρ (Finset.mem_filter.mp hρ).1 (Finset.mem_filter.mp hρ).2) (by positivity)
    _ ≤ ((PartialAssignment.withFree (Fin n) ℓ).card : ℝ)⁻¹ *
          ∑ _ρ ∈ PartialAssignment.withFree (Fin n) ℓ, ((s - 1).choose k : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => by positivity) (by positivity)
    _ = ((s - 1).choose k : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hWR_pos.ne', one_mul]
  linarith

/-- **Unconditional level-2 Fourier `L₁` bound for `AC⁰` circuits**: for EVERY `n` and EVERY
unbounded fan-in circuit `C : Circuit Unbounded.signature n 1`, with
`s = max 2 (Nat.log 2 (C.size * n + 1) + 2)`,
`L_{1, 2}(C) ≤ 8 * (16 * s + 1) ^ (2 * C.depth) * (s ^ 2 + 1)`. -/
theorem fourierL1Level_two_circuit_le {n : ℕ} (C : Circuit Unbounded.signature n 1) :
    let s := max 2 (Nat.log 2 (C.size * n + 1) + 2)
    fourierL1Level (fun x => signVal ((C.eval Unbounded.interpretation x) 0)) 2 ≤
      8 * ((16 * s + 1 : ℝ) ^ (2 * C.depth)) * ((s : ℝ) ^ 2 + 1) := by
  intro s
  let f : BitString n → ℝ := fun x => signVal ((C.eval Unbounded.interpretation x) 0)
  have hs2 : 2 ≤ s := le_max_left _ _
  have hs_pow : C.size * n + 1 ≤ 2 ^ s := by
    have h1 : C.size * n + 1 < 2 ^ (Nat.log 2 (C.size * n + 1) + 1) :=
      Nat.lt_pow_succ_log_self one_lt_two _
    have h2 : Nat.log 2 (C.size * n + 1) + 1 ≤ s :=
      (Nat.le_succ _).trans (le_max_right _ _)
    exact h1.le.trans (Nat.pow_le_pow_right (by omega) h2)
  have hsqrt_le : Real.sqrt (n.choose 2 : ℝ) ≤ (n : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, ?_⟩
    have hnat : n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    rw [sq]; exact_mod_cast hnat
  by_cases hn : s * (16 * s + 1) ^ C.depth ≤ n
  · set B := (16 * s + 1) ^ C.depth
    set ℓ := n / B
    have hB_pos : 0 < B := pow_pos (by omega) _
    have hsℓ : s ≤ ℓ := (Nat.le_div_iff_mul_le hB_pos).mpr hn
    have h2ℓ : 2 ≤ ℓ := hs2.trans hsℓ
    have h2n : 2 ≤ n := h2ℓ.trans (Nat.div_le_self _ _)
    have hmain := fourierL1Level_circuit_le C hs2 hn h2ℓ
    -- Upper bound RHS of `hmain` by `s ^ 2 + 1`.
    have hchoose_s : ((s - 1).choose 2 : ℝ) ≤ (s : ℝ) ^ 2 := by
      have h1 : (s - 1).choose 2 ≤ s * s := by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ _).trans
          (Nat.mul_le_mul (Nat.sub_le s 1) ((Nat.sub_le (s - 1) 1).trans (Nat.sub_le s 1)))
      rw [sq]; exact_mod_cast h1
    have hbad_le1 : ((C.size : ℝ) / (2 : ℝ) ^ s) * Real.sqrt (n.choose 2 : ℝ) ≤ 1 := by
      have h1 : (C.size : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ s := by
        have : C.size * n ≤ 2 ^ s := by omega
        exact_mod_cast this
      calc ((C.size : ℝ) / (2 : ℝ) ^ s) * Real.sqrt (n.choose 2 : ℝ)
          ≤ ((C.size : ℝ) / (2 : ℝ) ^ s) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = ((C.size : ℝ) * (n : ℝ)) / (2 : ℝ) ^ s := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr h1
    have hrhs : ((ℓ.choose 2 : ℝ) / (n.choose 2 : ℝ)) * fourierL1Level f 2 ≤ (s : ℝ) ^ 2 + 1 := by
      linarith
    -- Lower bound `(ℓ.choose 2) / (n.choose 2) ≥ 1 / (8 * B ^ 2)`.
    have hn_le_2ℓB : n ≤ 2 * ℓ * B := by
      have hdiv : B * ℓ + n % B = n := Nat.div_add_mod n B
      have hmod := Nat.mod_lt n hB_pos
      have hℓ1 : 1 ≤ ℓ := by omega
      have hmul : B ≤ ℓ * B := Nat.le_mul_of_pos_left B hℓ1
      nlinarith
    have hratio : (n.choose 2 : ℝ) ≤ 8 * (B : ℝ) ^ 2 * (ℓ.choose 2 : ℝ) := by
      have h1 : n * (n - 1) ≤ 8 * B ^ 2 * (ℓ * (ℓ - 1)) := by
        have h2 : ℓ ≤ 2 * (ℓ - 1) := by omega
        have h3 : n - 1 ≤ n := Nat.sub_le _ _
        have h4 : n * (n - 1) ≤ (2 * ℓ * B) * (2 * ℓ * B) :=
          Nat.mul_le_mul hn_le_2ℓB (h3.trans hn_le_2ℓB)
        have h5 : (2 * ℓ * B) * (2 * ℓ * B) = 4 * B ^ 2 * (ℓ * ℓ) := by ring
        have h6 : ℓ * ℓ ≤ ℓ * (2 * (ℓ - 1)) := Nat.mul_le_mul_left ℓ h2
        nlinarith
      have heven_n : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      have heven_ℓ : 2 ∣ ℓ * (ℓ - 1) := Nat.even_mul_pred_self ℓ |>.two_dvd
      have hnat : n.choose 2 ≤ 8 * B ^ 2 * ℓ.choose 2 := by
        rw [Nat.choose_two_right, Nat.choose_two_right]
        obtain ⟨an, han⟩ := heven_n
        obtain ⟨aℓ, haℓ⟩ := heven_ℓ
        rw [han, haℓ, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
        rw [han, haℓ] at h1
        exact Nat.le_of_mul_le_mul_left (by nlinarith : 2 * an ≤ 2 * (8 * B ^ 2 * aℓ)) (by omega)
      exact_mod_cast hnat
    have hℓc_pos : (0 : ℝ) < (ℓ.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2ℓ)
    have hnc_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2n)
    have hinv : (n.choose 2 : ℝ) / (ℓ.choose 2 : ℝ) ≤ 8 * (B : ℝ) ^ 2 :=
      (div_le_iff₀ hℓc_pos).mpr hratio
    have hBsq : (B : ℝ) ^ 2 = (16 * s + 1 : ℝ) ^ (2 * C.depth) := by
      dsimp only [B]; push_cast; rw [mul_comm 2 C.depth, pow_mul]
    calc fourierL1Level f 2
        = ((n.choose 2 : ℝ) / (ℓ.choose 2 : ℝ)) *
            (((ℓ.choose 2 : ℝ) / (n.choose 2 : ℝ)) * fourierL1Level f 2) := by
            field_simp [hℓc_pos.ne', hnc_pos.ne']
      _ ≤ (8 * (B : ℝ) ^ 2) * ((s : ℝ) ^ 2 + 1) :=
            mul_le_mul hinv hrhs (mul_nonneg (by positivity) (fourierL1Level_nonneg f 2))
              (by positivity)
      _ = 8 * ((16 * s + 1 : ℝ) ^ (2 * C.depth)) * ((s : ℝ) ^ 2 + 1) := by rw [hBsq]
  · push Not at hn
    have h1 : fourierL1Level f 2 ≤ (n : ℝ) := by
      have h0 := fourierL1Level_le_sqrt_choose f (fun _ => by simp [f]) 2
      rw [Fintype.card_fin] at h0
      exact h0.trans hsqrt_le
    have h2 : (n : ℝ) ≤ (s : ℝ) * (16 * s + 1 : ℝ) ^ C.depth := by exact_mod_cast hn.le
    have hpow_le : (16 * s + 1 : ℝ) ^ C.depth ≤ (16 * s + 1 : ℝ) ^ (2 * C.depth) :=
      pow_le_pow_right₀ (by have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith) (by omega)
    have hs_le : (s : ℝ) ≤ 8 * ((s : ℝ) ^ 2 + 1) := by
      have : (2 : ℝ) ≤ s := by exact_mod_cast hs2
      nlinarith
    calc fourierL1Level f 2 ≤ (n : ℝ) := h1
      _ ≤ (s : ℝ) * (16 * s + 1 : ℝ) ^ C.depth := h2
      _ ≤ (8 * ((s : ℝ) ^ 2 + 1)) * (16 * s + 1 : ℝ) ^ (2 * C.depth) :=
            mul_le_mul hs_le hpow_le (by positivity) (by positivity)
      _ = 8 * ((16 * s + 1 : ℝ) ^ (2 * C.depth)) * ((s : ℝ) ^ 2 + 1) := by ring

/-- **Restriction-invariant level-2 Fourier `L₁` bound for `AC⁰` circuits**:
restricting an `AC⁰` circuit `C` by ANY partial assignment `ρ` preserves the same `AC⁰` level-2
Fourier `L₁` bound up to `size + 2` and `depth + 1`. -/
theorem fourierL1Level_two_circuit_restrict_le {n : ℕ} (C : Circuit Unbounded.signature n 1)
    (ρ : PartialAssignment (Fin n)) :
    let s := max 2 (Nat.log 2 ((C.size + 2) * n + 1) + 2)
    fourierL1Level (fun x => signVal ((C.eval Unbounded.interpretation (ρ.fill x)) 0)) 2 ≤
      8 * ((16 * s + 1 : ℝ) ^ (2 * (C.depth + 1))) * ((s : ℝ) ^ 2 + 1) := by
  intro s
  let C' : Circuit Unbounded.signature n 1 := C.comp (Unbounded.restrictCircuit ρ)
  have hev : (fun x => signVal ((C.eval Unbounded.interpretation (ρ.fill x)) 0)) =
      fun x => signVal ((C'.eval Unbounded.interpretation x) 0) := by
    funext x
    simp [C', Circuit.eval_comp, Unbounded.eval_restrictCircuit]
  rw [hev]
  have hsz : C'.size ≤ C.size + 2 := by
    simp only [C', Circuit.size_comp, Unbounded.size_restrictCircuit]; omega
  have hdp : C'.depth ≤ C.depth + 1 := by
    calc C'.depth ≤ C.depth + (Unbounded.restrictCircuit ρ).depth := Circuit.depth_comp_le _ _
      _ ≤ C.depth + 1 := Nat.add_le_add_left (Unbounded.depth_restrictCircuit_le ρ) _
  let s' := max 2 (Nat.log 2 (C'.size * n + 1) + 2)
  have hs'le : s' ≤ s := max_le_max_left 2 (Nat.add_le_add_right
    (Nat.log_mono_right (Nat.add_le_add_right (Nat.mul_le_mul_right n hsz) 1)) 2)
  have hmain := fourierL1Level_two_circuit_le C'
  refine hmain.trans ?_
  have hsR : (s' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs'le
  have hbase : (16 * (s' : ℝ) + 1) ≤ (16 * (s : ℝ) + 1) := by linarith
  have hpow : (16 * (s' : ℝ) + 1) ^ (2 * C'.depth) ≤ (16 * (s : ℝ) + 1) ^ (2 * (C.depth + 1)) :=
    (pow_le_pow_left₀ (by positivity) hbase _).trans
      (pow_le_pow_right₀ (by have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith) (by omega))
  have hsq : (s' : ℝ) ^ 2 + 1 ≤ (s : ℝ) ^ 2 + 1 := by nlinarith
  have h1 := mul_le_mul hpow hsq (by positivity) (by positivity)
  linarith

end CslibFrontier.Foundations.BooleanAnalysis

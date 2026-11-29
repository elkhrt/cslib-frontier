module

public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities

/-!
# Talagrand's Convex-Distance Inequality on the Boolean Hypercube

This module formalizes uniform probabilities, weighted Hamming and subset-distribution distances,
Talagrand's convex distance `d_Tal(x, A)`, Talagrand's convex-distance concentration inequality,
and its `ℓ_∞`-weighted distance corollaries on the Boolean hypercube `{0, 1}^N` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `unifProb`, `unifProbPred`: uniform probability of subsets and predicates on `{0, 1}^N`.
- `hammingDiff`, `distW`, `distWSet`, `hitProb`, `marginalWeight`, `distD`, `distDSet`:
  weighted Hamming and subset-distribution distances on `{0, 1}^N`.
- `talagrandDist`: Talagrand's convex distance `d_Tal(x, A)` on `{0, 1}^N`.

## Main results

- `talagrand_exp_moment` & `talagrand_convex_distance_inequality`: Talagrand's convex-distance
  inequality on `{0, 1}^N`.
- `talagrand_linf` & `talagrand_linf_min`: `ℓ_∞`-weighted distance concentration corollaries.
-/

public section

namespace CslibFrontier.Probability.Concentration

open scoped BigOperators
open Finset

/-! ### Uniform Probability and Weighted Distances on `{0, 1}^N` -/

/-- Uniform probability of a finset `A ⊆ {0, 1}^N`, written as a real number. -/
noncomputable def unifProb {N : ℕ} (A : Finset (Fin N → Bool)) : ℝ :=
  (A.card : ℝ) / (Fintype.card (Fin N → Bool) : ℝ)

lemma unifProb_eq_card_div {N : ℕ} (A : Finset (Fin N → Bool)) :
    unifProb A = (A.card : ℝ) / (Fintype.card (Fin N → Bool) : ℝ) := by rfl

/-- Uniform probability of a predicate `P` on `{0, 1}^N`, avoiding `[DecidablePred]` clutter
in downstream theorem signatures. -/
noncomputable def unifProbPred {N : ℕ} (P : (Fin N → Bool) → Prop) : ℝ :=
  by classical exact unifProb (Finset.univ.filter P)

lemma unifProbPred_eq_unifProb {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P] :
    unifProbPred P = unifProb (Finset.univ.filter P) := by
  classical
  unfold unifProbPred
  congr 1
  ext x
  simp

lemma unifProb_eq_unifProbPred {N : ℕ} (A : Finset (Fin N → Bool)) :
    unifProb A = unifProbPred (fun x ↦ x ∈ A) := by
  rw [unifProbPred_eq_unifProb]
  congr 1
  ext x
  simp

lemma unifProb_eq_expect {N : ℕ} (A : Finset (Fin N → Bool)) :
    unifProb A = 𝔼 x : Fin N → Bool, (if x ∈ A then (1 : ℝ) else 0) := by
  classical
  rw [Finset.expect_eq_sum_div_card]
  simp [unifProb]

lemma unifProbPred_eq_expect {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P] :
    unifProbPred P = 𝔼 x : Fin N → Bool, (if P x then (1 : ℝ) else 0) := by
  rw [unifProbPred_eq_unifProb, unifProb_eq_expect]
  refine Finset.expect_congr rfl fun x _ ↦ by simp

lemma unifProb_nonneg {N : ℕ} (A : Finset (Fin N → Bool)) : 0 ≤ unifProb A := by
  unfold unifProb; positivity

lemma unifProbPred_nonneg {N : ℕ} (P : (Fin N → Bool) → Prop) : 0 ≤ unifProbPred P := by
  classical
  rw [unifProbPred_eq_unifProb]
  exact unifProb_nonneg _

lemma unifProb_le_one {N : ℕ} (A : Finset (Fin N → Bool)) : unifProb A ≤ 1 := by
  unfold unifProb
  have hpos : (0 : ℝ) < Fintype.card (Fin N → Bool) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_le_univ A

lemma unifProbPred_le_one {N : ℕ} (P : (Fin N → Bool) → Prop) : unifProbPred P ≤ 1 := by
  classical
  rw [unifProbPred_eq_unifProb]
  exact unifProb_le_one _

@[simp] lemma unifProb_empty {N : ℕ} : unifProb (∅ : Finset (Fin N → Bool)) = 0 := by
  simp [unifProb]

@[simp] lemma unifProb_univ {N : ℕ} : unifProb (Finset.univ : Finset (Fin N → Bool)) = 1 := by
  unfold unifProb
  simp

lemma unifProb_mono {N : ℕ} {A B : Finset (Fin N → Bool)} (h : A ⊆ B) :
    unifProb A ≤ unifProb B := by
  unfold unifProb
  gcongr

lemma unifProbPred_mono {N : ℕ} {P Q : (Fin N → Bool) → Prop} (h : ∀ x, P x → Q x) :
    unifProbPred P ≤ unifProbPred Q := by
  classical
  rw [unifProbPred_eq_unifProb, unifProbPred_eq_unifProb]
  exact unifProb_mono fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx

lemma unifProb_union_le {N : ℕ} (A B : Finset (Fin N → Bool)) :
    unifProb (A ∪ B) ≤ unifProb A + unifProb B := by
  classical
  unfold unifProb
  rw [← add_div]
  gcongr
  exact_mod_cast Finset.card_union_le A B

lemma unifProbPred_or_le {N : ℕ} (P Q : (Fin N → Bool) → Prop) :
    unifProbPred (fun x ↦ P x ∨ Q x) ≤ unifProbPred P + unifProbPred Q := by
  classical
  rw [unifProbPred_eq_unifProb, unifProbPred_eq_unifProb, unifProbPred_eq_unifProb]
  have hsub : (Finset.univ.filter fun x ↦ P x ∨ Q x) ⊆
      (Finset.univ.filter P) ∪ (Finset.univ.filter Q) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact hx
  exact (unifProb_mono hsub).trans (unifProb_union_le _ _)

lemma unifProb_biUnion_le {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Fin N → Bool)) :
    unifProb (s.biUnion f) ≤ ∑ i ∈ s, unifProb (f i) := by
  classical
  unfold unifProb
  rw [← Finset.sum_div]
  gcongr
  exact_mod_cast Finset.card_biUnion_le

lemma unifProbPred_exists_le {N : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → (Fin N → Bool) → Prop) :
    unifProbPred (fun x ↦ ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, unifProbPred (P i) := by
  classical
  rw [unifProbPred_eq_unifProb]
  have hsub : (Finset.univ.filter fun x ↦ ∃ i ∈ s, P i x) ⊆
      s.biUnion (fun i ↦ Finset.univ.filter (P i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  refine (unifProb_mono hsub).trans ((unifProb_biUnion_le s _).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ ↦ (unifProbPred_eq_unifProb (P i)).symm

lemma unifProb_compl {N : ℕ} (A : Finset (Fin N → Bool)) :
    unifProb Aᶜ = 1 - unifProb A := by
  classical
  unfold unifProb
  have hpos : (Fintype.card (Fin N → Bool) : ℝ) ≠ 0 := by positivity
  have hcard : (Aᶜ.card : ℝ) + (A.card : ℝ) = Fintype.card (Fin N → Bool) := by
    exact_mod_cast Finset.card_compl_add_card A
  field_simp [hpos]
  linarith

lemma unifProbPred_not {N : ℕ} (P : (Fin N → Bool) → Prop) :
    unifProbPred (fun x ↦ ¬ P x) = 1 - unifProbPred P := by
  classical
  rw [unifProbPred_eq_unifProb, unifProbPred_eq_unifProb, ← unifProb_compl]
  congr 1
  ext x
  simp

lemma unifProb_pos_iff {N : ℕ} {A : Finset (Fin N → Bool)} :
    0 < unifProb A ↔ A.Nonempty := by
  unfold unifProb
  have hpos : (0 : ℝ) < Fintype.card (Fin N → Bool) := by positivity
  rw [div_pos_iff_of_pos_right hpos, Nat.cast_pos, Finset.card_pos]

lemma unifProbPred_markov {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha : 0 < a) :
    unifProbPred (fun x ↦ a ≤ f x) ≤ (𝔼 x, f x) / a := by
  classical
  rw [le_div_iff₀ ha, unifProbPred_eq_expect, Finset.expect_mul]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  split_ifs with h
  · simpa using h
  · simpa using hf x

/-- Coordinates where two bitstrings `x, y ∈ {0, 1}^N` differ (`Δ(x, y)`). -/
def hammingDiff {N : ℕ} (x y : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ x i ≠ y i

lemma mem_hammingDiff {N : ℕ} {x y : Fin N → Bool} {i : Fin N} :
    i ∈ hammingDiff x y ↔ x i ≠ y i := by
  simp [hammingDiff]

lemma hammingDiff_comm {N : ℕ} (x y : Fin N → Bool) :
    hammingDiff x y = hammingDiff y x := by
  ext i; simp [hammingDiff, ne_comm]

@[simp] lemma hammingDiff_self {N : ℕ} (x : Fin N → Bool) : hammingDiff x x = ∅ := by
  ext i; simp [hammingDiff]

/-- Weighted Hamming distance `dist_w(x, y) = ∑_{i ∈ Δ(x, y)} w_i`. -/
def distW {N : ℕ} (w : Fin N → ℝ) (x y : Fin N → Bool) : ℝ :=
  ∑ i ∈ hammingDiff x y, w i

lemma distW_eq_sum {N : ℕ} (w : Fin N → ℝ) (x y : Fin N → Bool) :
    distW w x y = ∑ i ∈ hammingDiff x y, w i := by rfl

lemma distW_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : Fin N → Bool) :
    0 ≤ distW w x y :=
  Finset.sum_nonneg fun i _ ↦ hw i

lemma distW_comm {N : ℕ} (w : Fin N → ℝ) (x y : Fin N → Bool) :
    distW w x y = distW w y x := by
  simp [distW, hammingDiff_comm]

@[simp] lemma distW_self {N : ℕ} (w : Fin N → ℝ) (x : Fin N → Bool) :
    distW w x x = 0 := by
  simp [distW]

lemma distW_smul {N : ℕ} (c : ℝ) (w : Fin N → ℝ) (x y : Fin N → Bool) :
    distW (fun i ↦ c * w i) x y = c * distW w x y := by
  simp [distW, Finset.mul_sum]

lemma distW_triangle {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y z : Fin N → Bool) : distW w x z ≤ distW w x y + distW w y z := by
  have hsub : hammingDiff x z ⊆ hammingDiff x y ∪ hammingDiff y z := by
    intro i hi
    simp only [mem_hammingDiff, Finset.mem_union] at hi ⊢
    by_contra h
    push Not at h
    exact hi (h.1.trans h.2)
  have hunion : ∑ i ∈ hammingDiff x y ∪ hammingDiff y z, w i ≤ distW w x y + distW w y z := by
    have h := Finset.sum_union_inter (s₁ := hammingDiff x y) (s₂ := hammingDiff y z) (f := w)
    have hinter : 0 ≤ ∑ i ∈ hammingDiff x y ∩ hammingDiff y z, w i :=
      Finset.sum_nonneg fun i _ ↦ hw i
    unfold distW
    linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hw i).trans hunion

/-- Weighted Hamming distance from `x` to a finite set `A ⊆ {0, 1}^N`, defaulting to `0` on `∅`. -/
noncomputable def distWSet {N : ℕ} (w : Fin N → ℝ) (x : Fin N → Bool)
    (A : Finset (Fin N → Bool)) : ℝ :=
  if h : A.Nonempty then A.inf' h (fun y ↦ distW w x y) else 0

lemma distWSet_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin N → Bool)
    (A : Finset (Fin N → Bool)) : 0 ≤ distWSet w x A := by
  unfold distWSet
  split_ifs with h
  · exact Finset.le_inf' h _ fun y _ ↦ distW_nonneg hw x y
  · exact le_rfl

lemma distWSet_le_distW {N : ℕ} (w : Fin N → ℝ) (x : Fin N → Bool)
    {A : Finset (Fin N → Bool)} {y : Fin N → Bool} (hy : y ∈ A) :
    distWSet w x A ≤ distW w x y := by
  have hne : A.Nonempty := ⟨y, hy⟩
  simp only [distWSet, hne, ↓reduceDIte]
  exact Finset.inf'_le _ hy

lemma le_distWSet_iff {N : ℕ} (w : Fin N → ℝ) (x : Fin N → Bool)
    {A : Finset (Fin N → Bool)} (hA : A.Nonempty) {c : ℝ} :
    c ≤ distWSet w x A ↔ ∀ y ∈ A, c ≤ distW w x y := by
  simp [distWSet, hA, Finset.le_inf'_iff]

lemma distWSet_smul {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (w : Fin N → ℝ) (x : Fin N → Bool)
    (A : Finset (Fin N → Bool)) :
    distWSet (fun i ↦ c * w i) x A = c * distWSet w x A := by
  unfold distWSet
  split_ifs with h
  · apply le_antisymm
    · obtain ⟨y, hyA, hy⟩ := Finset.exists_mem_eq_inf' h (fun y ↦ distW w x y)
      calc A.inf' h (fun y ↦ distW (fun i ↦ c * w i) x y)
          ≤ distW (fun i ↦ c * w i) x y := Finset.inf'_le _ hyA
        _ = c * distW w x y := distW_smul c w x y
        _ = c * A.inf' h (fun y ↦ distW w x y) := by rw [hy]
    · refine Finset.le_inf' h _ fun y hy ↦ ?_
      rw [distW_smul]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hy) hc
  · simp

lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (D : PMF α) :
    ∑ a : α, (D a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top D a]
  have hsum : ∑ a : α, D a = 1 := (hasSum_fintype (fun a ↦ D a)).unique D.2
  simp [hsum]

/-- Probability that a subset drawn from `D` intersects a target set `T`. -/
noncomputable def hitProb {N : ℕ} (D : PMF (Finset (Fin N))) (T : Finset (Fin N)) : ℝ :=
  ∑ S : Finset (Fin N), if (S ∩ T).Nonempty then (D S).toReal else 0

lemma hitProb_eq_sum {N : ℕ} (D : PMF (Finset (Fin N))) (T : Finset (Fin N)) :
    hitProb D T = ∑ S : Finset (Fin N), if (S ∩ T).Nonempty then (D S).toReal else 0 := by rfl

lemma hitProb_nonneg {N : ℕ} (D : PMF (Finset (Fin N))) (T : Finset (Fin N)) :
    0 ≤ hitProb D T :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

lemma hitProb_le_one {N : ℕ} (D : PMF (Finset (Fin N))) (T : Finset (Fin N)) :
    hitProb D T ≤ 1 := by
  calc hitProb D T
      ≤ ∑ S : Finset (Fin N), (D S).toReal :=
        Finset.sum_le_sum fun S _ ↦ by split_ifs <;> simp
    _ = 1 := pmf_sum_toReal_eq_one D

lemma hitProb_mono {N : ℕ} (D : PMF (Finset (Fin N))) {T₁ T₂ : Finset (Fin N)}
    (h : T₁ ⊆ T₂) : hitProb D T₁ ≤ hitProb D T₂ := by
  refine Finset.sum_le_sum fun S _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    exact h2 (h1.mono (Finset.inter_subset_inter_left h))
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

@[simp] lemma hitProb_empty {N : ℕ} (D : PMF (Finset (Fin N))) :
    hitProb D ∅ = 0 := by
  simp [hitProb]

lemma hitProb_union_le {N : ℕ} (D : PMF (Finset (Fin N))) (T₁ T₂ : Finset (Fin N)) :
    hitProb D (T₁ ∪ T₂) ≤ hitProb D T₁ + hitProb D T₂ := by
  unfold hitProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  by_cases h1 : (S ∩ T₁).Nonempty <;> by_cases h2 : (S ∩ T₂).Nonempty
  · have hu : (S ∩ (T₁ ∪ T₂)).Nonempty := by
      rw [Finset.inter_union_distrib_left]; exact h1.mono Finset.subset_union_left
    simp [h1, h2, hu]
  · have hu : (S ∩ (T₁ ∪ T₂)).Nonempty := by
      rw [Finset.inter_union_distrib_left]; exact h1.mono Finset.subset_union_left
    simp [h1, h2, hu]
  · have hu : (S ∩ (T₁ ∪ T₂)).Nonempty := by
      rw [Finset.inter_union_distrib_left]; exact h2.mono Finset.subset_union_right
    simp [h1, h2, hu]
  · have hu : ¬ (S ∩ (T₁ ∪ T₂)).Nonempty := by
      rw [Finset.inter_union_distrib_left, Finset.union_nonempty]
      tauto
    simp [h1, h2, hu]

lemma hitProb_le_sum_singleton {N : ℕ} (D : PMF (Finset (Fin N))) (T : Finset (Fin N)) :
    hitProb D T ≤ ∑ i ∈ T, hitProb D {i} := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← Finset.singleton_union]
    have hu := hitProb_union_le D {a} s
    linarith

/-- Marginal probability `Pr_{S ~ D}[i ∈ S]`. -/
noncomputable def marginalWeight {N : ℕ} (D : PMF (Finset (Fin N))) (i : Fin N) : ℝ :=
  ∑ S : Finset (Fin N), if i ∈ S then (D S).toReal else 0

lemma marginalWeight_eq_sum {N : ℕ} (D : PMF (Finset (Fin N))) (i : Fin N) :
    marginalWeight D i = ∑ S : Finset (Fin N), if i ∈ S then (D S).toReal else 0 := by rfl

lemma marginalWeight_eq_hitProb_singleton {N : ℕ} (D : PMF (Finset (Fin N))) (i : Fin N) :
    marginalWeight D i = hitProb D {i} := by
  unfold marginalWeight hitProb
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have : (S ∩ {i}).Nonempty ↔ i ∈ S := by
    simp [Finset.Nonempty]
  simp [this]

lemma marginalWeight_nonneg {N : ℕ} (D : PMF (Finset (Fin N))) (i : Fin N) :
    0 ≤ marginalWeight D i := by
  rw [marginalWeight_eq_hitProb_singleton]; exact hitProb_nonneg D {i}

lemma sum_marginalWeight_le {N : ℕ} {D : PMF (Finset (Fin N))} {t : ℝ}
    (ht : ∀ S ∈ D.support, (S.card : ℝ) ≤ t) :
    ∑ i : Fin N, marginalWeight D i ≤ t := by
  calc ∑ i : Fin N, marginalWeight D i
      = ∑ S : Finset (Fin N), (S.card : ℝ) * (D S).toReal := by
        simp only [marginalWeight]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : (Finset.univ.filter fun i : Fin N ↦ i ∈ S) = S := by
          ext i; simp
        rw [hfilt]
    _ ≤ ∑ S : Finset (Fin N), t * (D S).toReal := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        by_cases hS : S ∈ D.support
        · exact mul_le_mul_of_nonneg_right (ht S hS) ENNReal.toReal_nonneg
        · have hzero : D S = 0 := by simpa [PMF.mem_support_iff] using hS
          simp [hzero]
    _ = t * ∑ S : Finset (Fin N), (D S).toReal := by rw [Finset.mul_sum]
    _ = t := by rw [pmf_sum_toReal_eq_one D, mul_one]

/-- Distribution-weighted distance `dist_D(x, y) = Pr_{S ~ D}[S ∩ Δ(x, y) ≠ ∅]`. -/
noncomputable def distD {N : ℕ} (D : PMF (Finset (Fin N))) (x y : Fin N → Bool) : ℝ :=
  hitProb D (hammingDiff x y)

lemma distD_eq_hitProb {N : ℕ} (D : PMF (Finset (Fin N))) (x y : Fin N → Bool) :
    distD D x y = hitProb D (hammingDiff x y) := by rfl

@[simp] lemma distD_self {N : ℕ} (D : PMF (Finset (Fin N))) (x : Fin N → Bool) :
    distD D x x = 0 := by
  rw [distD_eq_hitProb, hammingDiff_self, hitProb_empty]

lemma distD_nonneg {N : ℕ} (D : PMF (Finset (Fin N))) (x y : Fin N → Bool) :
    0 ≤ distD D x y :=
  hitProb_nonneg D (hammingDiff x y)

lemma distD_le_one {N : ℕ} (D : PMF (Finset (Fin N))) (x y : Fin N → Bool) :
    distD D x y ≤ 1 :=
  hitProb_le_one D (hammingDiff x y)

lemma distD_le_distW_marginal {N : ℕ} (D : PMF (Finset (Fin N))) (x y : Fin N → Bool) :
    distD D x y ≤ distW (marginalWeight D) x y := by
  unfold distD distW
  calc hitProb D (hammingDiff x y)
      ≤ ∑ i ∈ hammingDiff x y, hitProb D {i} := hitProb_le_sum_singleton D _
    _ = ∑ i ∈ hammingDiff x y, marginalWeight D i := by
        refine Finset.sum_congr rfl fun i _ ↦ (marginalWeight_eq_hitProb_singleton D i).symm

/-- Distribution-weighted distance from `x` to `A ⊆ {0, 1}^N`, defaulting to `0` on `∅`. -/
noncomputable def distDSet {N : ℕ} (D : PMF (Finset (Fin N))) (x : Fin N → Bool)
    (A : Finset (Fin N → Bool)) : ℝ :=
  if h : A.Nonempty then A.inf' h (fun y ↦ distD D x y) else 0

lemma distDSet_eq_inf' {N : ℕ} (D : PMF (Finset (Fin N))) (x : Fin N → Bool)
    {A : Finset (Fin N → Bool)} (hA : A.Nonempty) :
    distDSet D x A = A.inf' hA (fun y ↦ distD D x y) := by
  simp [distDSet, hA]

lemma distDSet_nonneg {N : ℕ} (D : PMF (Finset (Fin N))) (x : Fin N → Bool)
    (A : Finset (Fin N → Bool)) : 0 ≤ distDSet D x A := by
  unfold distDSet
  split_ifs with h
  · exact Finset.le_inf' h _ fun y _ ↦ distD_nonneg D x y
  · exact le_rfl

lemma distDSet_le_distD {N : ℕ} (D : PMF (Finset (Fin N))) (x : Fin N → Bool)
    {A : Finset (Fin N → Bool)} {y : Fin N → Bool} (hy : y ∈ A) :
    distDSet D x A ≤ distD D x y := by
  have hne : A.Nonempty := ⟨y, hy⟩
  simp only [distDSet, hne, ↓reduceDIte]
  exact Finset.inf'_le _ hy

lemma le_distDSet_iff {N : ℕ} (D : PMF (Finset (Fin N))) (x : Fin N → Bool)
    {A : Finset (Fin N → Bool)} (hA : A.Nonempty) {c : ℝ} :
    c ≤ distDSet D x A ↔ ∀ y ∈ A, c ≤ distD D x y := by
  simp [distDSet, hA, Finset.le_inf'_iff]

lemma distDSet_le_distWSet_marginal {N : ℕ} (D : PMF (Finset (Fin N))) (x : Fin N → Bool)
    (A : Finset (Fin N → Bool)) :
    distDSet D x A ≤ distWSet (marginalWeight D) x A := by
  unfold distDSet distWSet
  split_ifs with h
  · exact Finset.le_inf' h _ fun y hy ↦
      (Finset.inf'_le _ hy).trans (distD_le_distW_marginal D x y)
  · exact le_rfl

/-! ### Talagrand's Convex Distance and Concentration Inequality -/

/-- Talagrand's convex distance `d_Tal(x, A) = sup_{w ≥ 0, ‖w‖₂ ≤ 1} dist_w(x, A)`. -/
noncomputable def talagrandDist {N : ℕ} (x : Fin N → Bool)
    (A : Finset (Fin N → Bool)) : ℝ :=
  sSup { r : ℝ | ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, (w i) ^ 2 ≤ 1) ∧
    r = distWSet w x A }

private lemma talagrandDist_set_nonempty {N : ℕ} (x : Fin N → Bool)
    (A : Finset (Fin N → Bool)) :
    ({ r : ℝ | ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, (w i) ^ 2 ≤ 1) ∧
      r = distWSet w x A }).Nonempty :=
  ⟨0, fun _ ↦ 0, fun _ ↦ le_rfl, by simp, by
    unfold distWSet
    split_ifs with h
    · obtain ⟨y, hy⟩ := h
      apply le_antisymm
      · exact Finset.le_inf' ⟨y, hy⟩ _ fun z _ ↦ by simp [distW]
      · exact (Finset.inf'_le _ hy).trans (by simp [distW])
    · rfl⟩

private lemma talagrandDist_set_bddAbove {N : ℕ} (x : Fin N → Bool)
    (A : Finset (Fin N → Bool)) :
    BddAbove { r : ℝ | ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, (w i) ^ 2 ≤ 1) ∧
      r = distWSet w x A } := by
  refine ⟨Real.sqrt N, ?_⟩
  rintro r ⟨w, hw0, hw2, rfl⟩
  unfold distWSet
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    calc A.inf' ⟨y, hy⟩ (fun z ↦ distW w x z)
        ≤ distW w x y := Finset.inf'_le _ hy
      _ ≤ ∑ i : Fin N, w i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hw0 i
      _ ≤ Real.sqrt ((N : ℝ) * ∑ i : Fin N, (w i) ^ 2) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
            (fun _ ↦ (1 : ℝ)) w
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hcs
          exact Real.le_sqrt_of_sq_le hcs
      _ ≤ Real.sqrt N := by
          apply Real.sqrt_le_sqrt
          nlinarith
  · positivity

lemma talagrandDist_nonneg {N : ℕ} (x : Fin N → Bool) (A : Finset (Fin N → Bool)) :
    0 ≤ talagrandDist x A := by
  refine le_csSup (talagrandDist_set_bddAbove x A) ?_
  refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp, ?_⟩
  unfold distWSet
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    apply le_antisymm
    · exact Finset.le_inf' ⟨y, hy⟩ _ fun z _ ↦ by simp [distW]
    · exact (Finset.inf'_le _ hy).trans (by simp [distW])
  · rfl

lemma distWSet_le_talagrandDist {N : ℕ} {w : Fin N → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw2 : ∑ i, (w i) ^ 2 ≤ 1) (x : Fin N → Bool) (A : Finset (Fin N → Bool)) :
    distWSet w x A ≤ talagrandDist x A :=
  le_csSup (talagrandDist_set_bddAbove x A) ⟨w, hw0, hw2, rfl⟩

lemma distWSet_le_l2_mul_talagrandDist {N : ℕ} {w : Fin N → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (x : Fin N → Bool) (A : Finset (Fin N → Bool)) :
    distWSet w x A ≤ Real.sqrt (∑ i, (w i) ^ 2) * talagrandDist x A := by
  by_cases hsum : ∑ i, (w i) ^ 2 = 0
  · have hzero : ∀ i, w i = 0 := fun i ↦ by
      have hsq : (w i) ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun j ↦ (w j) ^ 2)
          (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
        linarith [sq_nonneg (w i)]
      exact sq_eq_zero_iff.mp hsq
    have h0 : distWSet w x A = 0 := by
      have : w = fun _ ↦ 0 := funext hzero
      rw [this]
      unfold distWSet
      split_ifs with h
      · obtain ⟨y, hy⟩ := h
        apply le_antisymm
        · exact (Finset.inf'_le _ hy).trans (by simp [distW])
        · exact Finset.le_inf' ⟨y, hy⟩ _ fun z _ ↦ by simp [distW]
      · rfl
    rw [h0, hsum, Real.sqrt_zero, zero_mul]
  · have hpos : 0 < ∑ i, (w i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)) (Ne.symm hsum)
    set s := Real.sqrt (∑ i, (w i) ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    have hnorm : ∑ i, (s⁻¹ * w i) ^ 2 ≤ 1 := by
      have : ∑ i, (s⁻¹ * w i) ^ 2 = s⁻¹ ^ 2 * ∑ i, (w i) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
      rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hle := distWSet_le_talagrandDist (w := fun i ↦ s⁻¹ * w i)
      (fun i ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hw0 i)) hnorm x A
    rw [distWSet_smul (inv_nonneg.mpr hs.le)] at hle
    calc distWSet w x A = s * (s⁻¹ * distWSet w x A) := by field_simp [hs.ne']
      _ ≤ s * talagrandDist x A := mul_le_mul_of_nonneg_left hle hs.le

lemma talagrandDist_mono_right {N : ℕ} (x : Fin N → Bool) {A B : Finset (Fin N → Bool)}
    (hA : A.Nonempty) (hAB : A ⊆ B) : talagrandDist x B ≤ talagrandDist x A := by
  refine csSup_le (talagrandDist_set_nonempty x B) ?_
  rintro r ⟨w, hw0, hw2, rfl⟩
  have hle : distWSet w x B ≤ distWSet w x A := by
    have hB : B.Nonempty := hA.mono hAB
    simp only [distWSet, hA, hB, ↓reduceDIte]
    exact Finset.le_inf' hA _ fun y hy ↦ Finset.inf'_le _ (hAB hy)
  exact hle.trans (distWSet_le_talagrandDist hw0 hw2 x A)

/-- Elementary calculus inequality for Talagrand's induction:
for every `r ∈ (0, 1]`, there exists `λ ∈ [0, 1]` with `exp(λ² / 4) * r^(λ - 1) ≤ 2 - r`. -/
private lemma exists_talagrand_exponent {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, Real.exp (lam ^ 2 / 4) * r ^ (lam - 1) ≤ 2 - r := by
  have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 1.29 := by
    have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt : Real.exp 1 < (1.29 : ℝ) ^ 4 := by
      have := Real.exp_one_lt_d9
      linarith [show (2.7182818286 : ℝ) < (1.29 : ℝ) ^ 4 by norm_num]
    nlinarith [Real.exp_pos (1 / 4 : ℝ), sq_nonneg (Real.exp (1 / 4 : ℝ) ^ 2 - 1.29 ^ 2),
      sq_nonneg (Real.exp (1 / 4 : ℝ) - 1.29)]
  have hexp_neg_half : Real.exp (-1 / 2 : ℝ) ≤ 0.61 := by
    have h2 : (Real.exp (-1 / 2 : ℝ)) ^ 2 * Real.exp 1 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have hgt : (2.718 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have hsq : (Real.exp (-1 / 2 : ℝ)) ^ 2 ≤ (0.61 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp (-1 / 2 : ℝ))]
    nlinarith [Real.exp_pos (-1 / 2 : ℝ)]
  set u := -Real.log r
  have hu0 : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1)
  have hr_eq : r = Real.exp (-u) := by simp [u, Real.exp_log hr0]
  by_cases hu : 1 / 2 ≤ u
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    have hr_le : r ≤ Real.exp (-1 / 2 : ℝ) := by
      rw [hr_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    simp only [one_pow, sub_self, Real.rpow_zero, mul_one]
    linarith
  · push Not at hu
    refine ⟨2 * u, ⟨by linarith, by linarith⟩, ?_⟩
    have hrew : Real.exp ((2 * u) ^ 2 / 4) * r ^ (2 * u - 1) = Real.exp (u - u ^ 2) := by
      rw [hr_eq, ← Real.exp_mul, ← Real.exp_add]
      congr 1; ring
    rw [hrew, hr_eq]
    let g : ℝ → ℝ := fun t ↦ Real.exp (t - t ^ 2) + Real.exp (-t)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt g ((1 - 2 * t) * Real.exp (t - t ^ 2) - Real.exp (-t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * t) t := by
        have hsub := (hasDerivAt_id t).sub (hasDerivAt_pow 2 t)
        simpa [Pi.sub_def, id_eq] using hsub
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (x - x ^ 2))
          (Real.exp (t - t ^ 2) * (1 - 2 * t)) t := h1.exp
      have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_neg t).exp
      convert h2.add h3 using 1
      ring
    have hanti : AntitoneOn g (Set.Icc 0 u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
      · exact Continuous.continuousOn (by fun_prop)
      · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
        have hstep : (1 - 2 * t) * Real.exp (2 * t - t ^ 2) ≤ 1 := by
          have h1 : 1 - 2 * t ≤ Real.exp (-2 * t) := by
            simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-2 * t)
          calc (1 - 2 * t) * Real.exp (2 * t - t ^ 2)
              ≤ Real.exp (-2 * t) * Real.exp (2 * t - t ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = Real.exp (-(t ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg t))
            _ = 1 := Real.exp_zero
        have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-t)).le
        have hprod : Real.exp (-t) * ((1 - 2 * t) * Real.exp (2 * t - t ^ 2)) =
            (1 - 2 * t) * Real.exp (t - t ^ 2) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
        linarith
    have hgu : g u ≤ g 0 := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [g, sub_zero, zero_pow two_ne_zero, neg_zero, Real.exp_zero] at hgu
    linarith

/-- Finite weighted Hölder inequality for expectations:
`𝔼 (f^(1-λ) * g^λ) ≤ (𝔼 f)^(1-λ) * (𝔼 g)^λ` for `f, g ≥ 0` and `λ ∈ (0, 1)`. -/
private lemma expect_rpow_mul_rpow_le {α : Type*} [Fintype α] [Nonempty α]
    {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    𝔼 x, (f x) ^ (1 - lam) * (g x) ^ lam ≤ (𝔼 x, f x) ^ (1 - lam) * (𝔼 x, g x) ^ lam := by
  set F := 𝔼 x, f x
  set G := 𝔼 x, g x
  have hF0 : 0 ≤ F := Finset.expect_nonneg fun x _ ↦ hf x
  have hG0 : 0 ≤ G := Finset.expect_nonneg fun x _ ↦ hg x
  by_cases hF : F = 0
  · have hfx : ∀ x, f x = 0 := fun x ↦ by
      have hsum : ∑ y : α, f y = 0 := by
        have hcard : (Fintype.card α : ℝ) ≠ 0 := by positivity
        have : (∑ y : α, f y) / (Fintype.card α : ℝ) = 0 := by
          simpa [F, Finset.expect_eq_sum_div_card] using hF
        exact (div_eq_zero_iff.mp this).resolve_right hcard
      exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hf y).mp hsum x (Finset.mem_univ x)
    have hL : 𝔼 x, (f x) ^ (1 - lam) * (g x) ^ lam = 0 := by
      simp [hfx, Real.zero_rpow (by linarith : 1 - lam ≠ 0)]
    rw [hL, hF, Real.zero_rpow (by linarith : 1 - lam ≠ 0), zero_mul]
  · by_cases hG : G = 0
    · have hgx : ∀ x, g x = 0 := fun x ↦ by
        have hsum : ∑ y : α, g y = 0 := by
          have hcard : (Fintype.card α : ℝ) ≠ 0 := by positivity
          have : (∑ y : α, g y) / (Fintype.card α : ℝ) = 0 := by
            simpa [G, Finset.expect_eq_sum_div_card] using hG
          exact (div_eq_zero_iff.mp this).resolve_right hcard
        exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hg y).mp hsum x (Finset.mem_univ x)
      have hL : 𝔼 x, (f x) ^ (1 - lam) * (g x) ^ lam = 0 := by
        simp [hgx, Real.zero_rpow h0.ne']
      rw [hL, hG, Real.zero_rpow h0.ne', mul_zero]
    · have hFpos : 0 < F := lt_of_le_of_ne hF0 (Ne.symm hF)
      have hGpos : 0 < G := lt_of_le_of_ne hG0 (Ne.symm hG)
      have hdenom : 0 < F ^ (1 - lam) * G ^ lam := by positivity
      rw [← div_le_one hdenom]
      have hdiv : (𝔼 x, (f x) ^ (1 - lam) * (g x) ^ lam) / (F ^ (1 - lam) * G ^ lam) =
          𝔼 x, (f x / F) ^ (1 - lam) * (g x / G) ^ lam := by
        rw [div_eq_inv_mul, Finset.mul_expect]
        refine Finset.expect_congr rfl fun x _ ↦ ?_
        rw [Real.div_rpow (hf x) hFpos.le, Real.div_rpow (hg x) hGpos.le]
        ring
      rw [hdiv]
      calc 𝔼 x, (f x / F) ^ (1 - lam) * (g x / G) ^ lam
          ≤ 𝔼 x, ((1 - lam) * (f x / F) + lam * (g x / G)) := by
            refine Finset.expect_le_expect fun x _ ↦ ?_
            exact Real.geom_mean_le_arith_mean2_weighted (by linarith) h0.le
              (div_nonneg (hf x) hFpos.le) (div_nonneg (hg x) hGpos.le) (by ring)
        _ = (1 - lam) * ((𝔼 x, f x) / F) + lam * ((𝔼 x, g x) / G) := by
            rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
              ← Finset.expect_div, ← Finset.expect_div]
        _ = 1 := by
            simp only [F, G, div_self hFpos.ne', div_self hGpos.ne']
            ring

private lemma distW_cons {N : ℕ} (w : Fin (N + 1) → ℝ) (b c : Bool)
    (x' y' : Fin N → Bool) :
    distW w (Fin.cons b x') (Fin.cons c y') =
      (if b ≠ c then w 0 else 0) + distW (fun i ↦ w i.succ) x' y' := by
  simp only [distW, hammingDiff, Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ]

/-- One-step coordinate recursion for Talagrand's convex distance on `{0, 1}^{N+1}`. -/
private lemma talagrandDist_cons_sq_le {N : ℕ} (A : Finset (Fin (N + 1) → Bool))
    (b : Bool) (x' : Fin N → Bool) :
    let Ab := Finset.univ.filter (fun y : Fin N → Bool ↦ Fin.cons b y ∈ A)
    let B := Finset.univ.filter (fun y : Fin N → Bool ↦ ∃ c : Bool, Fin.cons c y ∈ A)
    (B.Nonempty → talagrandDist (Fin.cons b x') A ^ 2 ≤ 1 + talagrandDist x' B ^ 2) ∧
    (Ab.Nonempty → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      talagrandDist (Fin.cons b x') A ^ 2 ≤
        lam ^ 2 + (1 - lam) * talagrandDist x' Ab ^ 2 + lam * talagrandDist x' B ^ 2) := by
  intro Ab B
  have hbound_of_B : B.Nonempty → ∀ w : Fin (N + 1) → ℝ, (∀ i, 0 ≤ w i) →
      distWSet w (Fin.cons b x') A ≤ w 0 + distWSet (fun i ↦ w i.succ) x' B := by
    intro hB w hw0
    obtain ⟨y', hy'B, hy'eq⟩ := Finset.exists_mem_eq_inf' hB
      (fun y ↦ distW (fun i ↦ w i.succ) x' y)
    have hmemB : ∃ c : Bool, Fin.cons c y' ∈ A := (Finset.mem_filter.mp hy'B).2
    obtain ⟨c, hcA⟩ := hmemB
    have h1 : distWSet w (Fin.cons b x') A ≤ distW w (Fin.cons b x') (Fin.cons c y') :=
      distWSet_le_distW w _ hcA
    have h2 : distW w (Fin.cons b x') (Fin.cons c y') ≤
        w 0 + distW (fun i ↦ w i.succ) x' y' := by
      rw [distW_cons]
      have h0 : (if b ≠ c then w 0 else 0) ≤ w 0 := by
        split_ifs
        · exact le_rfl
        · exact hw0 0
      linarith
    have h3 : distW (fun i ↦ w i.succ) x' y' = distWSet (fun i ↦ w i.succ) x' B := by
      simp [distWSet, hB, hy'eq]
    linarith
  have hbound_of_Ab : Ab.Nonempty → ∀ w : Fin (N + 1) → ℝ, (∀ i, 0 ≤ w i) →
      distWSet w (Fin.cons b x') A ≤ distWSet (fun i ↦ w i.succ) x' Ab := by
    intro hAb w hw0
    obtain ⟨y', hy'Ab, hy'eq⟩ := Finset.exists_mem_eq_inf' hAb
      (fun y ↦ distW (fun i ↦ w i.succ) x' y)
    have hmemA : Fin.cons b y' ∈ A := (Finset.mem_filter.mp hy'Ab).2
    have h1 : distWSet w (Fin.cons b x') A ≤ distW w (Fin.cons b x') (Fin.cons b y') :=
      distWSet_le_distW w _ hmemA
    have h2 : distW w (Fin.cons b x') (Fin.cons b y') =
        distW (fun i ↦ w i.succ) x' y' := by
      rw [distW_cons]
      simp
    have h3 : distW (fun i ↦ w i.succ) x' y' = distWSet (fun i ↦ w i.succ) x' Ab := by
      simp [distWSet, hAb, hy'eq]
    linarith
  constructor
  · intro hB
    set v := talagrandDist x' B
    have hv0 : 0 ≤ v := talagrandDist_nonneg x' B
    have hle : talagrandDist (Fin.cons b x') A ≤ Real.sqrt (1 + v ^ 2) := by
      refine csSup_le (talagrandDist_set_nonempty _ A) ?_
      rintro r ⟨w, hw0, hw2, rfl⟩
      have h1 := hbound_of_B hB w hw0
      have h2 := distWSet_le_l2_mul_talagrandDist (w := fun i ↦ w i.succ)
        (fun i ↦ hw0 i.succ) x' B
      have hsum : (w 0) ^ 2 + ∑ i : Fin N, (w i.succ) ^ 2 ≤ 1 := by
        simpa [Fin.sum_univ_succ] using hw2
      have hsq : (w 0 + Real.sqrt (∑ i : Fin N, (w i.succ) ^ 2) * v) ^ 2 ≤ 1 + v ^ 2 := by
        have hcs : (w 0 * 1 + Real.sqrt (∑ i : Fin N, (w i.succ) ^ 2) * v) ^ 2 ≤
            ((w 0) ^ 2 + (Real.sqrt (∑ i : Fin N, (w i.succ) ^ 2)) ^ 2) * (1 ^ 2 + v ^ 2) := by
          nlinarith [sq_nonneg (w 0 * v - Real.sqrt (∑ i : Fin N, (w i.succ) ^ 2) * 1)]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at hcs
        nlinarith [sq_nonneg v]
      calc distWSet w (Fin.cons b x') A
          ≤ w 0 + Real.sqrt (∑ i : Fin N, (w i.succ) ^ 2) * v := by linarith
        _ ≤ Real.sqrt (1 + v ^ 2) := Real.le_sqrt_of_sq_le hsq
    calc talagrandDist (Fin.cons b x') A ^ 2
        ≤ (Real.sqrt (1 + v ^ 2)) ^ 2 := by
          nlinarith [talagrandDist_nonneg (Fin.cons b x') A, Real.sqrt_nonneg (1 + v ^ 2)]
      _ = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  · intro hAb lam hlam
    have hB : B.Nonempty := hAb.mono fun y hy ↦ by
      simp only [B, Ab, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨b, hy⟩
    set u := talagrandDist x' Ab
    set v := talagrandDist x' B
    have hu0 : 0 ≤ u := talagrandDist_nonneg x' Ab
    have hv0 : 0 ≤ v := talagrandDist_nonneg x' B
    set R := lam ^ 2 + (1 - lam) * u ^ 2 + lam * v ^ 2
    have hlam0 : 0 ≤ lam := hlam.1
    have hlam1 : 0 ≤ 1 - lam := by linarith [hlam.2]
    have hR0 : 0 ≤ R := by positivity
    have hle : talagrandDist (Fin.cons b x') A ≤ Real.sqrt R := by
      refine csSup_le (talagrandDist_set_nonempty _ A) ?_
      rintro r ⟨w, hw0, hw2, rfl⟩
      have hA1 := (hbound_of_Ab hAb w hw0).trans
        (distWSet_le_l2_mul_talagrandDist (w := fun i ↦ w i.succ) (fun i ↦ hw0 i.succ) x' Ab)
      have hB2 := distWSet_le_l2_mul_talagrandDist (w := fun i ↦ w i.succ)
        (fun i ↦ hw0 i.succ) x' B
      have hA2 : distWSet w (Fin.cons b x') A ≤
          w 0 + Real.sqrt (∑ i : Fin N, (w i.succ) ^ 2) * v := by
        linarith [hbound_of_B hB w hw0]
      set s := Real.sqrt (∑ i : Fin N, (w i.succ) ^ 2)
      have hcomb : distWSet w (Fin.cons b x') A ≤
          lam * w 0 + s * ((1 - lam) * u + lam * v) := by
        have h1 : (1 - lam) * distWSet w (Fin.cons b x') A ≤ (1 - lam) * (s * u) :=
          mul_le_mul_of_nonneg_left hA1 hlam1
        have h2 : lam * distWSet w (Fin.cons b x') A ≤ lam * (w 0 + s * v) :=
          mul_le_mul_of_nonneg_left hA2 hlam0
        linarith
      have hsum : (w 0) ^ 2 + s ^ 2 ≤ 1 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
        simpa [Fin.sum_univ_succ] using hw2
      have hcs : (lam * w 0 + s * ((1 - lam) * u + lam * v)) ^ 2 ≤
          ((w 0) ^ 2 + s ^ 2) * (lam ^ 2 + ((1 - lam) * u + lam * v) ^ 2) := by
        nlinarith [sq_nonneg (w 0 * ((1 - lam) * u + lam * v) - s * lam)]
      have hconv : ((1 - lam) * u + lam * v) ^ 2 ≤ (1 - lam) * u ^ 2 + lam * v ^ 2 := by
        have hdiff : (1 - lam) * u ^ 2 + lam * v ^ 2 - ((1 - lam) * u + lam * v) ^ 2 =
            lam * (1 - lam) * (u - v) ^ 2 := by ring
        have hnn : 0 ≤ lam * (1 - lam) * (u - v) ^ 2 := by positivity
        linarith
      have hsq : (lam * w 0 + s * ((1 - lam) * u + lam * v)) ^ 2 ≤ R := by
        calc (lam * w 0 + s * ((1 - lam) * u + lam * v)) ^ 2
            ≤ ((w 0) ^ 2 + s ^ 2) * (lam ^ 2 + ((1 - lam) * u + lam * v) ^ 2) := hcs
          _ ≤ 1 * (lam ^ 2 + ((1 - lam) * u + lam * v) ^ 2) :=
              mul_le_mul_of_nonneg_right hsum (by positivity)
          _ ≤ R := by linarith
      calc distWSet w (Fin.cons b x') A
          ≤ lam * w 0 + s * ((1 - lam) * u + lam * v) := hcomb
        _ ≤ Real.sqrt R := Real.le_sqrt_of_sq_le hsq
    calc talagrandDist (Fin.cons b x') A ^ 2
        ≤ (Real.sqrt R) ^ 2 := by
          nlinarith [talagrandDist_nonneg (Fin.cons b x') A, Real.sqrt_nonneg R]
      _ = R := Real.sq_sqrt hR0

/-- Talagrand's exponential moment inequality on `{0, 1}^N`:
`𝔼_x[exp(d_Tal(x, A)^2 / 4)] ≤ 1 / Pr[A]` for every nonempty `A ⊆ {0, 1}^N`. -/
theorem talagrand_exp_moment {N : ℕ} {A : Finset (Fin N → Bool)} (hA : A.Nonempty) :
    𝔼 x : Fin N → Bool, Real.exp (talagrandDist x A ^ 2 / 4) ≤ (unifProb A)⁻¹ := by
  induction N with
  | zero =>
    have hAuniv : A = Finset.univ := Finset.eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hy⟩ := hA
      rwa [Subsingleton.elim x y]
    have hdist : ∀ x : Fin 0 → Bool, talagrandDist x A = 0 := fun x ↦ by
      apply le_antisymm _ (talagrandDist_nonneg x A)
      refine csSup_le (talagrandDist_set_nonempty x A) ?_
      rintro r ⟨w, _, _, rfl⟩
      have : distWSet w x A = 0 := by
        simp only [distWSet, hA, ↓reduceDIte]
        have hxA : x ∈ A := by rw [hAuniv]; exact Finset.mem_univ x
        apply le_antisymm
        · exact (Finset.inf'_le _ hxA).trans (by simp [distW])
        · exact Finset.le_inf' hA _ fun y _ ↦ by simp [distW, hammingDiff]
      linarith
    simp only [hdist, zero_pow two_ne_zero, zero_div, Real.exp_zero, Fintype.expect_unique]
    rw [hAuniv, unifProb_univ, inv_one]
  | succ N ih =>
    let Af : Finset (Fin N → Bool) := Finset.univ.filter fun y ↦ Fin.cons false y ∈ A
    let At : Finset (Fin N → Bool) := Finset.univ.filter fun y ↦ Fin.cons true y ∈ A
    let B : Finset (Fin N → Bool) := Finset.univ.filter fun y ↦ ∃ c : Bool, Fin.cons c y ∈ A
    have hBne : B.Nonempty := by
      obtain ⟨x, hx⟩ := hA
      refine ⟨Fin.tail x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x 0, ?_⟩⟩
      simpa [Fin.cons_self_tail] using hx
    have hBpos : 0 < unifProb B := unifProb_pos_iff.mpr hBne
    have hAeq : unifProb A = (unifProb Af + unifProb At) / 2 := by
      rw [unifProb_eq_expect, unifProb_eq_expect, unifProb_eq_expect, Fin.expect_univ_cons_bool]
      congr 1; congr 1
      · refine Finset.expect_congr rfl fun y _ ↦ by simp [Af]
      · refine Finset.expect_congr rfl fun y _ ↦ by simp [At]
    have hslice : ∀ b : Bool,
        let Ab := Finset.univ.filter fun y : Fin N → Bool ↦ Fin.cons b y ∈ A
        𝔼 x' : Fin N → Bool, Real.exp (talagrandDist (Fin.cons b x') A ^ 2 / 4) ≤
          (unifProb B)⁻¹ * (2 - unifProb Ab / unifProb B) := by
      intro b Ab
      by_cases hAb : Ab.Nonempty
      · have hAbpos : 0 < unifProb Ab := unifProb_pos_iff.mpr hAb
        have hAbsub : Ab ⊆ B := fun y hy ↦ by
          simp only [Ab, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact ⟨b, hy⟩
        set r := unifProb Ab / unifProb B
        have hr0 : 0 < r := div_pos hAbpos hBpos
        have hr1 : r ≤ 1 := (div_le_one hBpos).mpr (unifProb_mono hAbsub)
        obtain ⟨lam, ⟨hlam0, hlam1⟩, hcalc⟩ := exists_talagrand_exponent hr0 hr1
        have hpt : ∀ x' : Fin N → Bool,
            Real.exp (talagrandDist (Fin.cons b x') A ^ 2 / 4) ≤
              Real.exp (lam ^ 2 / 4) *
                (Real.exp (talagrandDist x' Ab ^ 2 / 4)) ^ (1 - lam) *
                (Real.exp (talagrandDist x' B ^ 2 / 4)) ^ lam := by
          intro x'
          have hstep := (talagrandDist_cons_sq_le A b x').2 hAb lam ⟨hlam0, hlam1⟩
          rw [mul_assoc, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith
        have hstep1 : 𝔼 x' : Fin N → Bool, Real.exp (talagrandDist (Fin.cons b x') A ^ 2 / 4) ≤
            Real.exp (lam ^ 2 / 4) *
              ((𝔼 x', Real.exp (talagrandDist x' Ab ^ 2 / 4)) ^ (1 - lam) *
                (𝔼 x', Real.exp (talagrandDist x' B ^ 2 / 4)) ^ lam) := by
          calc 𝔼 x', Real.exp (talagrandDist (Fin.cons b x') A ^ 2 / 4)
              ≤ 𝔼 x', (Real.exp (lam ^ 2 / 4) *
                  ((Real.exp (talagrandDist x' Ab ^ 2 / 4)) ^ (1 - lam) *
                    (Real.exp (talagrandDist x' B ^ 2 / 4)) ^ lam)) :=
                Finset.expect_le_expect fun x' _ ↦ by simpa only [mul_assoc] using hpt x'
            _ = Real.exp (lam ^ 2 / 4) *
                  𝔼 x', ((Real.exp (talagrandDist x' Ab ^ 2 / 4)) ^ (1 - lam) *
                    (Real.exp (talagrandDist x' B ^ 2 / 4)) ^ lam) := by
                rw [← Finset.mul_expect]
            _ ≤ Real.exp (lam ^ 2 / 4) *
                  ((𝔼 x', Real.exp (talagrandDist x' Ab ^ 2 / 4)) ^ (1 - lam) *
                    (𝔼 x', Real.exp (talagrandDist x' B ^ 2 / 4)) ^ lam) := by
                apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                rcases eq_or_lt_of_le hlam0 with rfl | hlam0'
                · simp
                · rcases eq_or_lt_of_le hlam1 with rfl | hlam1'
                  · simp
                  · exact expect_rpow_mul_rpow_le (fun _ ↦ (Real.exp_pos _).le)
                      (fun _ ↦ (Real.exp_pos _).le) hlam0' hlam1'
        have hihAb := ih hAb
        have hihB := ih hBne
        have hstep2 :
            (𝔼 x', Real.exp (talagrandDist x' Ab ^ 2 / 4)) ^ (1 - lam) *
              (𝔼 x', Real.exp (talagrandDist x' B ^ 2 / 4)) ^ lam ≤
              ((unifProb Ab)⁻¹) ^ (1 - lam) * ((unifProb B)⁻¹) ^ lam := by
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · exact Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ ↦ (Real.exp_pos _).le)
              hihAb (by linarith)
          · exact Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ ↦ (Real.exp_pos _).le)
              hihB hlam0
        have hpow : ((unifProb Ab)⁻¹) ^ (1 - lam) * ((unifProb B)⁻¹) ^ lam =
            (unifProb B)⁻¹ * r ^ (lam - 1) := by
          have h1 : ((unifProb Ab)⁻¹) ^ (1 - lam) = (unifProb Ab) ^ (lam - 1) := by
            rw [Real.inv_rpow hAbpos.le, ← Real.rpow_neg hAbpos.le]
            congr 1; ring
          have h2 : ((unifProb B)⁻¹) ^ lam = (unifProb B) ^ (-lam) := by
            rw [Real.inv_rpow hBpos.le, ← Real.rpow_neg hBpos.le]
          have h3 : r ^ (lam - 1) = (unifProb Ab) ^ (lam - 1) / (unifProb B) ^ (lam - 1) :=
            Real.div_rpow hAbpos.le hBpos.le _
          rw [h1, h2, h3]
          have hBpow : (unifProb B)⁻¹ * ((unifProb B) ^ (lam - 1))⁻¹ = (unifProb B) ^ (-lam) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_neg hBpos.le, ← Real.rpow_add hBpos]
            congr 1; ring
          rw [div_eq_mul_inv, mul_left_comm, hBpow]
        calc 𝔼 x', Real.exp (talagrandDist (Fin.cons b x') A ^ 2 / 4)
            ≤ Real.exp (lam ^ 2 / 4) * ((unifProb B)⁻¹ * r ^ (lam - 1)) := by
              rw [← hpow]
              exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le)
          _ = (unifProb B)⁻¹ * (Real.exp (lam ^ 2 / 4) * r ^ (lam - 1)) := by ring
          _ ≤ (unifProb B)⁻¹ * (2 - r) :=
              mul_le_mul_of_nonneg_left hcalc (inv_nonneg.mpr hBpos.le)
      · have hAb0 : unifProb Ab = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hAb, unifProb_empty]
        rw [hAb0, zero_div, sub_zero]
        have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
          have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          have hlt : Real.exp 1 < (2 : ℝ) ^ 4 := by
            have := Real.exp_one_lt_d9; linarith
          nlinarith [Real.exp_pos (1 / 4 : ℝ), sq_nonneg (Real.exp (1 / 4 : ℝ) ^ 2 - 4),
            sq_nonneg (Real.exp (1 / 4 : ℝ) - 2)]
        calc 𝔼 x', Real.exp (talagrandDist (Fin.cons b x') A ^ 2 / 4)
            ≤ 𝔼 x', (Real.exp (1 / 4 : ℝ) * Real.exp (talagrandDist x' B ^ 2 / 4)) := by
              refine Finset.expect_le_expect fun x' _ ↦ ?_
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              linarith [(talagrandDist_cons_sq_le A b x').1 hBne]
          _ = Real.exp (1 / 4 : ℝ) * 𝔼 x', Real.exp (talagrandDist x' B ^ 2 / 4) := by
              rw [← Finset.mul_expect]
          _ ≤ 2 * (unifProb B)⁻¹ :=
              mul_le_mul hexp_quarter (ih hBne)
                (Finset.expect_nonneg fun _ _ ↦ (Real.exp_pos _).le) (by norm_num)
          _ = (unifProb B)⁻¹ * 2 := by ring
    rw [Fin.expect_univ_cons_bool]
    have hsf := hslice false
    have hst := hslice true
    have hApos : 0 < unifProb A := unifProb_pos_iff.mpr hA
    calc ((𝔼 x', Real.exp (talagrandDist (Fin.cons false x') A ^ 2 / 4)) +
            (𝔼 x', Real.exp (talagrandDist (Fin.cons true x') A ^ 2 / 4))) / 2
        ≤ ((unifProb B)⁻¹ * (2 - unifProb Af / unifProb B) +
            (unifProb B)⁻¹ * (2 - unifProb At / unifProb B)) / 2 := by linarith
      _ = (unifProb B)⁻¹ * (2 - unifProb A / unifProb B) := by
          rw [hAeq]; ring
      _ ≤ (unifProb A)⁻¹ := by
          have h1 : (unifProb A / unifProb B) * (2 - unifProb A / unifProb B) ≤ 1 := by
            nlinarith [sq_nonneg (1 - unifProb A / unifProb B)]
          have h2 : (unifProb A) * ((unifProb B)⁻¹ * (2 - unifProb A / unifProb B)) ≤ 1 := by
            simpa [div_eq_mul_inv, mul_assoc] using h1
          calc (unifProb B)⁻¹ * (2 - unifProb A / unifProb B)
              = (unifProb A)⁻¹ * (unifProb A * ((unifProb B)⁻¹ * (2 - unifProb A / unifProb B))) :=
                by field_simp [hApos.ne']
            _ ≤ (unifProb A)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hApos.le)
            _ = (unifProb A)⁻¹ := mul_one _

/-- **Talagrand's convex-distance inequality**:
for any `A ⊆ {0, 1}^N` and `t ≥ 0`,
`Pr[A] · Pr[d_Tal(x, A) ≥ t] ≤ exp(-t^2 / 4)`. -/
theorem talagrand_convex_distance_inequality {N : ℕ} (A : Finset (Fin N → Bool))
    {t : ℝ} (ht : 0 ≤ t) :
    unifProb A * unifProbPred (fun x ↦ t ≤ talagrandDist x A) ≤
      Real.exp (-(t ^ 2) / 4) := by
  by_cases hA : A.Nonempty
  · have hApos : 0 < unifProb A := unifProb_pos_iff.mpr hA
    have hmarkov :
        unifProbPred (fun x ↦ t ≤ talagrandDist x A) ≤
          (𝔼 x, Real.exp (talagrandDist x A ^ 2 / 4)) / Real.exp (t ^ 2 / 4) := by
      have hsub : unifProbPred (fun x ↦ t ≤ talagrandDist x A) ≤
          unifProbPred (fun x ↦ Real.exp (t ^ 2 / 4) ≤ Real.exp (talagrandDist x A ^ 2 / 4)) :=
        unifProbPred_mono fun x hx ↦ by
          apply Real.exp_le_exp.mpr
          have hsq : t ^ 2 ≤ talagrandDist x A ^ 2 := by nlinarith [talagrandDist_nonneg x A]
          linarith
      exact hsub.trans (unifProbPred_markov (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _))
    have hmom := talagrand_exp_moment hA
    calc unifProb A * unifProbPred (fun x ↦ t ≤ talagrandDist x A)
        ≤ unifProb A * ((unifProb A)⁻¹ / Real.exp (t ^ 2 / 4)) := by
          apply mul_le_mul_of_nonneg_left _ hApos.le
          exact hmarkov.trans (div_le_div_of_nonneg_right hmom (Real.exp_pos _).le)
      _ = Real.exp (-(t ^ 2) / 4) := by
          rw [div_eq_mul_inv, ← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul, ← Real.exp_neg]
          congr 1; ring
  · have hA0 : unifProb A = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hA, unifProb_empty]
    rw [hA0, zero_mul]
    exact (Real.exp_pos _).le

/-! ### `ℓ_∞`-Weighted Distance Corollaries -/

/-- **`ℓ_∞` corollary of Talagrand's inequality**:
if `W(x) ∈ ℝ_{≥ 0}^N` has `‖W(x)‖₁ ≤ t`, then for every `γ, ε > 0`,
`Pr[A] · Pr[‖W(x)‖_∞ ≤ γ ∧ dist_{W(x)}(x, A) ≥ ε] ≤ exp(-ε^2 / (4 γ t))`. -/
theorem talagrand_linf {N : ℕ} (A : Finset (Fin N → Bool))
    (W : (Fin N → Bool) → Fin N → ℝ)
    (hW0 : ∀ x i, 0 ≤ W x i)
    {t γ ε : ℝ} (ht : 0 < t) (hW1 : ∀ x, ∑ i, W x i ≤ t)
    (hγ : 0 < γ) (hε : 0 ≤ ε) :
    unifProb A * unifProbPred (fun x ↦ (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) ≤
      Real.exp (-(ε ^ 2) / (4 * γ * t)) := by
  set s := Real.sqrt (γ * t)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hγ ht)
  have hsub : unifProbPred (fun x ↦ (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) ≤
      unifProbPred (fun x ↦ ε / s ≤ talagrandDist x A) := by
    refine unifProbPred_mono fun x ⟨hlinf, hdist⟩ ↦ ?_
    have hl2 : ∑ i, (W x i) ^ 2 ≤ γ * t := by
      calc ∑ i, (W x i) ^ 2
          ≤ ∑ i, γ * W x i := Finset.sum_le_sum fun i _ ↦ by
            nlinarith [hW0 x i, hlinf i]
        _ = γ * ∑ i, W x i := by rw [← Finset.mul_sum]
        _ ≤ γ * t := mul_le_mul_of_nonneg_left (hW1 x) hγ.le
    have hnorm : ∑ i, (s⁻¹ * W x i) ^ 2 ≤ 1 := by
      have : ∑ i, (s⁻¹ * W x i) ^ 2 = s⁻¹ ^ 2 * ∑ i, (W x i) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
      rw [this, inv_pow, Real.sq_sqrt (mul_pos hγ ht).le]
      exact (inv_mul_le_one₀ (mul_pos hγ ht)).mpr hl2
    have htal := distWSet_le_talagrandDist
      (fun i ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hW0 x i)) hnorm x A
    rw [distWSet_smul (inv_nonneg.mpr hs.le)] at htal
    calc ε / s = s⁻¹ * ε := by ring
      _ ≤ s⁻¹ * distWSet (W x) x A := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hs.le)
      _ ≤ talagrandDist x A := htal
  calc unifProb A * unifProbPred (fun x ↦ (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A)
      ≤ unifProb A * unifProbPred (fun x ↦ ε / s ≤ talagrandDist x A) :=
        mul_le_mul_of_nonneg_left hsub (unifProb_nonneg A)
    _ ≤ Real.exp (-((ε / s) ^ 2) / 4) :=
        talagrand_convex_distance_inequality A (div_nonneg hε hs.le)
    _ = Real.exp (-(ε ^ 2) / (4 * γ * t)) := by
        congr 1
        rw [div_pow, Real.sq_sqrt (mul_pos hγ ht).le]
        ring

/-- Minimum-form `ℓ_∞` corollary of Talagrand's convex-distance inequality. -/
theorem talagrand_linf_min {N : ℕ} (A : Finset (Fin N → Bool))
    (W : (Fin N → Bool) → Fin N → ℝ)
    (hW0 : ∀ x i, 0 ≤ W x i)
    {t γ ε : ℝ} (ht : 0 < t) (hW1 : ∀ x, ∑ i, W x i ≤ t)
    (hγ : 0 < γ) (hε : 0 ≤ ε) :
    min (unifProb A) (unifProbPred fun x ↦ ε ≤ distWSet (W x) x A) ≤
      Real.exp (-(ε ^ 2) / (8 * γ * t)) + unifProbPred (fun x ↦ ∃ i, γ ≤ W x i) := by
  set pGood := unifProbPred fun x ↦ (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A
  set pBad := unifProbPred fun x ↦ ∃ i, γ ≤ W x i
  have hpGood0 : 0 ≤ pGood := unifProbPred_nonneg _
  have hpBad0 : 0 ≤ pBad := unifProbPred_nonneg _
  have hcover : unifProbPred (fun x ↦ ε ≤ distWSet (W x) x A) ≤ pGood + pBad := by
    refine (unifProbPred_mono fun x hx ↦ ?_).trans (unifProbPred_or_le _ _)
    by_cases h : ∀ i, W x i ≤ γ
    · exact Or.inl ⟨h, hx⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr ⟨i, hi.le⟩
  have hprod := talagrand_linf A W hW0 ht hW1 hγ hε
  have hmin : min (unifProb A) pGood ≤ Real.exp (-(ε ^ 2) / (8 * γ * t)) := by
    have hsq : (min (unifProb A) pGood) ^ 2 ≤ Real.exp (-(ε ^ 2) / (4 * γ * t)) := by
      calc (min (unifProb A) pGood) ^ 2
          = min (unifProb A) pGood * min (unifProb A) pGood := sq _
        _ ≤ unifProb A * pGood :=
            mul_le_mul (min_le_left _ _) (min_le_right _ _)
              (le_min (unifProb_nonneg A) hpGood0) (unifProb_nonneg A)
        _ ≤ Real.exp (-(ε ^ 2) / (4 * γ * t)) := hprod
    have hexp : (Real.exp (-(ε ^ 2) / (8 * γ * t))) ^ 2 = Real.exp (-(ε ^ 2) / (4 * γ * t)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    nlinarith [Real.exp_pos (-(ε ^ 2) / (8 * γ * t)), le_min (unifProb_nonneg A) hpGood0]
  have hmin2 : min (unifProb A) (pGood + pBad) ≤ min (unifProb A) pGood + pBad := by
    rcases le_total (unifProb A) pGood with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right h]
      exact min_le_right _ _
  have h1 : min (unifProb A) (unifProbPred fun x ↦ ε ≤ distWSet (W x) x A) ≤
      min (unifProb A) (pGood + pBad) := min_le_min_left _ hcover
  linarith

end CslibFrontier.Probability.Concentration

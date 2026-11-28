/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Subbotovskaya
public import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
public import CslibFrontier.Computability.Circuit.Boolean.Nechiporuk
public import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Khrapchenko's bound, Nečiporuk's subfunction bound, and Subbotovskaya's shrinkage expectation

This module develops real-valued and sharp formula lower bounds for De Morgan Boolean formulas
(`Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n`) measured by input-leaf size
`Formula.leafSize` and minimal De Morgan formula size `Boolean.formulaSize`:

1. **Negation normal form and structural leaf-size invariances.** Pushing negations to the leaves
   via De Morgan's laws (`Formula.nnf`) preserves the leaf count inside every coordinate block
   (`Formula.leafSizeIn_nnf`), so `Boolean.formulaSize` coincides with the minimum leaf size over
   formulas whose negations appear only at leaves (`Boolean.formulaSize_eq_sInf_isNNF`). Formula
   size is also invariant under complementation (`Boolean.formulaSize_not`) and adding unused
   dummy inputs (`Boolean.formulaSize_comp_castAdd`).
2. **Weighted and real-valued Khrapchenko bounds.** For any nonnegative vertex weights `u` on `A`
   and `v` on `B`, every De Morgan formula separating `A` from `B` satisfies
   `(∑ e ∈ E(A, B), √(u e.1 * v e.2)) ^ 2 ≤ L(F) * (∑ a ∈ A, u a) * (∑ b ∈ B, v b)`
   (`Formula.sq_sum_sqrt_hammingEdges_le`). Specializing to unit weights gives the real-valued
   Khrapchenko inequality `|E(A, B)| ^ 2 / (|A| * |B|) ≤ L(f)`
   (`Boolean.khrapchenko_div_le_formulaSize`), yielding the exact quadratic bound
   `n ^ 2 ≤ L(parity n)` (`Boolean.sq_le_formulaSize_parity`) with tightness
   `L(parity (2 ^ k)) = (2 ^ k) ^ 2` (`Boolean.formulaSize_parity_two_pow`).
3. **Nečiporuk's subfunction bounds.** Over any basis of fan-in at most two, if `f` depends on
   each pairwise-disjoint block `Y i`, then
   `(1 / 4) * ∑ i ∈ s, log₂ |subfunctions f (Y i)| ≤ L(F)` (`Boolean.neciporuk_real_bound`) and
   `(1 / 4) * ∑ i ∈ s, log₂ |subfunctions f (Y i)| ≤ L(f)` (`Boolean.neciporuk_formulaSize_bound`).
   For De Morgan formulas specifically, counting non-constant subfunctions in negation normal form
   gives the sharper bound `|subfunctions f Y| ≤ 2 ^ ℓ_Y(F) + 1`
   (`Boolean.card_subfunctions_le_two_pow_add_one`), yielding the unconditional factor-one bound
   `∑ i ∈ s, log₂ (|subfunctions f (Y i)| - 1) ≤ L(f)`
   (`Boolean.sum_logb_card_subfunctions_sub_one_le`) and factor-one-half bound
   `(1 / 2) * ∑ i ∈ s, log₂ |subfunctions f (Y i)| ≤ L(f)`
   (`Boolean.half_sum_logb_card_subfunctions_le`). Both bounds are instantiated on element
   distinctness.
4. **Subbotovskaya's random-restriction shrinkage expectation inequalities.** Expressing
   single-step shrinkage as a real expectation gives the exact shifted contraction
   `𝔼[L(f↾ρ')] - 1/3 ≤ (1 - 3 / (2 s)) * (L(f↾ρ) - 1/3)`
   (`Boolean.expect_formulaSize_restrict_update_sub_le`), which telescopes to the fixed-size
   random-restriction expectation bound
   `𝔼_{ρ ∈ withFree (Fin n) k} [L(f↾ρ)] ≤ (k / n) ^ (3 / 2) * L(f) + 1 / 3`
   (`Boolean.expect_withFree_formulaSize_le`). Conditioning an independent `p`-random restriction
   `R_p` on the number of surviving variables, applying Cauchy–Schwarz to the binomial `3/2`
   moment, and padding with dummy variables gives the dimension-free expectation inequality
   `𝔼_{ρ ~ R_p} [L(f↾ρ)] ≤ p ^ (3 / 2) * L(f) + 1 / 3`
   (`Boolean.randomRestrictionExpect_formulaSize_le`).

## Main definitions

* `Cslib.Circuits.Boolean.nonConstSubfunctions`: the non-constant subfunctions of a Boolean
  function on a coordinate block `Y`.
* `Cslib.Circuits.Boolean.randomRestrictionWeight`: the probability mass of a partial assignment
  under an independent `p`-random restriction `R_p`.
* `Cslib.Circuits.Boolean.randomRestrictionExpect`: expectation under `R_p`.

## Main results

* `Cslib.Circuits.Formula.leafSizeIn_nnf`, `Cslib.Circuits.Boolean.formulaSize_eq_sInf_isNNF`,
  `Cslib.Circuits.Boolean.formulaSize_comp_castAdd`: negation-normal-form equivalence and
  dummy-input invariance of `formulaSize`.
* `Cslib.Circuits.Formula.sq_sum_sqrt_hammingEdges_le`,
  `Cslib.Circuits.Boolean.khrapchenko_div_le_formulaSize`,
  `Cslib.Circuits.Boolean.sq_le_formulaSize_parity`,
  `Cslib.Circuits.Boolean.formulaSize_parity_two_pow`: weighted and real-valued Khrapchenko bounds
  and exact quadratic formula size of parity on powers of two.
* `Cslib.Circuits.Boolean.card_subfunctions_le_two_pow_add_one`,
  `Cslib.Circuits.Boolean.sum_logb_card_subfunctions_sub_one_le`,
  `Cslib.Circuits.Boolean.neciporuk_real_bound`,
  `Cslib.Circuits.Boolean.neciporuk_formulaSize_bound`: sharp De Morgan and general fan-in-two
  real-valued Nečiporuk subfunction lower bounds, with instantiation to element distinctness.
* `Cslib.Circuits.Boolean.expect_formulaSize_restrict_update_le_of_ne_one`,
  `Cslib.Circuits.Boolean.expect_extensions_formulaSize_le`,
  `Cslib.Circuits.Boolean.expect_withFree_formulaSize_le`,
  `Cslib.Circuits.Boolean.randomRestrictionExpect_formulaSize_le_sharp`,
  `Cslib.Circuits.Boolean.randomRestrictionExpect_formulaSize_le`: Subbotovskaya's shrinkage
  expectation inequalities for single-step, fixed-size, and independent `p`-random restrictions.
-/

@[expose] public section

namespace Cslib.Circuits

open Finset Function BitString
open scoped BigOperators

/-! ### Negation normal form and structural leaf-size properties -/

namespace Formula

open Boolean

variable {n : ℕ}

/-- Pushing negations to the leaves preserves the number of input leaves in every coordinate set
`Y`. -/
@[simp] theorem leafSizeIn_nnf (F : Formula signature n) (b : Bool) (Y : Finset (Fin n)) :
    (F.nnf b).leafSizeIn Y = F.leafSizeIn Y := by
  induction F generalizing b with
  | input i => cases b <;> simp [nnf]
  | gate op args ih =>
    cases op with
    | const c => simp [nnf]
    | not => simpa only [nnf, leafSizeIn_gate, Fin.sum_univ_one] using ih 0 (!b)
    | and => cases b <;> simp [nnf, ih, Fin.sum_univ_two]
    | or => cases b <;> simp [nnf, ih, Fin.sum_univ_two]

end Formula

namespace Boolean

open Formula

variable {n : ℕ}

/-- Every Boolean function is computed by a De Morgan formula in negation normal form (negations
only at input leaves) whose leaf size attains `formulaSize f`. -/
theorem exists_isNNF_computes_leafSize_eq (f : BooleanFunction n) :
    ∃ F : Formula signature n,
      F.IsNNF ∧ F.Computes interpretation f ∧ F.leafSize = formulaSize f := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  exact ⟨F.nnf false, F.isNNF_nnf false, fun x => by simp [hF x], by simp [hL]⟩

/-- Restricting De Morgan formulas to negation normal form does not change `formulaSize`. -/
theorem formulaSize_eq_sInf_isNNF (f : BooleanFunction n) :
    formulaSize f = sInf
      {L | ∃ F : Formula signature n, F.IsNNF ∧ F.Computes interpretation f ∧ F.leafSize = L} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hnnf, hF, hL⟩ := exists_isNNF_computes_leafSize_eq f
    exact le_csInf ⟨formulaSize f, F, hnnf, hF, hL⟩ fun _ ⟨G, _, hG, hGL⟩ =>
      hGL ▸ formulaSize_le hG
  · obtain ⟨F, hnnf, hF, hL⟩ := exists_isNNF_computes_leafSize_eq f
    exact Nat.sInf_le ⟨F, hnnf, hF, hL⟩

/-- Complementing a Boolean function preserves its De Morgan formula size. -/
@[simp] theorem formulaSize_not (f : BooleanFunction n) :
    formulaSize (fun x => !f x) = formulaSize f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
    exact (formulaSize_le (F := F.not) fun x => by simp [hF x]).trans (by simp [hL])
  · obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq (fun x => !f x)
    exact (formulaSize_le (F := F.not) fun x => by simp [hF x]).trans (by simp [hL])

/-- Adding unused dummy coordinates does not change De Morgan formula size. -/
theorem formulaSize_comp_castAdd (f : BooleanFunction n) (m : ℕ) :
    formulaSize (fun x : BitString (n + m) => f (x ∘ Fin.castAdd m)) = formulaSize f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
    exact (formulaSize_le (F := F.rename (Fin.castAdd m)) fun x => by
      rw [eval_rename, hF]).trans (by rw [leafSize_rename, hL])
  · obtain ⟨G, hG, hGL⟩ :=
      exists_computes_leafSize_eq (fun x : BitString (n + m) => f (x ∘ Fin.castAdd m))
    let s : Fin (n + m) → Formula signature n :=
      Fin.addCases (fun i => input i) (fun _ => const false)
    have hs : ∀ j, (s j).leafSize ≤ 1 := fun j =>
      Fin.addCases (fun _ => by simp [s]) (fun _ => by simp [s]) j
    refine (formulaSize_le (F := G.bind s) fun x => ?_).trans ((G.leafSize_bind_le hs).trans hGL.le)
    rw [eval_bind, hG]
    dsimp only
    congr 1
    funext i
    simp [s]

/-- A Boolean function depends on at least one variable in `Y` (`¬ DependsOn f Yᶜ`) if and only if
it has at least one non-constant subfunction on `Y`. -/
theorem not_dependsOn_compl_iff_exists_nonConst_subfunction (f : BooleanFunction n)
    (Y : Finset (Fin n)) :
    ¬ DependsOn f (Yᶜ : Finset (Fin n)) ↔ ∃ g ∈ subfunctions f Y, ¬ IsConst g := by
  constructor
  · intro h
    rw [DependsOn] at h
    push Not at h
    obtain ⟨x, y, hxy, hne⟩ := h
    refine ⟨fun u => f (Y.piecewise u x), mem_subfunctions.2 ⟨x, rfl⟩, fun hconst => ?_⟩
    have hy : Y.piecewise y x = y := funext fun i => by
      by_cases hi : i ∈ Y
      · simp [hi]
      · have hic : i ∈ (Yᶜ : Finset (Fin n)) := by simp [hi]
        simp [hi, hxy i hic]
    have hx : Y.piecewise x x = x := funext fun i => by by_cases hi : i ∈ Y <;> simp [hi]
    have heq := hconst x y
    dsimp only at heq
    rw [hx, hy] at heq
    exact hne heq
  · rintro ⟨g, hg, hnc⟩ hdep
    obtain ⟨z, rfl⟩ := mem_subfunctions.1 hg
    refine hnc fun u v => hdep fun i hi => ?_
    have hni : i ∉ Y := by simpa using hi
    simp [hni]

/-- If `f` depends on at least one coordinate in `Y`, then every formula over any signature
computing `f` has at least one input leaf in `Y`. -/
theorem one_le_leafSizeIn_of_not_dependsOn_compl {σ : Signature} {I : Interpretation σ Bool}
    {f : BooleanFunction n} {F : Formula σ n} (hF : F.Computes I f) {Y : Finset (Fin n)}
    (hdep : ¬ DependsOn f (Yᶜ : Finset (Fin n))) : 1 ≤ F.leafSizeIn Y := by
  by_contra! hlt
  have h0 : F.leafSizeIn Y = 0 := Nat.lt_one_iff.1 hlt
  obtain ⟨g, hg, hnc⟩ := (not_dependsOn_compl_iff_exists_nonConst_subfunction f Y).1 hdep
  rw [← Formula.computes_iff.1 hF] at hg
  exact hnc (isConst_of_mem_subfunctions h0 hg)

end Boolean

/-! ### Weighted and real-valued Khrapchenko bounds -/

section Khrapchenko

open Boolean

variable {n : ℕ} {A B : Finset (BitString n)}

/-- Real-valued Cauchy–Schwarz step ensuring subadditivity of the weighted Khrapchenko measure. -/
private theorem sq_add_le_mul_real {e₁ e₂ L₁ L₂ a b₁ b₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (ha : 0 ≤ a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h₁ : e₁ ^ 2 ≤ L₁ * a * b₁) (h₂ : e₂ ^ 2 ≤ L₂ * a * b₂) :
    (e₁ + e₂) ^ 2 ≤ (L₁ + L₂) * a * (b₁ + b₂) := by
  have hprod : (2 * (e₁ * e₂)) ^ 2 ≤ (L₁ * a * b₂ + L₂ * a * b₁) ^ 2 := by
    calc (2 * (e₁ * e₂)) ^ 2 = 4 * (e₁ ^ 2 * e₂ ^ 2) := by ring
      _ ≤ 4 * ((L₁ * a * b₁) * (L₂ * a * b₂)) := by gcongr
      _ = 4 * ((L₁ * a * b₂) * (L₂ * a * b₁)) := by ring
      _ ≤ (L₁ * a * b₂ + L₂ * a * b₁) ^ 2 := by
        nlinarith [sq_nonneg (L₁ * a * b₂ - L₂ * a * b₁)]
  have hcross : 2 * (e₁ * e₂) ≤ L₁ * a * b₂ + L₂ * a * b₁ :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq hprod (by positivity))
  nlinarith

/-- At an input leaf separating `A` from `B`, the Hamming edges form a matching, so Cauchy–Schwarz
bounds the squared sum of geometric-mean weights by the product of total vertex weights. -/
private theorem sq_sum_sqrt_hammingEdges_le_of_forall {i : Fin n}
    (hA : ∀ a ∈ A, a i = true) (hB : ∀ b ∈ B, b i = false)
    {u v : BitString n → ℝ} (hu : ∀ a ∈ A, 0 ≤ u a) (hv : ∀ b ∈ B, 0 ≤ v b) :
    (∑ e ∈ hammingEdges A B, Real.sqrt (u e.1 * v e.2)) ^ 2 ≤
      (∑ a ∈ A, u a) * (∑ b ∈ B, v b) := by
  have key {a b : BitString n} (ha : a ∈ A) (hb : b ∈ B) (h : hammingDist a b = 1) (j : Fin n)
      (hj : j ≠ i) : a j = b j := by
    obtain ⟨l, _, hother⟩ := hammingDist_eq_one_iff.1 h
    have hli : l = i := Decidable.byContradiction fun hli => by
      simpa [hA a ha, hB b hb] using hother i (Ne.symm hli)
    exact hother j (hli ▸ hj)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (hammingEdges A B)
    (fun e => Real.sqrt (u e.1)) (fun e => Real.sqrt (v e.2))
  have hlhs : ∑ e ∈ hammingEdges A B, Real.sqrt (u e.1 * v e.2) =
      ∑ e ∈ hammingEdges A B, Real.sqrt (u e.1) * Real.sqrt (v e.2) :=
    sum_congr rfl fun e he => Real.sqrt_mul (hu e.1 (mem_hammingEdges.1 he).1) (v e.2)
  have hsq₁ : ∑ e ∈ hammingEdges A B, Real.sqrt (u e.1) ^ 2 = ∑ e ∈ hammingEdges A B, u e.1 :=
    sum_congr rfl fun e he => Real.sq_sqrt (hu e.1 (mem_hammingEdges.1 he).1)
  have hsq₂ : ∑ e ∈ hammingEdges A B, Real.sqrt (v e.2) ^ 2 = ∑ e ∈ hammingEdges A B, v e.2 :=
    sum_congr rfl fun e he => Real.sq_sqrt (hv e.2 (mem_hammingEdges.1 he).2.1)
  have hfst : ∑ e ∈ hammingEdges A B, u e.1 ≤ ∑ a ∈ A, u a := by
    have hinj : Set.InjOn Prod.fst (hammingEdges A B : Set (BitString n × BitString n)) := by
      rintro ⟨a, b⟩ he ⟨a', b'⟩ he' (rfl : a = a')
      obtain ⟨ha, hb, h⟩ := mem_hammingEdges.1 he
      obtain ⟨-, hb', h'⟩ := mem_hammingEdges.1 he'
      exact Prod.ext rfl <| funext fun j =>
        if hj : j = i then by dsimp only; rw [hj, hB b hb, hB b' hb']
        else (key ha hb h j hj).symm.trans (key ha hb' h' j hj)
    calc ∑ e ∈ hammingEdges A B, u e.1
        = ∑ a ∈ (hammingEdges A B).image Prod.fst, u a :=
          (sum_image fun _ he₁ _ he₂ h => hinj he₁ he₂ h).symm
      _ ≤ ∑ a ∈ A, u a :=
          sum_le_sum_of_subset_of_nonneg
            (fun a ha => by obtain ⟨e, he, rfl⟩ := mem_image.1 ha; exact (mem_hammingEdges.1 he).1)
            (fun a ha _ => hu a ha)
  have hsnd : ∑ e ∈ hammingEdges A B, v e.2 ≤ ∑ b ∈ B, v b := by
    have hinj : Set.InjOn Prod.snd (hammingEdges A B : Set (BitString n × BitString n)) := by
      rintro ⟨a, b⟩ he ⟨a', b'⟩ he' (rfl : b = b')
      obtain ⟨ha, hb, h⟩ := mem_hammingEdges.1 he
      obtain ⟨ha', -, h'⟩ := mem_hammingEdges.1 he'
      exact Prod.ext (funext fun j =>
        if hj : j = i then by dsimp only; rw [hj, hA a ha, hA a' ha']
        else (key ha hb h j hj).trans (key ha' hb h' j hj).symm) rfl
    calc ∑ e ∈ hammingEdges A B, v e.2
        = ∑ b ∈ (hammingEdges A B).image Prod.snd, v b :=
          (sum_image fun _ he₁ _ he₂ h => hinj he₁ he₂ h).symm
      _ ≤ ∑ b ∈ B, v b :=
          sum_le_sum_of_subset_of_nonneg
            (fun b hb => by
              obtain ⟨e, he, rfl⟩ := mem_image.1 hb; exact (mem_hammingEdges.1 he).2.1)
            (fun b hb _ => hv b hb)
  rw [hlhs]
  refine hcs.trans ?_
  rw [hsq₁, hsq₂]
  exact mul_le_mul hfst hsnd
    (sum_nonneg fun e he => hv e.2 (mem_hammingEdges.1 he).2.1) (sum_nonneg hu)

/-- Splitting the second side `B` splits any sum over `hammingEdges A B`. -/
private theorem sum_hammingEdges_filter_add_filter_not (p : BitString n → Prop) [DecidablePred p]
    (w : BitString n × BitString n → ℝ) :
    ∑ e ∈ hammingEdges A (B.filter p), w e +
        ∑ e ∈ hammingEdges A (B.filter fun b => ¬ p b), w e =
      ∑ e ∈ hammingEdges A B, w e := by
  have h (q : BitString n → Prop) [DecidablePred q] :
      hammingEdges A (B.filter q) = (hammingEdges A B).filter fun e => q e.2 := by
    ext e
    simp only [mem_hammingEdges, mem_filter]
    tauto
  rw [h, h, sum_filter_add_sum_filter_not]

/-- Swapping `A` and `B` swaps coordinates inside any sum over `hammingEdges A B`. -/
private theorem sum_hammingEdges_comm (w : BitString n × BitString n → ℝ) :
    ∑ e ∈ hammingEdges A B, w e = ∑ e ∈ hammingEdges B A, w e.swap :=
  sum_nbij' Prod.swap Prod.swap
    (fun _ he => by
      obtain ⟨h1, h2, hd⟩ := mem_hammingEdges.1 he
      exact mem_hammingEdges.2 ⟨h2, h1, by rw [hammingDist_comm]; exact hd⟩)
    (fun _ he => by
      obtain ⟨h1, h2, hd⟩ := mem_hammingEdges.1 he
      exact mem_hammingEdges.2 ⟨h2, h1, by rw [hammingDist_comm]; exact hd⟩)
    (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _) (fun _ _ => by simp)

/-- **Weighted Khrapchenko's bound.** For any nonnegative vertex weights `u` on `A` and `v` on `B`,
every De Morgan formula evaluating to `true` on `A` and `false` on `B` satisfies
`(∑ e ∈ E(A, B), √(u e.1 * v e.2)) ^ 2 ≤ L(F) * (∑ a ∈ A, u a) * (∑ b ∈ B, v b)`. -/
theorem Formula.sq_sum_sqrt_hammingEdges_le (F : Formula signature n)
    (hA : ∀ a ∈ A, F.eval interpretation a = true)
    (hB : ∀ b ∈ B, F.eval interpretation b = false)
    {u v : BitString n → ℝ} (hu : ∀ a ∈ A, 0 ≤ u a) (hv : ∀ b ∈ B, 0 ≤ v b) :
    (∑ e ∈ hammingEdges A B, Real.sqrt (u e.1 * v e.2)) ^ 2 ≤
      (F.leafSize : ℝ) * (∑ a ∈ A, u a) * (∑ b ∈ B, v b) := by
  induction F generalizing A B u v with
  | input i =>
    simpa only [Formula.leafSize_input, Nat.cast_one, one_mul] using
      sq_sum_sqrt_hammingEdges_le_of_forall hA hB hu hv
  | gate op args ih =>
    cases op with
    | const c =>
      rcases (hammingEdges A B).eq_empty_or_nonempty with h | ⟨⟨a, b⟩, he⟩
      · simp [h]
      · obtain ⟨ha, hb, -⟩ := mem_hammingEdges.1 he
        exact Bool.noConfusion ((hA a ha).symm.trans (hB b hb))
    | not =>
      have hswap : ∑ e ∈ hammingEdges A B, Real.sqrt (u e.1 * v e.2) =
          ∑ e ∈ hammingEdges B A, Real.sqrt (v e.1 * u e.2) := by
        rw [sum_hammingEdges_comm]
        exact sum_congr rfl fun _ _ => by simp [mul_comm]
      rw [hswap, Formula.leafSize_gate, Fin.sum_univ_one]
      have hih := ih 0 (A := B) (B := A)
        (fun b hb => by simpa [interpretation] using hB b hb)
        (fun a ha => by simpa [interpretation] using hA a ha) hv hu
      linarith
    | and =>
      have hA' : ∀ a ∈ A, (args 0).eval interpretation a = true ∧
          (args 1).eval interpretation a = true := fun a ha => by
        simpa [interpretation] using hA a ha
      let p : BitString n → Prop := fun b => (args 0).eval interpretation b = false
      have h₁ := ih 0 (A := A) (B := B.filter p) (fun a ha => (hA' a ha).1)
        (fun b hb => (mem_filter.1 hb).2) hu (fun b hb => hv b (mem_filter.1 hb).1)
      have h₂ := ih 1 (A := A) (B := B.filter fun b => ¬ p b) (fun a ha => (hA' a ha).2)
        (fun b hb => by
          obtain ⟨hb, h0⟩ := mem_filter.1 hb
          simpa [interpretation, p, Bool.not_eq_false _ ▸ h0] using hB b hb)
        hu (fun b hb => hv b (mem_filter.1 hb).1)
      rw [← sum_hammingEdges_filter_add_filter_not p, ← sum_filter_add_sum_filter_not B p,
        Formula.leafSize_gate, Fin.sum_univ_two, Nat.cast_add]
      exact sq_add_le_mul_real (Nat.cast_nonneg _) (Nat.cast_nonneg _) (sum_nonneg hu)
        (sum_nonneg fun b hb => hv b (mem_filter.1 hb).1)
        (sum_nonneg fun b hb => hv b (mem_filter.1 hb).1) h₁ h₂
    | or =>
      have hB' : ∀ b ∈ B, (args 0).eval interpretation b = false ∧
          (args 1).eval interpretation b = false := fun b hb => by
        simpa [interpretation] using hB b hb
      let p : BitString n → Prop := fun a => (args 0).eval interpretation a = true
      have hswap (X : Finset (BitString n)) :
          ∑ e ∈ hammingEdges X B, Real.sqrt (u e.1 * v e.2) =
            ∑ e ∈ hammingEdges B X, Real.sqrt (v e.1 * u e.2) := by
        rw [sum_hammingEdges_comm]
        exact sum_congr rfl fun _ _ => by simp [mul_comm]
      have h₁ : (∑ e ∈ hammingEdges B (A.filter p), Real.sqrt (v e.1 * u e.2)) ^ 2 ≤
          ((args 0).leafSize : ℝ) * (∑ b ∈ B, v b) * (∑ a ∈ A.filter p, u a) := by
        have h := ih 0 (A := A.filter p) (B := B) (fun a ha => (mem_filter.1 ha).2)
          (fun b hb => (hB' b hb).1) (fun a ha => hu a (mem_filter.1 ha).1) hv
        rw [hswap (A.filter p)] at h
        linarith
      have h₂ : (∑ e ∈ hammingEdges B (A.filter fun a => ¬ p a), Real.sqrt (v e.1 * u e.2)) ^ 2 ≤
          ((args 1).leafSize : ℝ) * (∑ b ∈ B, v b) * (∑ a ∈ A.filter fun a => ¬ p a, u a) := by
        have h := ih 1 (A := A.filter fun a => ¬ p a) (B := B)
          (fun a ha => by
            obtain ⟨ha, h0⟩ := mem_filter.1 ha
            simpa [interpretation, p, Bool.not_eq_true _ ▸ h0] using hA a ha)
          (fun b hb => (hB' b hb).2) (fun a ha => hu a (mem_filter.1 ha).1) hv
        rw [hswap (A.filter fun a => ¬ p a)] at h
        linarith
      rw [hswap A, ← sum_hammingEdges_filter_add_filter_not p, ← sum_filter_add_sum_filter_not A p,
        Formula.leafSize_gate, Fin.sum_univ_two, Nat.cast_add]
      have hcomb := sq_add_le_mul_real (Nat.cast_nonneg _) (Nat.cast_nonneg _) (sum_nonneg hv)
        (sum_nonneg fun a ha => hu a (mem_filter.1 ha).1)
        (sum_nonneg fun a ha => hu a (mem_filter.1 ha).1) h₁ h₂
      linarith

/-- **Weighted Khrapchenko's bound on `formulaSize`**, in division form. -/
theorem Boolean.weighted_khrapchenko_div_le_formulaSize (f : BooleanFunction n)
    (hA : ∀ a ∈ A, f a = true) (hB : ∀ b ∈ B, f b = false)
    {u v : BitString n → ℝ} (hu : ∀ a ∈ A, 0 ≤ u a) (hv : ∀ b ∈ B, 0 ≤ v b) :
    (∑ e ∈ hammingEdges A B, Real.sqrt (u e.1 * v e.2)) ^ 2 /
        ((∑ a ∈ A, u a) * (∑ b ∈ B, v b)) ≤
      (formulaSize f : ℝ) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  have hmain := F.sq_sum_sqrt_hammingEdges_le
    (fun a ha => (hF a).trans (hA a ha)) (fun b hb => (hF b).trans (hB b hb)) hu hv
  rw [hL] at hmain
  rcases eq_or_lt_of_le (mul_nonneg (sum_nonneg hu) (sum_nonneg hv)) with h0 | hpos
  · rw [← h0, div_zero]
    exact Nat.cast_nonneg _
  · rw [div_le_iff₀ hpos]
    linarith

/-- **Khrapchenko's theorem** in real-valued division form:
`|E(A, B)| ^ 2 / (|A| * |B|) ≤ L(f)` for every `A ⊆ f⁻¹(1)` and `B ⊆ f⁻¹(0)`. -/
theorem Boolean.khrapchenko_div_le_formulaSize (f : BooleanFunction n)
    (hA : ∀ a ∈ A, f a = true) (hB : ∀ b ∈ B, f b = false) :
    ((#(hammingEdges A B) : ℝ) ^ 2) / ((#A : ℝ) * (#B : ℝ)) ≤ (formulaSize f : ℝ) := by
  simpa using weighted_khrapchenko_div_le_formulaSize f hA hB
    (u := fun _ => (1 : ℝ)) (v := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)

/-- **Khrapchenko's quadratic parity bound** on `formulaSize`: `n ^ 2 ≤ L(parity n)`. -/
theorem Boolean.sq_le_formulaSize_parity (n : ℕ) : n ^ 2 ≤ formulaSize (parity n) :=
  le_formulaSize_iff.2 fun _ hF => sq_le_leafSize_of_computes_parity hF

/-- **Exact formula size of parity on powers of two**: `L(parity (2 ^ k)) = (2 ^ k) ^ 2`. -/
theorem Boolean.formulaSize_parity_two_pow (k : ℕ) :
    formulaSize (parity (2 ^ k)) = (2 ^ k) ^ 2 := by
  obtain ⟨F, hF, hL⟩ := exists_formula_parity_two_pow k
  exact le_antisymm (hL ▸ formulaSize_le hF) (sq_le_formulaSize_parity (2 ^ k))

/-- **Khrapchenko's threshold bound** on `formulaSize`: `k * (n + 1 - k) ≤ L(threshold n k)`. -/
theorem Boolean.mul_le_formulaSize_threshold (n k : ℕ) :
    k * (n + 1 - k) ≤ formulaSize (threshold n k) :=
  le_formulaSize_iff.2 fun _ hF => mul_le_leafSize_of_computes_threshold hF

/-- **Khrapchenko's majority bound** on `formulaSize`: `⌊(n + 1) ^ 2 / 4⌋ ≤ L(majority n)`. -/
theorem Boolean.sq_div_four_le_formulaSize_majority (n : ℕ) :
    (n + 1) ^ 2 / 4 ≤ formulaSize (majority n) :=
  le_formulaSize_iff.2 fun _ hF => sq_div_four_le_leafSize_of_computes_majority hF

end Khrapchenko

/-! ### Nečiporuk's subfunction lower bounds -/

namespace Boolean

open Formula

variable {n : ℕ}

/-- The non-constant subfunctions of `f` on the coordinate block `Y`. -/
def nonConstSubfunctions (f : BooleanFunction n) (Y : Finset (Fin n)) :
    Finset (BooleanFunction n) :=
  letI : DecidablePred (IsConst (α := BitString n) (β := Bool)) :=
    fun g => inferInstanceAs (Decidable (∀ x y, g x = g y))
  (subfunctions f Y).filter fun g => ¬ IsConst g

@[simp] theorem mem_nonConstSubfunctions {f g : BooleanFunction n} {Y : Finset (Fin n)} :
    g ∈ nonConstSubfunctions f Y ↔ g ∈ subfunctions f Y ∧ ¬ IsConst g := by
  simp [nonConstSubfunctions]

/-- Every subfunction is either non-constant or one of the two constant functions, so
`|subfunctions f Y| ≤ |nonConstSubfunctions f Y| + 2`. -/
theorem card_subfunctions_le_card_nonConstSubfunctions_add_two (f : BooleanFunction n)
    (Y : Finset (Fin n)) :
    #(subfunctions f Y) ≤ #(nonConstSubfunctions f Y) + 2 := by
  classical
  let consts : Finset (BooleanFunction n) := {fun _ => false, fun _ => true}
  have hsub : subfunctions f Y ⊆ nonConstSubfunctions f Y ∪ consts := by
    intro g hg
    by_cases hc : IsConst g
    · obtain ⟨b, hb⟩ := isConst_iff_exists_forall_eq.1 hc
      have hgb : g = fun _ => b := funext hb
      refine mem_union_right _ ?_
      rw [hgb]
      cases b <;> simp [consts]
    · exact mem_union_left _ (mem_nonConstSubfunctions.2 ⟨hg, hc⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_le_two _))

/-- Binary gate step for `nonConstSubfunctions`: for any Boolean connective with absorbing element
`z` and identity `!z` (namely `&&` with `z = false` and `||` with `z = true`), the count of
non-constant subfunctions satisfies `c(φ(f, g)) + 1 ≤ (c(f) + 1) * (c(g) + 1)`. -/
private theorem card_nonConstSubfunctions_binary_le (φ : Bool → Bool → Bool) (z : Bool)
    (hzl : ∀ b, φ z b = z) (hzr : ∀ b, φ b z = z)
    (hil : ∀ b, φ (!z) b = b) (hir : ∀ b, φ b (!z) = b)
    (f g : BooleanFunction n) (Y : Finset (Fin n)) :
    #(nonConstSubfunctions (fun x => φ (f x) (g x)) Y) + 1 ≤
      (#(nonConstSubfunctions f Y) + 1) * (#(nonConstSubfunctions g Y) + 1) := by
  classical
  set NF := nonConstSubfunctions f Y
  set NG := nonConstSubfunctions g Y
  have hsub : nonConstSubfunctions (fun x => φ (f x) (g x)) Y ⊆
      NF ∪ NG ∪ image₂ (fun a b x => φ (a x) (b x)) NF NG := by
    intro f' hf'
    obtain ⟨hf'mem, hf'nc⟩ := mem_nonConstSubfunctions.1 hf'
    obtain ⟨w, rfl⟩ := mem_subfunctions.1 hf'mem
    let a : BooleanFunction n := fun x => f (Y.piecewise x w)
    let b : BooleanFunction n := fun x => g (Y.piecewise x w)
    have ha : a ∈ subfunctions f Y := mem_subfunctions.2 ⟨w, rfl⟩
    have hb : b ∈ subfunctions g Y := mem_subfunctions.2 ⟨w, rfl⟩
    by_cases hac : IsConst a
    · obtain ⟨c, hc⟩ := isConst_iff_exists_forall_eq.1 hac
      by_cases hcz : c = z
      · exfalso
        exact hf'nc fun x y => by dsimp only; simp only [a] at hc; rw [hc x, hc y, hcz, hzl, hzl]
      · have hc' : c = !z := by cases c <;> cases z <;> simp_all
        have heq : (fun x => φ (f (Y.piecewise x w)) (g (Y.piecewise x w))) = b :=
          funext fun x => by simp only [a] at hc; rw [hc x, hc', hil]
        rw [heq] at hf'nc ⊢
        exact mem_union_left _ (mem_union_right _ (mem_nonConstSubfunctions.2 ⟨hb, hf'nc⟩))
    · by_cases hbc : IsConst b
      · obtain ⟨c, hc⟩ := isConst_iff_exists_forall_eq.1 hbc
        by_cases hcz : c = z
        · exfalso
          exact hf'nc fun x y => by dsimp only; simp only [b] at hc; rw [hc x, hc y, hcz, hzr, hzr]
        · have hc' : c = !z := by cases c <;> cases z <;> simp_all
          have heq : (fun x => φ (f (Y.piecewise x w)) (g (Y.piecewise x w))) = a :=
            funext fun x => by simp only [b] at hc; rw [hc x, hc', hir]
          rw [heq] at hf'nc ⊢
          exact mem_union_left _ (mem_union_left _ (mem_nonConstSubfunctions.2 ⟨ha, hf'nc⟩))
      · exact mem_union_right _ (mem_image₂.2
          ⟨a, mem_nonConstSubfunctions.2 ⟨ha, hac⟩, b, mem_nonConstSubfunctions.2 ⟨hb, hbc⟩, rfl⟩)
  have hcard : #(nonConstSubfunctions (fun x => φ (f x) (g x)) Y) ≤ #NF + #NG + #NF * #NG :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_image₂_le _ _ _)))
  nlinarith

/-- Helper: when a formula has no leaves in `Y`, it has zero non-constant subfunctions on `Y`. -/
private theorem card_nonConstSubfunctions_eq_zero {F : Formula signature n} {Y : Finset (Fin n)}
    (h0 : F.leafSizeIn Y = 0) : #(nonConstSubfunctions (F.eval interpretation) Y) = 0 := by
  rw [card_eq_zero]
  ext g
  simp only [mem_nonConstSubfunctions, notMem_empty, iff_false, not_and, not_not]
  exact fun hg => isConst_of_mem_subfunctions h0 hg

/-- Structural induction in negation normal form: a De Morgan formula in NNF with `ℓ` leaves in `Y`
has at most `2 ^ ℓ - 1` non-constant subfunctions on `Y`. -/
private theorem card_nonConstSubfunctions_add_one_le_of_isNNF {F : Formula signature n}
    (hnnf : F.IsNNF) (Y : Finset (Fin n)) :
    #(nonConstSubfunctions (F.eval interpretation) Y) + 1 ≤ 2 ^ F.leafSizeIn Y := by
  induction hnnf with
  | input i =>
    by_cases hi : i ∈ Y
    · have hsub : subfunctions ((input i : Formula signature n).eval interpretation) Y =
          {fun x => x i} := by
        ext g
        simp only [mem_subfunctions, eval_input, mem_singleton]
        exact ⟨fun ⟨z, hz⟩ => hz ▸ funext fun x => by simp [hi],
          fun hg => ⟨fun _ => false, hg ▸ funext fun x => by simp [hi]⟩⟩
      have hle : #(nonConstSubfunctions ((input i : Formula signature n).eval interpretation) Y) ≤
          1 :=
        (card_le_card fun _ hg => (mem_nonConstSubfunctions.1 hg).1).trans_eq
          (by rw [hsub, card_singleton])
      simp only [leafSizeIn_input, hi, ↓reduceIte, pow_one]
      omega
    · have h0 : (input i : Formula signature n).leafSizeIn Y = 0 := by simp [hi]
      rw [card_nonConstSubfunctions_eq_zero h0, h0, pow_zero]
      exact le_rfl
  | not_input i =>
    by_cases hi : i ∈ Y
    · have hsub : subfunctions (((input i : Formula signature n).not).eval interpretation) Y =
          {fun x => !(x i)} := by
        ext g
        simp only [mem_subfunctions, eval_not, eval_input, mem_singleton]
        exact ⟨fun ⟨z, hz⟩ => hz ▸ funext fun x => by simp [hi],
          fun hg => ⟨fun _ => false, hg ▸ funext fun x => by simp [hi]⟩⟩
      have hle :
          #(nonConstSubfunctions (((input i : Formula signature n).not).eval interpretation) Y) ≤
            1 :=
        (card_le_card fun _ hg => (mem_nonConstSubfunctions.1 hg).1).trans_eq
          (by rw [hsub, card_singleton])
      simp only [leafSizeIn_not, leafSizeIn_input, hi, ↓reduceIte, pow_one]
      omega
    · have h0 : ((input i : Formula signature n).not).leafSizeIn Y = 0 := by simp [hi]
      rw [card_nonConstSubfunctions_eq_zero h0, h0, pow_zero]
      exact le_rfl
  | const b =>
    have h0 : (const b : Formula signature n).leafSizeIn Y = 0 := leafSizeIn_const Y b
    rw [card_nonConstSubfunctions_eq_zero h0, h0, pow_zero]
    exact le_rfl
  | @and F G _ _ ihF ihG =>
    have hev : (F.and G).eval interpretation =
        fun x => F.eval interpretation x && G.eval interpretation x := funext fun _ => rfl
    rw [hev, leafSizeIn_and, pow_add]
    exact (card_nonConstSubfunctions_binary_le (· && ·) false (fun _ => rfl) Bool.and_false
      (fun _ => rfl) Bool.and_true _ _ Y).trans (Nat.mul_le_mul ihF ihG)
  | @or F G _ _ ihF ihG =>
    have hev : (F.or G).eval interpretation =
        fun x => F.eval interpretation x || G.eval interpretation x := funext fun _ => rfl
    rw [hev, leafSizeIn_or, pow_add]
    exact (card_nonConstSubfunctions_binary_le (· || ·) true (fun _ => rfl) Bool.or_true
      (fun _ => rfl) Bool.or_false _ _ Y).trans (Nat.mul_le_mul ihF ihG)

/-- **Sharp De Morgan subfunction lemma (non-constant count)**: a De Morgan formula with `ℓ` leaves
in `Y` has at most `2 ^ ℓ - 1` non-constant subfunctions on `Y`. -/
theorem card_nonConstSubfunctions_add_one_le (F : Formula signature n) (Y : Finset (Fin n)) :
    #(nonConstSubfunctions (F.eval interpretation) Y) + 1 ≤ 2 ^ F.leafSizeIn Y := by
  have hev : (F.nnf false).eval interpretation = F.eval interpretation := funext fun x => by simp
  rw [← hev, ← F.leafSizeIn_nnf false Y]
  exact card_nonConstSubfunctions_add_one_le_of_isNNF (F.isNNF_nnf false) Y

/-- **Sharp De Morgan subfunction lemma**: a De Morgan formula with `ℓ` leaves in `Y` has at most
`2 ^ ℓ + 1` subfunctions on `Y`. -/
theorem card_subfunctions_le_two_pow_add_one (F : Formula signature n) (Y : Finset (Fin n)) :
    #(subfunctions (F.eval interpretation) Y) ≤ 2 ^ F.leafSizeIn Y + 1 := by
  have h1 := card_subfunctions_le_card_nonConstSubfunctions_add_two (F.eval interpretation) Y
  have h2 := card_nonConstSubfunctions_add_one_le F Y
  omega

/-- **Sharp De Morgan Nečiporuk bound (product form)**: for pairwise-disjoint blocks `Y i`,
`∏ i ∈ s, (|subfunctions f (Y i)| - 1) ≤ 2 ^ L(f)`. -/
theorem prod_card_subfunctions_sub_one_le (f : BooleanFunction n) {ι : Type*} {s : Finset ι}
    {Y : ι → Finset (Fin n)} (hY : (s : Set ι).PairwiseDisjoint Y) :
    ∏ i ∈ s, (#(subfunctions f (Y i)) - 1) ≤ 2 ^ formulaSize f := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  rw [← hL, ← Formula.computes_iff.1 hF]
  calc ∏ i ∈ s, (#(subfunctions (F.eval interpretation) (Y i)) - 1)
      ≤ ∏ i ∈ s, 2 ^ F.leafSizeIn (Y i) :=
        prod_le_prod fun i _ => Nat.sub_le_of_le_add (card_subfunctions_le_two_pow_add_one F (Y i))
    _ = 2 ^ ∑ i ∈ s, F.leafSizeIn (Y i) := prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ F.leafSize := Nat.pow_le_pow_right (by decide) (F.sum_leafSizeIn_le_leafSize hY)

/-- **Sharp De Morgan Nečiporuk bound (real logarithmic form, unconditional)**:
`∑ i ∈ s, log₂ (|subfunctions f (Y i)| - 1) ≤ L(f)`. -/
theorem sum_logb_card_subfunctions_sub_one_le (f : BooleanFunction n) {ι : Type*} {s : Finset ι}
    {Y : ι → Finset (Fin n)} (hY : (s : Set ι).PairwiseDisjoint Y) :
    ∑ i ∈ s, Real.logb 2 ((#(subfunctions f (Y i)) : ℝ) - 1) ≤ (formulaSize f : ℝ) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  rw [← hL, ← Formula.computes_iff.1 hF]
  have hterm (i : ι) (_ : i ∈ s) :
      Real.logb 2 ((#(subfunctions (F.eval interpretation) (Y i)) : ℝ) - 1) ≤
        (F.leafSizeIn (Y i) : ℝ) := by
    have hle := card_subfunctions_le_two_pow_add_one F (Y i)
    rcases le_or_gt #(subfunctions (F.eval interpretation) (Y i)) 1 with hc1 | hc2
    · rcases Nat.eq_zero_or_pos #(subfunctions (F.eval interpretation) (Y i)) with hc0 | hcpos
      · rw [hc0]
        simp [Real.logb_neg_eq_logb]
      · have h1 : #(subfunctions (F.eval interpretation) (Y i)) = 1 := by omega
        rw [h1]
        simp
    · have hpos : (0 : ℝ) < (#(subfunctions (F.eval interpretation) (Y i)) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ #(subfunctions (F.eval interpretation) (Y i)) := by exact_mod_cast hc2
        linarith
      have hbound : (#(subfunctions (F.eval interpretation) (Y i)) : ℝ) - 1 ≤
          (2 : ℝ) ^ (F.leafSizeIn (Y i)) := by
        have : (#(subfunctions (F.eval interpretation) (Y i)) : ℝ) ≤
            (2 : ℝ) ^ (F.leafSizeIn (Y i)) + 1 := by exact_mod_cast hle
        linarith
      calc Real.logb 2 ((#(subfunctions (F.eval interpretation) (Y i)) : ℝ) - 1)
          ≤ Real.logb 2 ((2 : ℝ) ^ (F.leafSizeIn (Y i))) :=
            Real.logb_le_logb_of_le one_lt_two hpos hbound
        _ = (F.leafSizeIn (Y i) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  calc ∑ i ∈ s, Real.logb 2 ((#(subfunctions (F.eval interpretation) (Y i)) : ℝ) - 1)
      ≤ ∑ i ∈ s, (F.leafSizeIn (Y i) : ℝ) := sum_le_sum hterm
    _ = ((∑ i ∈ s, F.leafSizeIn (Y i) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (F.leafSize : ℝ) := by exact_mod_cast F.sum_leafSizeIn_le_leafSize hY

/-- **De Morgan Nečiporuk bound with factor `1 / 2`**: when `f` depends on at least one variable in
each pairwise-disjoint block `Y i`, `(1 / 2) * ∑ i ∈ s, log₂ |subfunctions f (Y i)| ≤ L(f)`. -/
theorem half_sum_logb_card_subfunctions_le (f : BooleanFunction n) {ι : Type*} {s : Finset ι}
    {Y : ι → Finset (Fin n)} (hY : (s : Set ι).PairwiseDisjoint Y)
    (hdep : ∀ i ∈ s, ¬ DependsOn f ((Y i)ᶜ : Finset (Fin n))) :
    ((1 : ℝ) / 2) * ∑ i ∈ s, Real.logb 2 (#(subfunctions f (Y i)) : ℝ) ≤ (formulaSize f : ℝ) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  have hterm (i : ι) (hi : i ∈ s) :
      Real.logb 2 (#(subfunctions f (Y i)) : ℝ) ≤ 2 * (F.leafSizeIn (Y i) : ℝ) := by
    have hl1 : 1 ≤ F.leafSizeIn (Y i) := one_le_leafSizeIn_of_not_dependsOn_compl hF (hdep i hi)
    have hcard_pos : 0 < #(subfunctions f (Y i)) :=
      card_pos.2 ⟨_, mem_subfunctions.2 ⟨fun _ => false, rfl⟩⟩
    have h2 : 2 ^ F.leafSizeIn (Y i) + 1 ≤ 2 ^ (2 * F.leafSizeIn (Y i)) := by
      have hpow1 : 1 ≤ 2 ^ F.leafSizeIn (Y i) := Nat.one_le_pow _ _ (by decide)
      have hpow2 : 2 * 2 ^ F.leafSizeIn (Y i) ≤ 2 ^ (2 * F.leafSizeIn (Y i)) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hle : #(subfunctions f (Y i)) ≤ 2 ^ (2 * F.leafSizeIn (Y i)) := by
      rw [← Formula.computes_iff.1 hF]
      exact (card_subfunctions_le_two_pow_add_one F (Y i)).trans h2
    calc Real.logb 2 (#(subfunctions f (Y i)) : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (2 * F.leafSizeIn (Y i))) :=
          Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hcard_pos) (by exact_mod_cast hle)
      _ = 2 * (F.leafSizeIn (Y i) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
          push_cast
          rfl
  have hsum : ∑ i ∈ s, Real.logb 2 (#(subfunctions f (Y i)) : ℝ) ≤ 2 * (F.leafSize : ℝ) := by
    calc ∑ i ∈ s, Real.logb 2 (#(subfunctions f (Y i)) : ℝ)
        ≤ ∑ i ∈ s, 2 * (F.leafSizeIn (Y i) : ℝ) := sum_le_sum hterm
      _ = 2 * ((∑ i ∈ s, F.leafSizeIn (Y i) : ℕ) : ℝ) := by rw [← mul_sum]; push_cast; rfl
      _ ≤ 2 * (F.leafSize : ℝ) := by
          gcongr
          exact_mod_cast F.sum_leafSizeIn_le_leafSize hY
  rw [← hL]
  linarith

/-- **Nečiporuk's subfunction lower bound** over any basis of fan-in at most two: if `F` computes
`f` and `f` depends on at least one variable in each pairwise-disjoint block `Y i`, then
`(1 / 4) * ∑ i ∈ s, log₂ |subfunctions f (Y i)| ≤ F.leafSize`. -/
theorem neciporuk_real_bound {σ : Signature} (harity : ∀ op, σ.Arity op ≤ 2)
    {I : Interpretation σ Bool} {f : BooleanFunction n} {F : Formula σ n}
    (hF : F.Computes I f) {ι : Type*} {s : Finset ι} {Y : ι → Finset (Fin n)}
    (hY : (s : Set ι).PairwiseDisjoint Y)
    (hdep : ∀ i ∈ s, ¬ DependsOn f ((Y i)ᶜ : Finset (Fin n))) :
    ((1 : ℝ) / 4) * ∑ i ∈ s, Real.logb 2 (#(subfunctions f (Y i)) : ℝ) ≤ (F.leafSize : ℝ) := by
  have hterm (i : ι) (hi : i ∈ s) :
      Real.logb 2 (#(subfunctions f (Y i)) : ℝ) + 2 ≤ 4 * (F.leafSizeIn (Y i) : ℝ) := by
    have hl1 : 1 ≤ F.leafSizeIn (Y i) := one_le_leafSizeIn_of_not_dependsOn_compl hF (hdep i hi)
    have hcard_pos : 0 < #(subfunctions f (Y i)) :=
      card_pos.2 ⟨_, mem_subfunctions.2 ⟨fun _ => false, rfl⟩⟩
    have h4 : 4 * #(subfunctions f (Y i)) ≤ 2 ^ (4 * F.leafSizeIn (Y i)) := by
      have h16 : (16 : ℕ) ^ F.leafSizeIn (Y i) = 2 ^ (4 * F.leafSizeIn (Y i)) := by
        rw [pow_mul]; norm_num
      rw [← h16, ← Formula.computes_iff.1 hF]
      exact four_mul_card_subfunctions_le harity I F (by omega)
    have hlog := Real.logb_le_logb_of_le one_lt_two
      (by positivity : (0 : ℝ) < 4 * (#(subfunctions f (Y i)) : ℝ))
      (by exact_mod_cast h4 : (4 : ℝ) * (#(subfunctions f (Y i)) : ℝ) ≤
        (2 : ℝ) ^ (4 * F.leafSizeIn (Y i)))
    have h4eq : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    rw [Real.logb_mul (by norm_num) (by positivity), h4eq, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_mul, Nat.cast_ofNat] at hlog
    linarith
  have hsum : ∑ i ∈ s, Real.logb 2 (#(subfunctions f (Y i)) : ℝ) ≤ 4 * (F.leafSize : ℝ) := by
    calc ∑ i ∈ s, Real.logb 2 (#(subfunctions f (Y i)) : ℝ)
        ≤ ∑ i ∈ s, (Real.logb 2 (#(subfunctions f (Y i)) : ℝ) + 2) :=
          sum_le_sum fun _ _ => by linarith
      _ ≤ ∑ i ∈ s, 4 * (F.leafSizeIn (Y i) : ℝ) := sum_le_sum hterm
      _ = 4 * ((∑ i ∈ s, F.leafSizeIn (Y i) : ℕ) : ℝ) := by rw [← mul_sum]; push_cast; rfl
      _ ≤ 4 * (F.leafSize : ℝ) := by
          gcongr
          exact_mod_cast F.sum_leafSizeIn_le_leafSize hY
  linarith

/-- **Unconditional Nečiporuk real-valued bound** over any basis of fan-in at most two (no
block-dependence hypothesis):
`(1 / 4) * ∑ i ∈ s, (log₂ |subfunctions f (Y i)| - 1) ≤ F.leafSize`. -/
theorem neciporuk_unconditional_real_bound {σ : Signature} (harity : ∀ op, σ.Arity op ≤ 2)
    {I : Interpretation σ Bool} {f : BooleanFunction n} {F : Formula σ n}
    (hF : F.Computes I f) {ι : Type*} {s : Finset ι} {Y : ι → Finset (Fin n)}
    (hY : (s : Set ι).PairwiseDisjoint Y) :
    ((1 : ℝ) / 4) * ∑ i ∈ s, (Real.logb 2 (#(subfunctions f (Y i)) : ℝ) - 1) ≤
      (F.leafSize : ℝ) := by
  have hterm (i : ι) (_ : i ∈ s) :
      Real.logb 2 (#(subfunctions f (Y i)) : ℝ) - 1 ≤ 4 * (F.leafSizeIn (Y i) : ℝ) := by
    have hcard_pos : 0 < #(subfunctions f (Y i)) :=
      card_pos.2 ⟨_, mem_subfunctions.2 ⟨fun _ => false, rfl⟩⟩
    have hle : #(subfunctions f (Y i)) ≤ 2 ^ (4 * F.leafSizeIn (Y i) + 1) := by
      have h16 : 2 * (16 : ℕ) ^ F.leafSizeIn (Y i) = 2 ^ (4 * F.leafSizeIn (Y i) + 1) := by
        rw [pow_succ, pow_mul, mul_comm]; norm_num
      rw [← h16, ← Formula.computes_iff.1 hF]
      exact card_subfunctions_le harity I F (Y i)
    have hlog := Real.logb_le_logb_of_le one_lt_two
      (by exact_mod_cast hcard_pos : (0 : ℝ) < (#(subfunctions f (Y i)) : ℝ))
      (by exact_mod_cast hle : (#(subfunctions f (Y i)) : ℝ) ≤
        (2 : ℝ) ^ (4 * F.leafSizeIn (Y i) + 1))
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at hlog
    linarith
  have hsum : ∑ i ∈ s, (Real.logb 2 (#(subfunctions f (Y i)) : ℝ) - 1) ≤ 4 * (F.leafSize : ℝ) := by
    calc ∑ i ∈ s, (Real.logb 2 (#(subfunctions f (Y i)) : ℝ) - 1)
        ≤ ∑ i ∈ s, 4 * (F.leafSizeIn (Y i) : ℝ) := sum_le_sum hterm
      _ = 4 * ((∑ i ∈ s, F.leafSizeIn (Y i) : ℕ) : ℝ) := by rw [← mul_sum]; push_cast; rfl
      _ ≤ 4 * (F.leafSize : ℝ) := by
          gcongr
          exact_mod_cast F.sum_leafSizeIn_le_leafSize hY
  linarith

/-- **Nečiporuk's subfunction lower bound on `formulaSize`**: when `f` depends on at least one
variable in each pairwise-disjoint block `Y i`,
`(1 / 4) * ∑ i ∈ s, log₂ |subfunctions f (Y i)| ≤ L(f)`. -/
theorem neciporuk_formulaSize_bound (f : BooleanFunction n) {ι : Type*} {s : Finset ι}
    {Y : ι → Finset (Fin n)} (hY : (s : Set ι).PairwiseDisjoint Y)
    (hdep : ∀ i ∈ s, ¬ DependsOn f ((Y i)ᶜ : Finset (Fin n))) :
    ((1 : ℝ) / 4) * ∑ i ∈ s, Real.logb 2 (#(subfunctions f (Y i)) : ℝ) ≤ (formulaSize f : ℝ) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  simpa only [hL] using neciporuk_real_bound Boolean.arity_le_two hF hY hdep

/-- Element distinctness on `m` blocks of `k` bits depends on every block whenever
`2 ≤ m ≤ 2 ^ k`. -/
theorem not_dependsOn_compl_elementDistinctness {m k : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (i : Fin m) :
    ¬ DependsOn (elementDistinctness m k) ((BitString.blockBits k i)ᶜ : Finset (Fin (m * k))) := by
  intro hdep
  let j₀ : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij₀ : j₀ ≠ i := by
    intro h
    have hval := congrArg Fin.val h
    by_cases h0 : i.val = 0
    · simp only [j₀, h0, ↓reduceIte] at hval
      omega
    · simp only [j₀, h0, ↓reduceIte] at hval
      exact h0 hval.symm
  let e : Fin m → BitString k := fun j => (BitString.equivFin k).symm ⟨j.val, j.isLt.trans_le hmk⟩
  have he_inj : Function.Injective e := fun a b hab =>
    Fin.ext (by simpa using congrArg Fin.val ((BitString.equivFin k).symm.injective hab))
  let x : BitString (m * k) := BitString.blocksEquiv.symm e
  let y : BitString (m * k) := BitString.blocksEquiv.symm fun j => if j = i then e j₀ else e j
  have hagree : ∀ p ∈ ((BitString.blockBits k i)ᶜ : Finset (Fin (m * k))), x p = y p := by
    intro p hp
    have hne : (finProdFinEquiv.symm p).1 ≠ i := by
      simpa [BitString.blockBits] using hp
    simp only [x, y, BitString.blocksEquiv_symm_apply, hne, ↓reduceIte]
  have hx : elementDistinctness m k x = true := by
    rw [elementDistinctness, decide_eq_true_iff, show BitString.block x = e from
      BitString.block_blocksEquiv_symm e]
    exact he_inj
  have hy : elementDistinctness m k y = false := by
    rw [elementDistinctness, decide_eq_false_iff_not]
    intro hinj
    have hby : BitString.block y = fun j => if j = i then e j₀ else e j :=
      BitString.block_blocksEquiv_symm _
    have heq : BitString.block y i = BitString.block y j₀ := by
      rw [hby]
      simp [hij₀]
    exact hij₀.symm (hinj heq)
  have hxy : elementDistinctness m k x = elementDistinctness m k y := hdep hagree
  rw [hx, hy] at hxy
  exact Bool.noConfusion hxy

/-- **Nečiporuk's real-valued bound for element distinctness** over any basis of fan-in at most
two: for `2 ≤ m ≤ 2 ^ t`, every formula computing `elementDistinctness m (t + t)` has leaf size at
least `m * (m - 1) * t / 4`. -/
theorem quarter_mul_le_leafSize_elementDistinctness {σ : Signature} (harity : ∀ op, σ.Arity op ≤ 2)
    {I : Interpretation σ Bool} {m t : ℕ} (hm2 : 2 ≤ m) (hmt : m ≤ 2 ^ t)
    {F : Formula σ (m * (t + t))} (hF : F.Computes I (elementDistinctness m (t + t))) :
    ((m * (m - 1) * t : ℕ) : ℝ) / 4 ≤ (F.leafSize : ℝ) := by
  have hm2t : m ≤ 2 ^ (t + t) := hmt.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right t t))
  have hbound := neciporuk_real_bound harity hF (s := univ)
    (BitString.pairwiseDisjoint_blockBits (t + t))
    (fun i _ => not_dependsOn_compl_elementDistinctness hm2 hm2t i)
  have hlog (i : Fin m) : ((t * (m - 1) : ℕ) : ℝ) ≤
      Real.logb 2 (#(subfunctions (elementDistinctness m (t + t))
        (BitString.blockBits (t + t) i)) : ℝ) := by
    have hpow := two_pow_le_card_subfunctions_elementDistinctness hmt i
    calc ((t * (m - 1) : ℕ) : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ (t * (m - 1))) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ ≤ Real.logb 2 (#(subfunctions (elementDistinctness m (t + t))
            (BitString.blockBits (t + t) i)) : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast hpow)
  have hsum : ((m * (m - 1) * t : ℕ) : ℝ) ≤
      ∑ i : Fin m, Real.logb 2 (#(subfunctions (elementDistinctness m (t + t))
        (BitString.blockBits (t + t) i)) : ℝ) := by
    calc ((m * (m - 1) * t : ℕ) : ℝ)
        = ∑ _i : Fin m, ((t * (m - 1) : ℕ) : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := sum_le_sum fun i _ => hlog i
  linarith

/-- **Sharp De Morgan Nečiporuk bound for element distinctness**: for `2 ≤ m ≤ 2 ^ t` and `1 ≤ t`,
`m * (t * (m - 1) - 1) ≤ formulaSize (elementDistinctness m (t + t))`. -/
theorem mul_sub_one_le_formulaSize_elementDistinctness {m t : ℕ} (hm2 : 2 ≤ m) (hmt : m ≤ 2 ^ t)
    (ht : 1 ≤ t) :
    m * (t * (m - 1) - 1) ≤ formulaSize (elementDistinctness m (t + t)) := by
  have hprod := prod_card_subfunctions_sub_one_le (elementDistinctness m (t + t)) (s := univ)
    (BitString.pairwiseDisjoint_blockBits (t + t))
  have hpos : 1 ≤ t * (m - 1) := Nat.mul_pos ht (by omega)
  have hpow : 2 ^ (m * (t * (m - 1) - 1)) ≤ 2 ^ formulaSize (elementDistinctness m (t + t)) := by
    calc 2 ^ (m * (t * (m - 1) - 1))
        = ∏ _i : Fin m, 2 ^ (t * (m - 1) - 1) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
      _ ≤ ∏ i : Fin m, (#(subfunctions (elementDistinctness m (t + t))
            (BitString.blockBits (t + t) i)) - 1) :=
          prod_le_prod fun i _ => by
            have hci := two_pow_le_card_subfunctions_elementDistinctness hmt i
            have h1 : 1 ≤ 2 ^ (t * (m - 1) - 1) := Nat.one_le_pow _ _ (by decide)
            have hmul : 2 * 2 ^ (t * (m - 1) - 1) = 2 ^ (t * (m - 1)) := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            omega
      _ ≤ 2 ^ formulaSize (elementDistinctness m (t + t)) := hprod
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 hpow

/-! ### Subbotovskaya's random-restriction shrinkage expectation inequalities -/

/-- Expanding a sum over `S ×ˢ (univ : Finset Bool)` into false and true branches. -/
private theorem sum_product_bool {α : Type*} (S : Finset α) (g : α → Bool → ℝ) :
    ∑ p ∈ S ×ˢ (univ : Finset Bool), g p.1 p.2 = ∑ i ∈ S, (g i false + g i true) := by
  rw [sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [show (univ : Finset Bool) = {false, true} by decide, sum_pair (by decide)]

/-- **Single-step Subbotovskaya expectation inequality** (for `L(f↾ρ) ≠ 1`): fixing a uniformly
random free coordinate of `ρ` to a uniformly random bit shrinks the expected formula size by a
factor of at most `1 - 3 / (2 * |ρ.free|)`. -/
theorem expect_formulaSize_restrict_update_le_of_ne_one (f : BooleanFunction n)
    {ρ : PartialAssignment (Fin n)} (hfree : ρ.free.Nonempty)
    (hne1 : formulaSize (f ∘ ρ.fill) ≠ 1) :
    (𝔼 p ∈ ρ.free ×ˢ (univ : Finset Bool),
        (formulaSize (f ∘ PartialAssignment.fill (update ρ p.1 (some p.2))) : ℝ)) ≤
      (1 - 3 / (2 * (#ρ.free : ℝ))) * (formulaSize (f ∘ ρ.fill) : ℝ) := by
  have hnat := sum_formulaSize_restrict_update_le f ρ
  simp only [hne1, ↓reduceIte] at hnat
  have hreal : ∑ i ∈ ρ.free,
      ((formulaSize (f ∘ PartialAssignment.fill (update ρ i (some false))) : ℝ) +
        (formulaSize (f ∘ PartialAssignment.fill (update ρ i (some true))) : ℝ)) +
      3 * (formulaSize (f ∘ ρ.fill) : ℝ) ≤
      2 * (#ρ.free : ℝ) * (formulaSize (f ∘ ρ.fill) : ℝ) := by
    exact_mod_cast hnat
  have hcard : #(ρ.free ×ˢ (univ : Finset Bool)) = 2 * #ρ.free := by
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  have hspos : (0 : ℝ) < (#ρ.free : ℝ) := by exact_mod_cast card_pos.2 hfree
  rw [Finset.expect_eq_sum_div_card,
    sum_product_bool ρ.free fun i b =>
      (formulaSize (f ∘ PartialAssignment.fill (update ρ i (some b))) : ℝ),
    hcard, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  have h1 : (1 - 3 / (2 * (#ρ.free : ℝ))) * (formulaSize (f ∘ ρ.fill) : ℝ) *
      (2 * (#ρ.free : ℝ)) =
      (2 * (#ρ.free : ℝ) - 3) * (formulaSize (f ∘ ρ.fill) : ℝ) := by
    field_simp
  rw [h1]
  linarith

/-- **Single-step Subbotovskaya expectation inequality** (all formula sizes, shifted by `1 / 3`):
for every nonempty free set,
`𝔼_{(i, b)} [L(f↾(ρ[i:=b]))] - 1 / 3 ≤ (1 - 3 / (2 * |ρ.free|)) * (L(f↾ρ) - 1 / 3)`. -/
theorem expect_formulaSize_restrict_update_sub_le (f : BooleanFunction n)
    {ρ : PartialAssignment (Fin n)} (hfree : ρ.free.Nonempty) :
    (𝔼 p ∈ ρ.free ×ˢ (univ : Finset Bool),
        (formulaSize (f ∘ PartialAssignment.fill (update ρ p.1 (some p.2))) : ℝ)) - 1 / 3 ≤
      (1 - 3 / (2 * (#ρ.free : ℝ))) * ((formulaSize (f ∘ ρ.fill) : ℝ) - 1 / 3) := by
  have hnat := sum_formulaSize_restrict_update_le f ρ
  have hreal : ∑ i ∈ ρ.free,
      ((formulaSize (f ∘ PartialAssignment.fill (update ρ i (some false))) : ℝ) +
        (formulaSize (f ∘ PartialAssignment.fill (update ρ i (some true))) : ℝ)) +
      3 * (formulaSize (f ∘ ρ.fill) : ℝ) ≤
      2 * (#ρ.free : ℝ) * (formulaSize (f ∘ ρ.fill) : ℝ) + 1 := by
    split_ifs at hnat with h1
    · have : ∑ i ∈ ρ.free,
          ((formulaSize (f ∘ PartialAssignment.fill (update ρ i (some false))) : ℝ) +
            (formulaSize (f ∘ PartialAssignment.fill (update ρ i (some true))) : ℝ)) + 2 ≤
          2 * (#ρ.free : ℝ) * (formulaSize (f ∘ ρ.fill) : ℝ) := by
        exact_mod_cast hnat
      rw [h1, Nat.cast_one] at this ⊢
      linarith
    · have : ∑ i ∈ ρ.free,
          ((formulaSize (f ∘ PartialAssignment.fill (update ρ i (some false))) : ℝ) +
            (formulaSize (f ∘ PartialAssignment.fill (update ρ i (some true))) : ℝ)) +
          3 * (formulaSize (f ∘ ρ.fill) : ℝ) ≤
          2 * (#ρ.free : ℝ) * (formulaSize (f ∘ ρ.fill) : ℝ) := by
        exact_mod_cast hnat
      linarith
  have hcard : #(ρ.free ×ˢ (univ : Finset Bool)) = 2 * #ρ.free := by
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  have hspos : (0 : ℝ) < (#ρ.free : ℝ) := by exact_mod_cast card_pos.2 hfree
  rw [Finset.expect_eq_sum_div_card,
    sum_product_bool ρ.free fun i b =>
      (formulaSize (f ∘ PartialAssignment.fill (update ρ i (some b))) : ℝ),
    hcard, Nat.cast_mul, Nat.cast_ofNat]
  have hdiv : (∑ i ∈ ρ.free,
      ((formulaSize (f ∘ PartialAssignment.fill (update ρ i (some false))) : ℝ) +
        (formulaSize (f ∘ PartialAssignment.fill (update ρ i (some true))) : ℝ))) /
      (2 * (#ρ.free : ℝ)) ≤
      (2 * (#ρ.free : ℝ) * (formulaSize (f ∘ ρ.fill) : ℝ) -
        3 * (formulaSize (f ∘ ρ.fill) : ℝ) + 1) / (2 * (#ρ.free : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have halg : (2 * (#ρ.free : ℝ) * (formulaSize (f ∘ ρ.fill) : ℝ) -
      3 * (formulaSize (f ∘ ρ.fill) : ℝ) + 1) / (2 * (#ρ.free : ℝ)) - 1 / 3 =
      (1 - 3 / (2 * (#ρ.free : ℝ))) * ((formulaSize (f ∘ ρ.fill) : ℝ) - 1 / 3) := by
    field_simp
    ring
  linarith

/-- Algebraic one-step comparison: for `k ≥ 1`,
`(2 k - 1) / (2 (k + 1)) ≤ (k / (k + 1)) ^ (3 / 2)`. -/
private theorem single_step_factor_le_rpow {k : ℕ} (hk : 1 ≤ k) :
    (2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1)) ≤
      ((k : ℝ) / ((k : ℝ) + 1)) ^ ((3 : ℝ) / 2) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrhs_nonneg : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ ((3 : ℝ) / 2) := by positivity
  have hsq : ((2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))) ^ 2 ≤
      (((k : ℝ) / ((k : ℝ) + 1)) ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast (((k : ℝ) / ((k : ℝ) + 1)) ^ ((3 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by positivity), show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hrhs_nonneg)

/-- **Subbotovskaya's fixed-size shrinkage expectation inequality (shifted form)**: for every
`k ≤ #ρ₀.free` with `0 < #ρ₀.free`,
`max 0 (𝔼_{ρ ∈ ρ₀.extensions k} [L(f↾ρ)] - 1/3) ≤
  (k / |ρ₀.free|) ^ (3/2) * max 0 (L(f↾ρ₀) - 1/3)`. -/
theorem expect_extensions_formulaSize_sub_le (f : BooleanFunction n)
    (ρ₀ : PartialAssignment (Fin n)) {k : ℕ} (hk : k ≤ #ρ₀.free) (hs : 0 < #ρ₀.free) :
    max (0 : ℝ) ((𝔼 ρ ∈ ρ₀.extensions k, (formulaSize (f ∘ ρ.fill) : ℝ)) - 1 / 3) ≤
      ((k : ℝ) / (#ρ₀.free : ℝ)) ^ ((3 : ℝ) / 2) *
        max (0 : ℝ) ((formulaSize (f ∘ ρ₀.fill) : ℝ) - 1 / 3) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hzero : ∀ ρ ∈ ρ₀.extensions 0, (formulaSize (f ∘ ρ.fill) : ℝ) = 0 := by
      intro ρ hρ
      have hfe : ρ.free = ∅ := card_eq_zero.1 (PartialAssignment.mem_extensions.1 hρ).2
      have hdep : DependsOn (f ∘ ρ.fill) ∅ := by
        simpa [hfe] using PartialAssignment.dependsOn_comp_fill_free f ρ
      rw [formulaSize_eq_zero_of_dependsOn_empty hdep, Nat.cast_zero]
    rw [expect_congr rfl hzero, expect_const_zero]
    have hl : max (0 : ℝ) (0 - 1 / 3) = 0 := max_eq_left (by norm_num)
    rw [hl]
    positivity
  · set s := #ρ₀.free
    obtain ⟨d, hd⟩ : ∃ d, k + d = s := ⟨s - k, by omega⟩
    induction d generalizing k with
    | zero =>
      have hks : k = s := by omega
      subst hks
      have hexts : ρ₀.extensions s = {ρ₀} := by
        ext ρ
        simp only [PartialAssignment.mem_extensions, mem_singleton]
        refine ⟨fun ⟨hext, hfree⟩ => ?_, fun h => h.symm ▸ ⟨.refl ρ₀, rfl⟩⟩
        have hsub : ρ.free = ρ₀.free := eq_of_subset_of_card_le hext.free_subset (by rw [hfree])
        funext i
        by_cases hi : i ∈ ρ₀.free
        · have hi' : i ∈ ρ.free := hsub ▸ hi
          rw [PartialAssignment.mem_free.1 hi, PartialAssignment.mem_free.1 hi']
        · obtain ⟨c, hc⟩ :=
            Option.ne_none_iff_exists'.1 fun h => hi (PartialAssignment.mem_free.2 h)
          rw [hc, hext i c hc]
      rw [hexts, expect_singleton, div_self (by exact_mod_cast hs.ne'), Real.one_rpow, one_mul]
    | succ d ih =>
      set t := k + 1
      have hts : t ≤ s := by omega
      have hih := ih (by omega) hts (by omega)
      set S_t : ℝ := ∑ ρ ∈ ρ₀.extensions t, (formulaSize (f ∘ ρ.fill) : ℝ)
      set N_t : ℝ := (#(ρ₀.extensions t) : ℝ)
      set S_k : ℝ := ∑ ρ ∈ ρ₀.extensions k, (formulaSize (f ∘ ρ.fill) : ℝ)
      set N_k : ℝ := (#(ρ₀.extensions k) : ℝ)
      have hNt_pos : 0 < N_t := by
        have : 0 < #(ρ₀.extensions t) := by
          rw [PartialAssignment.card_extensions]
          exact Nat.mul_pos (Nat.choose_pos hts) (by positivity)
        exact Nat.cast_pos.2 this
      have hNk_pos : 0 < N_k := by
        have : 0 < #(ρ₀.extensions k) := by
          rw [PartialAssignment.card_extensions]
          exact Nat.mul_pos (Nat.choose_pos hk) (by positivity)
        exact Nat.cast_pos.2 this
      have hstep_nat : (s - k) * ∑ ρ ∈ ρ₀.extensions k, formulaSize (f ∘ ρ.fill) ≤
          (2 * t - 3) * ∑ ρ ∈ ρ₀.extensions t, formulaSize (f ∘ ρ.fill) + #(ρ₀.extensions t) := by
        rw [← Nat.add_sub_cancel k 1,
          ← PartialAssignment.sum_extensions_update ρ₀ (by omega : 1 ≤ t)
            (fun ρ => formulaSize (f ∘ ρ.fill))]
        calc ∑ ρ ∈ ρ₀.extensions t, ∑ i ∈ ρ.free,
              (formulaSize (f ∘ PartialAssignment.fill (update ρ i (some false))) +
                formulaSize (f ∘ PartialAssignment.fill (update ρ i (some true))))
            ≤ ∑ ρ ∈ ρ₀.extensions t,
              ((2 * #ρ.free - 3) * formulaSize (f ∘ ρ.fill) + 1) :=
              sum_le_sum fun ρ _ => sum_formulaSize_restrict_update_le_add_one f ρ
          _ = ∑ ρ ∈ ρ₀.extensions t, ((2 * t - 3) * formulaSize (f ∘ ρ.fill) + 1) :=
              sum_congr rfl fun ρ hρ => by rw [(PartialAssignment.mem_extensions.1 hρ).2]
          _ = (2 * t - 3) * ∑ ρ ∈ ρ₀.extensions t, formulaSize (f ∘ ρ.fill) +
                #(ρ₀.extensions t) := by
              rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one]
      have hcard_nat : (s - k) * #(ρ₀.extensions k) = 2 * t * #(ρ₀.extensions t) := by
        simpa [t] using PartialAssignment.mul_card_extensions_sub_one ρ₀ (by omega : 1 ≤ t)
      have hsk_pos : (0 : ℝ) < (s : ℝ) - (k : ℝ) := by
        have : k < s := by omega
        exact_mod_cast Nat.sub_pos_of_lt this
      have hstep_real : ((s : ℝ) - (k : ℝ)) * S_k ≤ (2 * (t : ℝ) - 3) * S_t + N_t := by
        have h1 : (((s - k) * ∑ ρ ∈ ρ₀.extensions k, formulaSize (f ∘ ρ.fill) : ℕ) : ℝ) ≤
            (((2 * t - 3) * ∑ ρ ∈ ρ₀.extensions t, formulaSize (f ∘ ρ.fill) +
              #(ρ₀.extensions t) : ℕ) : ℝ) := by
          exact_mod_cast hstep_nat
        have hsk_cast : ((s - k : ℕ) : ℝ) = (s : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        have h2t_cast : ((2 * t - 3 : ℕ) : ℝ) = 2 * (t : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
        push_cast [hsk_cast, h2t_cast] at h1
        exact h1
      have hcard_real : ((s : ℝ) - (k : ℝ)) * N_k = 2 * (t : ℝ) * N_t := by
        have h1 : (((s - k) * #(ρ₀.extensions k) : ℕ) : ℝ) =
            ((2 * t * #(ρ₀.extensions t) : ℕ) : ℝ) := by
          exact_mod_cast hcard_nat
        have hsk_cast : ((s - k : ℕ) : ℝ) = (s : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        push_cast [hsk_cast] at h1
        exact h1
      have hEk : 𝔼 ρ ∈ ρ₀.extensions k, (formulaSize (f ∘ ρ.fill) : ℝ) = S_k / N_k := by
        rw [Finset.expect_eq_sum_div_card]
      have hEt : 𝔼 ρ ∈ ρ₀.extensions t, (formulaSize (f ∘ ρ.fill) : ℝ) = S_t / N_t := by
        rw [Finset.expect_eq_sum_div_card]
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hrec : S_k / N_k - 1 / 3 ≤
          ((2 * (t : ℝ) - 3) / (2 * (t : ℝ))) * (S_t / N_t - 1 / 3) := by
        have hdiv : S_k / N_k ≤ ((2 * (t : ℝ) - 3) * S_t + N_t) / (2 * (t : ℝ) * N_t) := by
          rw [← hcard_real]
          have h1 : S_k / N_k = (((s : ℝ) - (k : ℝ)) * S_k) / (((s : ℝ) - (k : ℝ)) * N_k) := by
            field_simp [hsk_pos.ne', hNk_pos.ne']
          rw [h1]
          exact div_le_div_of_nonneg_right hstep_real (by positivity)
        have halg : ((2 * (t : ℝ) - 3) * S_t + N_t) / (2 * (t : ℝ) * N_t) - 1 / 3 =
            ((2 * (t : ℝ) - 3) / (2 * (t : ℝ))) * (S_t / N_t - 1 / 3) := by
          field_simp [ht_pos.ne', hNt_pos.ne']
          ring
        linarith
      have hfac_nonneg : 0 ≤ (2 * (t : ℝ) - 3) / (2 * (t : ℝ)) := by
        have : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
        exact div_nonneg (by linarith) (by positivity)
      have hmax : max (0 : ℝ) (S_k / N_k - 1 / 3) ≤
          ((2 * (t : ℝ) - 3) / (2 * (t : ℝ))) * max (0 : ℝ) (S_t / N_t - 1 / 3) :=
        max_le (by positivity)
          (hrec.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hfac_nonneg))
      have hfac_le : (2 * (t : ℝ) - 3) / (2 * (t : ℝ)) ≤
          ((k : ℝ) / (t : ℝ)) ^ ((3 : ℝ) / 2) := by
        have ht_eq : (t : ℝ) = (k : ℝ) + 1 := by simp [t]
        rw [ht_eq]
        convert single_step_factor_le_rpow hk1 using 1
        ring
      have hmul_rpow : ((k : ℝ) / (t : ℝ)) ^ ((3 : ℝ) / 2) *
          ((t : ℝ) / (s : ℝ)) ^ ((3 : ℝ) / 2) =
          ((k : ℝ) / (s : ℝ)) ^ ((3 : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp [ht_pos.ne']
      rw [hEk]
      rw [hEt] at hih
      calc max (0 : ℝ) (S_k / N_k - 1 / 3)
          ≤ ((2 * (t : ℝ) - 3) / (2 * (t : ℝ))) * max (0 : ℝ) (S_t / N_t - 1 / 3) := hmax
        _ ≤ ((k : ℝ) / (t : ℝ)) ^ ((3 : ℝ) / 2) * max (0 : ℝ) (S_t / N_t - 1 / 3) :=
            mul_le_mul_of_nonneg_right hfac_le (le_max_left _ _)
        _ ≤ ((k : ℝ) / (t : ℝ)) ^ ((3 : ℝ) / 2) *
            (((t : ℝ) / (s : ℝ)) ^ ((3 : ℝ) / 2) *
              max (0 : ℝ) ((formulaSize (f ∘ ρ₀.fill) : ℝ) - 1 / 3)) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = ((k : ℝ) / (s : ℝ)) ^ ((3 : ℝ) / 2) *
            max (0 : ℝ) ((formulaSize (f ∘ ρ₀.fill) : ℝ) - 1 / 3) := by
            rw [← mul_assoc, hmul_rpow]

/-- **Subbotovskaya's fixed-size shrinkage expectation inequality** over extensions of `ρ₀`:
for `k ≤ #ρ₀.free` with `0 < #ρ₀.free`,
`𝔼_{ρ ∈ ρ₀.extensions k} [L(f↾ρ)] ≤ (k / |ρ₀.free|) ^ (3 / 2) * L(f↾ρ₀) + 1 / 3`. -/
theorem expect_extensions_formulaSize_le (f : BooleanFunction n)
    (ρ₀ : PartialAssignment (Fin n)) {k : ℕ} (hk : k ≤ #ρ₀.free) (hs : 0 < #ρ₀.free) :
    (𝔼 ρ ∈ ρ₀.extensions k, (formulaSize (f ∘ ρ.fill) : ℝ)) ≤
      ((k : ℝ) / (#ρ₀.free : ℝ)) ^ ((3 : ℝ) / 2) * (formulaSize (f ∘ ρ₀.fill) : ℝ) + 1 / 3 := by
  have h := expect_extensions_formulaSize_sub_le f ρ₀ hk hs
  have hle : max (0 : ℝ) ((formulaSize (f ∘ ρ₀.fill) : ℝ) - 1 / 3) ≤
      (formulaSize (f ∘ ρ₀.fill) : ℝ) :=
    max_le (Nat.cast_nonneg _) (by linarith)
  have h1 : (𝔼 ρ ∈ ρ₀.extensions k, (formulaSize (f ∘ ρ.fill) : ℝ)) - 1 / 3 ≤
      ((k : ℝ) / (#ρ₀.free : ℝ)) ^ ((3 : ℝ) / 2) * (formulaSize (f ∘ ρ₀.fill) : ℝ) :=
    (le_max_right _ _).trans (h.trans (mul_le_mul_of_nonneg_left hle (by positivity)))
  linarith

/-- **Subbotovskaya's fixed-size shrinkage expectation inequality** over all restrictions with `k`
free variables: for `0 < n` and `k ≤ n`,
`𝔼_{ρ ∈ withFree (Fin n) k} [L(f↾ρ)] ≤ (k / n) ^ (3 / 2) * L(f) + 1 / 3`. -/
theorem expect_withFree_formulaSize_le (f : BooleanFunction n) {k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    (𝔼 ρ ∈ PartialAssignment.withFree (Fin n) k, (formulaSize (f ∘ ρ.fill) : ℝ)) ≤
      ((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) * (formulaSize f : ℝ) + 1 / 3 := by
  have h := expect_extensions_formulaSize_le f PartialAssignment.empty
    (by simpa using hk) (by simpa using hn)
  have hfun : f ∘ PartialAssignment.empty.fill = f := funext fun x => rfl
  simpa only [PartialAssignment.free_empty, card_univ, Fintype.card_fin, hfun] using h

/-! ### Independent `p`-random restrictions and dimension-free shrinkage expectation -/

/-- The probability mass of a partial assignment `ρ` under the independent `p`-random restriction
distribution `R_p`, in which each coordinate is independently left free with probability `p` and
fixed to `false` or `true` with probability `(1 - p) / 2` each. -/
noncomputable def randomRestrictionWeight (p : ℝ) (ρ : PartialAssignment (Fin n)) : ℝ :=
  p ^ #ρ.free * ((1 - p) / 2) ^ (n - #ρ.free)

/-- The expectation of an observable `g` under the independent `p`-random restriction `R_p`. -/
noncomputable def randomRestrictionExpect (p : ℝ) (g : PartialAssignment (Fin n) → ℝ) : ℝ :=
  ∑ ρ : PartialAssignment (Fin n), randomRestrictionWeight p ρ * g ρ

theorem randomRestrictionWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : PartialAssignment (Fin n)) : 0 ≤ randomRestrictionWeight p ρ := by
  unfold randomRestrictionWeight
  have : 0 ≤ (1 - p) / 2 := by linarith
  positivity

/-- The binomial probabilities for `Bin(N, p)` sum to `1`. -/
private theorem sum_binomial_eq_one (N : ℕ) (p : ℝ) :
    ∑ k ∈ range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) = 1 := by
  have h := (add_pow p (1 - p) N).symm
  rw [add_sub_cancel, one_pow] at h
  exact (sum_congr rfl fun _ _ => by ring).trans h

/-- Grouping the expectation under `R_p` by the number `k = |ρ.free|` of surviving free
coordinates (law of total expectation). -/
theorem randomRestrictionExpect_eq_sum_withFree (p : ℝ) (g : PartialAssignment (Fin n) → ℝ) :
    randomRestrictionExpect p g =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
          (𝔼 ρ ∈ PartialAssignment.withFree (Fin n) k, g ρ) := by
  unfold randomRestrictionExpect
  rw [← sum_fiberwise_of_maps_to (g := fun ρ : PartialAssignment (Fin n) => #ρ.free)
    (t := range (n + 1)) (fun ρ _ => mem_range.2 (Nat.lt_succ_of_le (by
      simpa using card_le_univ ρ.free)))]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hfilter : (univ.filter fun ρ : PartialAssignment (Fin n) => #ρ.free = k) =
      PartialAssignment.withFree (Fin n) k := by
    ext ρ
    simp
  rw [hfilter]
  have hw (ρ : PartialAssignment (Fin n)) (hρ : ρ ∈ PartialAssignment.withFree (Fin n) k) :
      randomRestrictionWeight p ρ = p ^ k * ((1 - p) / 2) ^ (n - k) := by
    rw [randomRestrictionWeight, PartialAssignment.mem_withFree.1 hρ]
  rw [sum_congr rfl fun ρ hρ => by rw [hw ρ hρ], ← mul_sum, Finset.expect_eq_sum_div_card]
  have hcard : (#(PartialAssignment.withFree (Fin n) k) : ℝ) =
      (n.choose k : ℝ) * (2 : ℝ) ^ (n - k) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    push_cast
    rfl
  have hch_ne : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  rw [div_pow, hcard]
  field_simp [hch_ne]

/-- The weights of `R_p` sum to `1` for every `p : ℝ`. -/
@[simp] theorem sum_randomRestrictionWeight (n : ℕ) (p : ℝ) :
    ∑ ρ : PartialAssignment (Fin n), randomRestrictionWeight p ρ = 1 := by
  have h := randomRestrictionExpect_eq_sum_withFree (n := n) p (fun _ => (1 : ℝ))
  simp only [randomRestrictionExpect, mul_one] at h
  rw [h]
  refine (sum_congr rfl fun k hk => ?_).trans (sum_binomial_eq_one n p)
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hne : (PartialAssignment.withFree (Fin n) k).Nonempty := by
    rw [← card_pos, PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hkn) (by positivity)
  rw [Finset.expect_const hne, mul_one]

/-- The expectation of a constant under `R_p` is that constant. -/
@[simp] theorem randomRestrictionExpect_const (p c : ℝ) :
    randomRestrictionExpect (n := n) p (fun _ => c) = c := by
  unfold randomRestrictionExpect
  rw [← sum_mul, sum_randomRestrictionWeight, one_mul]

/-- Monotonicity of expectation under `R_p`. -/
theorem randomRestrictionExpect_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g h : PartialAssignment (Fin n) → ℝ} (hle : ∀ ρ, g ρ ≤ h ρ) :
    randomRestrictionExpect p g ≤ randomRestrictionExpect p h :=
  sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hle ρ) (randomRestrictionWeight_nonneg hp0 hp1 ρ)

/-- Splitting a partial assignment on `Fin (n + m)` into its prefix on `Fin n` and suffix on `Fin m`
splits its free-set cardinality additively. -/
private theorem card_free_addCases {m : ℕ} (ρ₁ : PartialAssignment (Fin n))
    (ρ₂ : PartialAssignment (Fin m)) :
    #(PartialAssignment.free (Fin.addCases ρ₁ ρ₂)) = #ρ₁.free + #ρ₂.free := by
  have heq : PartialAssignment.free (Fin.addCases ρ₁ ρ₂) =
      ρ₁.free.map (Fin.castAddEmb m) ∪ ρ₂.free.map (Fin.natAddEmb n) := by
    ext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [PartialAssignment.mem_free, Fin.addCases_left, mem_union, mem_map,
        Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      refine ⟨fun h => Or.inl ⟨i, h, rfl⟩, ?_⟩
      rintro (⟨i', hi', h⟩ | ⟨i', _, h⟩)
      · exact (Fin.castAdd_injective n m h) ▸ hi'
      · have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
    · simp only [PartialAssignment.mem_free, Fin.addCases_right, mem_union, mem_map,
        Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      refine ⟨fun h => Or.inr ⟨i, h, rfl⟩, ?_⟩
      rintro (⟨i', _, h⟩ | ⟨i', hi', h⟩)
      · have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
      · exact (Fin.natAdd_injective m n h) ▸ hi'
  have hdisj : Disjoint (ρ₁.free.map (Fin.castAddEmb m)) (ρ₂.free.map (Fin.natAddEmb n)) := by
    rw [disjoint_left]
    intro j hj₁ hj₂
    obtain ⟨i₁, _, rfl⟩ := mem_map.1 hj₁
    obtain ⟨i₂, _, h⟩ := mem_map.1 hj₂
    have := congrArg Fin.val h
    simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  rw [heq, card_union_of_disjoint hdisj, card_map, card_map]

/-- Marginal invariance of `R_p`: adding `m` dummy coordinates does not change the expectation of a
function depending only on the first `n` coordinates. -/
theorem randomRestrictionExpect_comp_castAdd (p : ℝ) (m : ℕ)
    (g : PartialAssignment (Fin n) → ℝ) :
    randomRestrictionExpect (n := n + m) p (fun ρ => g (ρ ∘ Fin.castAdd m)) =
      randomRestrictionExpect (n := n) p g := by
  let e : PartialAssignment (Fin n) × PartialAssignment (Fin m) ≃
      PartialAssignment (Fin (n + m)) :=
    { toFun := fun q => Fin.addCases q.1 q.2
      invFun := fun ρ => (ρ ∘ Fin.castAdd m, ρ ∘ Fin.natAdd n)
      left_inv := fun ⟨ρ₁, ρ₂⟩ => by ext i <;> simp
      right_inv := fun ρ => funext fun j =>
        Fin.addCases (fun _ => by simp) (fun _ => by simp) j }
  unfold randomRestrictionExpect
  rw [← Fintype.sum_equiv e (fun q => randomRestrictionWeight p (e q) * g (e q ∘ Fin.castAdd m))
    (fun ρ => randomRestrictionWeight p ρ * g (ρ ∘ Fin.castAdd m)) (fun _ => rfl),
    Fintype.sum_prod_type]
  have hweight (ρ₁ : PartialAssignment (Fin n)) (ρ₂ : PartialAssignment (Fin m)) :
      randomRestrictionWeight p (Fin.addCases ρ₁ ρ₂) =
        randomRestrictionWeight p ρ₁ * randomRestrictionWeight p ρ₂ := by
    unfold randomRestrictionWeight
    have hc := card_free_addCases ρ₁ ρ₂
    have h1 : #ρ₁.free ≤ n := by simpa using card_le_univ ρ₁.free
    have h2 : #ρ₂.free ≤ m := by simpa using card_le_univ ρ₂.free
    have hsub : n + m - (#ρ₁.free + #ρ₂.free) = (n - #ρ₁.free) + (m - #ρ₂.free) := by omega
    rw [hc, hsub, pow_add, pow_add]
    ring
  have hcomp (ρ₁ : PartialAssignment (Fin n)) (ρ₂ : PartialAssignment (Fin m)) :
      Fin.addCases ρ₁ ρ₂ ∘ Fin.castAdd m = ρ₁ := funext fun _ => by simp
  simp_rw [e, Equiv.coe_fn_mk, hweight, hcomp]
  refine sum_congr rfl fun ρ₁ _ => ?_
  calc ∑ ρ₂ : PartialAssignment (Fin m),
        randomRestrictionWeight p ρ₁ * randomRestrictionWeight p ρ₂ * g ρ₁
      = (∑ ρ₂ : PartialAssignment (Fin m), randomRestrictionWeight p ρ₂) *
          (randomRestrictionWeight p ρ₁ * g ρ₁) := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring
    _ = randomRestrictionWeight p ρ₁ * g ρ₁ := by rw [sum_randomRestrictionWeight, one_mul]

/-- First moment of the binomial distribution `Bin(N, p)`. -/
private theorem sum_binomial_mul_k (N : ℕ) (p : ℝ) :
    ∑ k ∈ range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * (k : ℝ) = (N : ℝ) * p := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm (k : ℕ) (_ : k ∈ range (N + 1)) :
        ((N + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N + 1 - (k + 1)) *
          ((k + 1 : ℕ) : ℝ) =
        ((N + 1 : ℕ) : ℝ) * p * ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) := by
      have hch : ((N + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((N + 1 : ℕ) : ℝ) * (N.choose k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq N k).symm
      rw [Nat.add_sub_add_right, pow_succ]
      linear_combination p ^ k * p * (1 - p) ^ (N - k) * hch
    rw [sum_congr rfl hterm, ← mul_sum, sum_binomial_eq_one, mul_one]

/-- Second moment of the binomial distribution `Bin(N, p)`:
`𝔼[K ^ 2] = N * p * (1 - p) + (N * p) ^ 2`. -/
private theorem sum_binomial_mul_k_sq (N : ℕ) (p : ℝ) :
    ∑ k ∈ range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * (k : ℝ) ^ 2 =
      (N : ℝ) * p * (1 - p) + ((N : ℝ) * p) ^ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    have hterm (k : ℕ) (_ : k ∈ range (N + 1)) :
        ((N + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N + 1 - (k + 1)) *
          ((k + 1 : ℕ) : ℝ) ^ 2 =
        ((N + 1 : ℕ) : ℝ) * p *
          ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * (k : ℝ) +
            (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) := by
      have hch : ((N + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((N + 1 : ℕ) : ℝ) * (N.choose k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq N k).symm
      rw [Nat.add_sub_add_right, pow_succ, sq, Nat.cast_add, Nat.cast_one]
      have hch' : ((N + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
          ((N + 1 : ℕ) : ℝ) * (N.choose k : ℝ) := by simpa using hch
      linear_combination p ^ k * p * (1 - p) ^ (N - k) * ((k : ℝ) + 1) * hch'
    rw [sum_congr rfl hterm, ← mul_sum, sum_add_distrib, sum_binomial_mul_k, sum_binomial_eq_one,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Cauchy–Schwarz bound on the `(3 / 2)`-th moment of a normalized binomial variable `K / N`:
`𝔼[(K / N) ^ (3 / 2)] ≤ √(p ^ 3 + p ^ 2 * (1 - p) / N)`. -/
private theorem sum_binomial_rpow_three_halves_le {N : ℕ} (hN : 0 < N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ k ∈ range (N + 1),
        (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((k : ℝ) / (N : ℝ)) ^ ((3 : ℝ) / 2) ≤
      Real.sqrt (p ^ 3 + p ^ 2 * (1 - p) / (N : ℝ)) := by
  let w (k : ℕ) : ℝ := (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
  have hw (k : ℕ) : 0 ≤ w k := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (N + 1))
    (fun k => Real.sqrt (w k) * (k : ℝ)) (fun k => Real.sqrt (w k) * Real.sqrt (k : ℝ))
  have hlhs :
      ∑ k ∈ range (N + 1),
          (Real.sqrt (w k) * (k : ℝ)) * (Real.sqrt (w k) * Real.sqrt (k : ℝ)) =
        ∑ k ∈ range (N + 1), w k * (k : ℝ) ^ ((3 : ℝ) / 2) := by
    refine sum_congr rfl fun k _ => ?_
    have hk_rpow : (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) ^ ((3 : ℝ) / 2) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
        calc (k : ℝ) * Real.sqrt (k : ℝ)
            = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = (k : ℝ) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hkp 1 (1 / 2)).symm
          _ = (k : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
    calc (Real.sqrt (w k) * (k : ℝ)) * (Real.sqrt (w k) * Real.sqrt (k : ℝ))
        = (Real.sqrt (w k) * Real.sqrt (w k)) * ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
      _ = w k * (k : ℝ) ^ ((3 : ℝ) / 2) := by rw [Real.mul_self_sqrt (hw k), hk_rpow]
  have hsq1 : ∑ k ∈ range (N + 1), (Real.sqrt (w k) * (k : ℝ)) ^ 2 =
      (N : ℝ) * p * (1 - p) + ((N : ℝ) * p) ^ 2 := by
    rw [← sum_binomial_mul_k_sq N p]
    exact sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hw k)]
  have hsq2 : ∑ k ∈ range (N + 1), (Real.sqrt (w k) * Real.sqrt (k : ℝ)) ^ 2 = (N : ℝ) * p := by
    rw [← sum_binomial_mul_k N p]
    exact sum_congr rfl fun k _ => by
      rw [mul_pow, Real.sq_sqrt (hw k), Real.sq_sqrt (Nat.cast_nonneg k)]
  rw [hlhs, hsq1, hsq2] at hcs
  have hsplit : ∑ k ∈ range (N + 1), w k * ((k : ℝ) / (N : ℝ)) ^ ((3 : ℝ) / 2) =
      (∑ k ∈ range (N + 1), w k * (k : ℝ) ^ ((3 : ℝ) / 2)) / (N : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [div_eq_mul_inv (∑ k ∈ range (N + 1), w k * (k : ℝ) ^ ((3 : ℝ) / 2)), sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.div_rpow (Nat.cast_nonneg k) hNpos.le, div_eq_mul_inv]
    ring
  rw [hsplit]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hNpos.le,
    show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
    div_le_iff₀ (by positivity)]
  calc (∑ k ∈ range (N + 1), w k * (k : ℝ) ^ ((3 : ℝ) / 2)) ^ 2
      ≤ ((N : ℝ) * p * (1 - p) + ((N : ℝ) * p) ^ 2) * ((N : ℝ) * p) := hcs
    _ = (p ^ 3 + p ^ 2 * (1 - p) / (N : ℝ)) * (N : ℝ) ^ 3 := by
        field_simp [hNpos.ne']
        ring

/-- **Finite-dimension Subbotovskaya expectation bound for independent `p`-random restrictions**:
for `0 < n` and `p ∈ [0, 1]`,
`𝔼_{ρ ~ R_p} [L(f↾ρ)] ≤ √(p ^ 3 + p ^ 2 * (1 - p) / n) * max 0 (L(f) - 1 / 3) + 1 / 3`. -/
theorem randomRestrictionExpect_formulaSize_le_sqrt (f : BooleanFunction n) (hn : 0 < n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    randomRestrictionExpect p (fun ρ => (formulaSize (f ∘ ρ.fill) : ℝ)) ≤
      Real.sqrt (p ^ 3 + p ^ 2 * (1 - p) / (n : ℝ)) *
        max (0 : ℝ) ((formulaSize f : ℝ) - 1 / 3) + 1 / 3 := by
  rw [randomRestrictionExpect_eq_sum_withFree]
  have h1m : 0 ≤ 1 - p := by linarith
  have hfun : f ∘ PartialAssignment.empty.fill = f := funext fun _ => rfl
  have hterm (k : ℕ) (hk : k ∈ range (n + 1)) :
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        (𝔼 ρ ∈ PartialAssignment.withFree (Fin n) k, (formulaSize (f ∘ ρ.fill) : ℝ)) ≤
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        (((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) *
          max (0 : ℝ) ((formulaSize f : ℝ) - 1 / 3) + 1 / 3) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub := expect_extensions_formulaSize_sub_le f PartialAssignment.empty
      (by simpa using Nat.lt_succ_iff.1 (mem_range.1 hk)) (by simpa using hn)
    simp only [PartialAssignment.free_empty, card_univ, Fintype.card_fin, hfun] at hsub
    have h1 := le_max_right (0 : ℝ)
      ((𝔼 ρ ∈ PartialAssignment.withFree (Fin n) k, (formulaSize (f ∘ ρ.fill) : ℝ)) - 1 / 3)
    linarith
  have hsplit : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        (((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) *
          max (0 : ℝ) ((formulaSize f : ℝ) - 1 / 3) + 1 / 3) =
      (∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
          ((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) *
          max (0 : ℝ) ((formulaSize f : ℝ) - 1 / 3) +
        (∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) * (1 / 3) := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hmoment := mul_le_mul_of_nonneg_right (sum_binomial_rpow_three_halves_le hn hp0 hp1)
    (le_max_left (0 : ℝ) ((formulaSize f : ℝ) - 1 / 3))
  calc ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        (𝔼 ρ ∈ PartialAssignment.withFree (Fin n) k, (formulaSize (f ∘ ρ.fill) : ℝ))
      ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
          (((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) *
            max (0 : ℝ) ((formulaSize f : ℝ) - 1 / 3) + 1 / 3) :=
        sum_le_sum hterm
    _ = (∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
          ((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) *
          max (0 : ℝ) ((formulaSize f : ℝ) - 1 / 3) + 1 / 3 := by
        rw [hsplit, sum_binomial_eq_one, one_mul]
    _ ≤ Real.sqrt (p ^ 3 + p ^ 2 * (1 - p) / (n : ℝ)) *
          max (0 : ℝ) ((formulaSize f : ℝ) - 1 / 3) + 1 / 3 := by
        linarith

/-- **Subbotovskaya's dimension-free random-restriction shrinkage expectation inequality (sharp)**:
for every `n : ℕ`, every Boolean function `f : BooleanFunction n`, and every `p ∈ [0, 1]`,
`𝔼_{ρ ~ R_p} [L(f↾ρ)] ≤ p ^ (3 / 2) * max 0 (L(f) - 1 / 3) + 1 / 3`. -/
theorem randomRestrictionExpect_formulaSize_le_sharp (f : BooleanFunction n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    randomRestrictionExpect p (fun ρ => (formulaSize (f ∘ ρ.fill) : ℝ)) ≤
      p ^ ((3 : ℝ) / 2) * max (0 : ℝ) ((formulaSize f : ℝ) - 1 / 3) + 1 / 3 := by
  set E := randomRestrictionExpect p (fun ρ => (formulaSize (f ∘ ρ.fill) : ℝ))
  set M := max (0 : ℝ) ((formulaSize f : ℝ) - 1 / 3)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hpad (m : ℕ) (hm : 0 < m) :
      E ≤ (p ^ ((3 : ℝ) / 2) + 1 / Real.sqrt (m : ℝ)) * M + 1 / 3 := by
    let fm : BooleanFunction (n + m) := fun x => f (x ∘ Fin.castAdd m)
    have hLfm : formulaSize fm = formulaSize f := formulaSize_comp_castAdd f m
    have hEfm : randomRestrictionExpect (n := n + m) p
        (fun ρ => (formulaSize (fm ∘ ρ.fill) : ℝ)) = E := by
      have heq : ∀ ρ : PartialAssignment (Fin (n + m)),
          formulaSize (fm ∘ ρ.fill) =
            formulaSize (f ∘ PartialAssignment.fill (ρ ∘ Fin.castAdd m)) := by
        intro ρ
        have hfun : fm ∘ ρ.fill =
            fun x : BitString (n + m) =>
              (f ∘ PartialAssignment.fill (ρ ∘ Fin.castAdd m)) (x ∘ Fin.castAdd m) :=
          funext fun _ => rfl
        rw [hfun, formulaSize_comp_castAdd]
      simp_rw [heq]
      exact randomRestrictionExpect_comp_castAdd p m (fun ρ => (formulaSize (f ∘ ρ.fill) : ℝ))
    have hbound := randomRestrictionExpect_formulaSize_le_sqrt fm (by omega) hp0 hp1
    rw [hEfm, hLfm] at hbound
    have hsqrt_le : Real.sqrt (p ^ 3 + p ^ 2 * (1 - p) / ((n + m : ℕ) : ℝ)) ≤
        p ^ ((3 : ℝ) / 2) + 1 / Real.sqrt (m : ℝ) := by
      have h1m : 0 ≤ 1 - p := by linarith
      have hp3 : Real.sqrt (p ^ 3) = p ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast p 3, ← Real.rpow_mul hp0]
        norm_num
      have hsub : p ^ 2 * (1 - p) / ((n + m : ℕ) : ℝ) ≤ 1 / (m : ℝ) := by
        have hnum : p ^ 2 * (1 - p) ≤ 1 := by nlinarith [sq_nonneg p]
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
        have hnm : (m : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left m n
        calc p ^ 2 * (1 - p) / ((n + m : ℕ) : ℝ)
            ≤ 1 / ((n + m : ℕ) : ℝ) := div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hmpos hnm
      have ha : 0 ≤ p ^ 3 := by positivity
      have hb : 0 ≤ p ^ 2 * (1 - p) / ((n + m : ℕ) : ℝ) := by positivity
      have hadd : Real.sqrt (p ^ 3 + p ^ 2 * (1 - p) / ((n + m : ℕ) : ℝ)) ≤
          Real.sqrt (p ^ 3) + Real.sqrt (p ^ 2 * (1 - p) / ((n + m : ℕ) : ℝ)) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
          mul_nonneg (Real.sqrt_nonneg (p ^ 3))
            (Real.sqrt_nonneg (p ^ 2 * (1 - p) / ((n + m : ℕ) : ℝ)))]
      have hsec : Real.sqrt (p ^ 2 * (1 - p) / ((n + m : ℕ) : ℝ)) ≤ 1 / Real.sqrt (m : ℝ) := by
        calc Real.sqrt (p ^ 2 * (1 - p) / ((n + m : ℕ) : ℝ))
            ≤ Real.sqrt (1 / (m : ℝ)) := Real.sqrt_le_sqrt hsub
          _ = 1 / Real.sqrt (m : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le hM0
    linarith
  by_contra! hgt
  set δ := E - (p ^ ((3 : ℝ) / 2) * M + 1 / 3)
  have hδ : 0 < δ := sub_pos.2 hgt
  obtain ⟨k, hk⟩ := exists_nat_gt (M / δ)
  let m := (k + 1) ^ 2
  have hm : 0 < m := by positivity
  have hbound := hpad m hm
  have hsqrtm : Real.sqrt (m : ℝ) = (k : ℝ) + 1 := by
    have : (m : ℝ) = ((k : ℝ) + 1) ^ 2 := by dsimp [m]; push_cast; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hsmall : M / Real.sqrt (m : ℝ) < δ := by
    rw [hsqrtm, div_lt_iff₀ (by positivity)]
    have h1 : M < δ * (k : ℝ) := by linarith [(div_lt_iff₀ hδ).1 hk]
    nlinarith
  have hexp : (p ^ ((3 : ℝ) / 2) + 1 / Real.sqrt (m : ℝ)) * M + 1 / 3 =
      (p ^ ((3 : ℝ) / 2) * M + 1 / 3) + M / Real.sqrt (m : ℝ) := by
    ring
  dsimp only [δ] at hsmall
  linarith

/-- **Subbotovskaya's random-restriction shrinkage expectation inequality**:
for every `n : ℕ`, every Boolean function `f : BooleanFunction n`, and every `p ∈ [0, 1]`,
`𝔼_{ρ ~ R_p} [L(f↾ρ)] ≤ p ^ (3 / 2) * L(f) + 1 / 3`. -/
theorem randomRestrictionExpect_formulaSize_le (f : BooleanFunction n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    randomRestrictionExpect p (fun ρ => (formulaSize (f ∘ ρ.fill) : ℝ)) ≤
      p ^ ((3 : ℝ) / 2) * (formulaSize f : ℝ) + 1 / 3 := by
  have h := randomRestrictionExpect_formulaSize_le_sharp f hp0 hp1
  have hle : max (0 : ℝ) ((formulaSize f : ℝ) - 1 / 3) ≤ (formulaSize f : ℝ) :=
    max_le (Nat.cast_nonneg _) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hp0 ((3 : ℝ) / 2))
  linarith

/-! ### Concrete tightness and non-vacuity theorems -/

/-- Exact formula size of 2-bit parity (`L(parity 2) = 4`), illustrating tightness of Khrapchenko's
quadratic bound. -/
theorem formulaSize_parity_two : formulaSize (parity 2) = 4 := by
  simpa using formulaSize_parity_two_pow 1

/-- Exact formula size of 4-bit parity (`L(parity 4) = 16`), illustrating tightness of Khrapchenko's
quadratic bound. -/
theorem formulaSize_parity_four : formulaSize (parity 4) = 16 := by
  simpa using formulaSize_parity_two_pow 2

/-- For a single coordinate projection `x ↦ x 0` (`n = 1`), the expected formula size under an
independent `p`-random restriction is exactly `p`, demonstrating non-vacuity and sharpness at
`p = 1` of the `1 / 3` shift in `randomRestrictionExpect_formulaSize_le_sharp`. -/
theorem randomRestrictionExpect_formulaSize_coord_zero (p : ℝ) :
    randomRestrictionExpect p
      (fun ρ : PartialAssignment (Fin 1) =>
        (formulaSize ((fun x : BitString 1 => x 0) ∘ ρ.fill) : ℝ)) = p := by
  have hL1 : formulaSize (fun x : BitString 1 => x 0) = 1 := by
    refine le_antisymm (formulaSize_le (F := input 0) fun _ => rfl) ?_
    refine le_formulaSize_iff.2 fun F hF => ?_
    by_contra! hlt
    have h0 : F.leafSize = 0 := Nat.lt_one_iff.1 hlt
    have hconst := Formula.eval_eq_of_leafSize_eq_zero h0 interpretation
      (fun _ => false) (fun _ => true)
    rw [hF, hF] at hconst
    exact Bool.false_ne_true hconst
  have hval (ρ : PartialAssignment (Fin 1)) :
      (formulaSize ((fun x : BitString 1 => x 0) ∘ ρ.fill) : ℝ) =
        if ρ 0 = none then 1 else 0 := by
    cases hρ : ρ 0 with
    | none =>
      have hfill : ((fun x : BitString 1 => x 0) ∘ ρ.fill) = fun x => x 0 :=
        funext fun x => by simp [PartialAssignment.fill, hρ]
      simp [hfill, hL1]
    | some b =>
      have hfill : ((fun x : BitString 1 => x 0) ∘ ρ.fill) = fun _ => b :=
        funext fun x => by simp [PartialAssignment.fill, hρ]
      simp [hfill]
  rw [randomRestrictionExpect_eq_sum_withFree, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : 𝔼 ρ ∈ PartialAssignment.withFree (Fin 1) 0,
      (formulaSize ((fun x : BitString 1 => x 0) ∘ ρ.fill) : ℝ) = 0 := by
    have hzero : ∀ ρ ∈ PartialAssignment.withFree (Fin 1) 0,
        (formulaSize ((fun x : BitString 1 => x 0) ∘ ρ.fill) : ℝ) = 0 := by
      intro ρ hρ
      rw [hval ρ]
      have hne : ρ 0 ≠ none := by
        intro hnone
        have hpos : 0 < #ρ.free := card_pos.2 ⟨0, PartialAssignment.mem_free.2 hnone⟩
        have hcard : #ρ.free = 0 := PartialAssignment.mem_withFree.1 hρ
        omega
      simp [hne]
    rw [expect_congr rfl hzero, expect_const_zero]
  have h1 : 𝔼 ρ ∈ PartialAssignment.withFree (Fin 1) 1,
      (formulaSize ((fun x : BitString 1 => x 0) ∘ ρ.fill) : ℝ) = 1 := by
    have hone : ∀ ρ ∈ PartialAssignment.withFree (Fin 1) 1,
        (formulaSize ((fun x : BitString 1 => x 0) ∘ ρ.fill) : ℝ) = 1 := by
      intro ρ hρ
      rw [hval ρ]
      have hcard : #ρ.free = 1 := PartialAssignment.mem_withFree.1 hρ
      have huniv : ρ.free = univ := eq_univ_of_card ρ.free (by simpa using hcard)
      have hnone : ρ 0 = none := PartialAssignment.mem_free.1 (huniv ▸ mem_univ (0 : Fin 1))
      simp [hnone]
    have hne : (PartialAssignment.withFree (Fin 1) 1).Nonempty := by
      rw [← card_pos, PartialAssignment.card_withFree, Fintype.card_fin]
      decide
    rw [expect_congr rfl hone, Finset.expect_const hne]
  rw [h0, h1]
  simp

end Boolean

end Cslib.Circuits

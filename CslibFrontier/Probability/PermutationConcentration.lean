/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Azuma
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration for Uniform Random Injections and Permutations

This module constructs the without-replacement sequential process `injSeqProcess n hn r` generating
uniformly random injections `Fin r → Fin n` (`r ≤ n`), identifies it with the coordinates of a
uniformly random permutation `Equiv.Perm (Fin n)` via transposition symmetry, and derives
exponential concentration inequalities (two-sided, lower-tail, upper-tail, and weighted versions
with coordinate-specific oscillation bounds `w : Fin r → ℝ`) for additive functionals
`∑ j : Fin r, g j (π (a j))` along any injective sequence `a : Fin r → Fin n` by computing the
exact backward conditional expectation `injCondExp` along `injSeqProcess`.
-/

public section

namespace CslibFrontier.Probability

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Without-Replacement Sequential Process -/

/-- Available values in `Fin n` not yet taken by the prefix `h : Fin t → Fin n`. -/
def injAvail (n t : ℕ) (h : Fin t → Fin n) : Finset (Fin n) :=
  Finset.univ \ (Finset.univ.image h)

theorem mem_injAvail_iff (n t : ℕ) (h : Fin t → Fin n) (x : Fin n) :
    x ∈ injAvail n t h ↔ ∀ j : Fin t, h j ≠ x := by
  simp [injAvail]

theorem injAvail_snoc (n t : ℕ) (h : Fin t → Fin n) (a : Fin n) :
    injAvail n (t + 1) (Fin.snoc h a) = (injAvail n t h).erase a := by
  ext x
  simp only [mem_injAvail_iff, Finset.mem_erase]
  constructor
  · intro hx
    refine ⟨?_, fun j => ?_⟩
    · intro hxa; simpa using hx (Fin.last t) (by simpa using hxa.symm)
    · intro hxj; simpa using hx (Fin.castSucc j) (by simpa using hxj)
  · rintro ⟨hax, hprev⟩ j
    refine Fin.lastCases ?_ ?_ j
    · intro h1; exact hax (by simpa using h1.symm)
    · intro j' h1; exact hprev j' (by simpa using h1)

theorem injAvail_card_of_injective {n t : ℕ} {h : Fin t → Fin n} (hh : Function.Injective h) :
    (injAvail n t h).card = n - t := by
  simp [injAvail, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ hh]

theorem injAvail_nonempty {n t : ℕ} (ht : t < n) (h : Fin t → Fin n) :
    (injAvail n t h).Nonempty := by
  rw [← Finset.card_pos, injAvail, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]
  have him : (Finset.univ.image h).card ≤ t := by
    calc (Finset.univ.image h).card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
      _ = t := Finset.card_fin t
  omega

/-- Step kernel for sampling a random injection from `Fin n` without replacement. -/
noncomputable def injStep (n : ℕ) (hn : 0 < n) (t : ℕ) (h : Fin t → Fin n) : PMF (Fin n) :=
  if ht : t < n then
    PMF.uniformOfFinset (injAvail n t h) (injAvail_nonempty ht h)
  else
    PMF.pure ⟨0, hn⟩

/-- Sequential `r`-step without-replacement injection process on `Fin n`. -/
noncomputable def injSeqProcess (n : ℕ) (hn : 0 < n) (r : ℕ) : PMF (Fin r → Fin n) :=
  seqProcess (injStep n hn) r

private theorem seqProcess_snoc_eq {α : Type*} (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (n : ℕ) (h : Fin (n + 1) → α) :
    seqProcess step (n + 1) h =
      seqProcess step n (Fin.init h) * step n (Fin.init h) (h (Fin.last n)) := by
  have hrec : seqProcess step (n + 1) (Fin.snoc (Fin.init h) (h (Fin.last n))) =
      seqProcess step n (Fin.init h) * step n (Fin.init h) (h (Fin.last n)) := by
    rw [seqProcess, PMF.bind_apply, tsum_eq_single (Fin.init h) fun h' hh' => ?_,
      PMF.map_apply, tsum_eq_single (h (Fin.last n)) fun b hb => ?_]
    · simp
    · exact ite_eq_right fun heq => hb (Fin.snoc_right_injective (Fin.init h) heq).symm
    · rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun b => ite_eq_right fun heq => ?_)
      exact hh' (Fin.snoc_injective2 heq).1.symm
  simpa only [Fin.snoc_init_self] using hrec

theorem mem_support_injSeqProcess_iff {n : ℕ} (hn : 0 < n) :
    ∀ {r : ℕ}, r ≤ n → ∀ h : Fin r → Fin n,
      h ∈ (injSeqProcess n hn r).support ↔ Function.Injective h
  | 0, _, h => by
      simp only [injSeqProcess, seqProcess, PMF.mem_support_pure_iff, true_iff,
        Subsingleton.elim h Fin.elim0]
      intro i; exact i.elim0
  | r + 1, hr, h => by
      have hr' : r ≤ n := Nat.le_of_succ_le hr
      have hlt : r < n := hr
      have ih := mem_support_injSeqProcess_iff hn hr' (Fin.init h)
      rw [injSeqProcess, PMF.mem_support_iff, seqProcess_snoc_eq, mul_ne_zero_iff]
      simp only [← PMF.mem_support_iff, injStep, dite_eq_left hlt,
        mem_support_uniformOfFinset_iff, mem_injAvail_iff]
      change (Fin.init h ∈ (injSeqProcess n hn r).support ∧
        ∀ j : Fin r, Fin.init h j ≠ h (Fin.last r)) ↔ Function.Injective h
      rw [ih]
      constructor
      · rintro ⟨hinit, hlast⟩ i j hij
        revert hij
        refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
        · intro _; rfl
        · intro j' hij; exact absurd hij.symm (hlast j')
        · intro i' hij; exact absurd hij (hlast i')
        · intro i' j' hij
          exact congrArg Fin.castSucc (hinit hij)
      · intro hinj
        refine ⟨fun i j hij => Fin.castSucc_injective r (hinj hij), fun j hEq => ?_⟩
        exact Fin.castSucc_ne_last j (hinj hEq)

/-! ### Equivalence with Uniform Permutations -/

/-- Restricting a uniformly random permutation `π : Equiv.Perm (Fin n)` to its first `r ≤ n`
coordinates has distribution `injSeqProcess n hn r`. -/
theorem map_castLE_uniformPerm_eq_injSeqProcess (n : ℕ) (hn : 0 < n) :
    ∀ (r : ℕ) (hr : r ≤ n),
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
          (fun π (i : Fin r) => π (Fin.castLE hr i)) =
        injSeqProcess n hn r
  | 0, hr0 => by
      ext h
      have he : h = Fin.elim0 := Subsingleton.elim _ _
      subst he
      rw [injSeqProcess, seqProcess, PMF.pure_apply_self, PMF.map_apply, tsum_fintype]
      calc _ = ∑ _b : Equiv.Perm (Fin n), ((Nat.factorial n : ℝ≥0∞)⁻¹) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hsub : Fin.elim0 = (fun (i : Fin 0) => b (Fin.castLE hr0 i)) :=
                Subsingleton.elim _ _
              simp [hsub, PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin]
        _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
                Fintype.card_fin]
              have hcard : ((Nat.factorial n : ℕ) : ℝ≥0∞) ≠ 0 := by
                exact_mod_cast Nat.factorial_ne_zero n
              exact ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _)
  | r + 1, hr => by
      have hr' : r ≤ n := Nat.le_of_succ_le hr
      have ih := map_castLE_uniformPerm_eq_injSeqProcess n hn r hr'
      ext h
      by_cases hinj : Function.Injective h
      · have hinit : Function.Injective (Fin.init h) :=
          fun i j hij => Fin.castSucc_injective r (hinj hij)
        let h' : Fin r → Fin n := Fin.init h
        let a : Fin n := h (Fin.last r)
        have ha : a ∈ injAvail n r h' := by
          rw [mem_injAvail_iff]
          intro j hEq
          have hEq' : h j.castSucc = h (Fin.last r) := hEq
          exact Fin.castSucc_ne_last j (hinj hEq')
        let F : Fin n → Finset (Equiv.Perm (Fin n)) := fun b =>
          Finset.univ.filter fun π =>
            (∀ i : Fin r, π (Fin.castLE hr' i) = h' i) ∧ π ⟨r, hr⟩ = b
        have hF_card : ∀ b ∈ injAvail n r h', (F b).card = (F a).card := by
          intro b hb
          refine Finset.card_bij (fun π _ => Equiv.swap a b * π) ?_ ?_ ?_
          · intro π hπ
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.Perm.mul_apply] at hπ ⊢
            refine ⟨fun i => ?_, by simp [hπ.2]⟩
            rw [hπ.1 i]
            have hne_a : h' i ≠ a := (mem_injAvail_iff n r h' a).mp ha i
            have hne_b : h' i ≠ b := (mem_injAvail_iff n r h' b).mp hb i
            exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
          · intro π₁ _ π₂ _ hEq
            exact mul_left_cancel hEq
          · intro π hπ
            refine ⟨Equiv.swap a b * π, ?_, by simp [← mul_assoc]⟩
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.Perm.mul_apply] at hπ ⊢
            refine ⟨fun i => ?_, by simp [hπ.2]⟩
            rw [hπ.1 i]
            have hne_a : h' i ≠ a := (mem_injAvail_iff n r h' a).mp ha i
            have hne_b : h' i ≠ b := (mem_injAvail_iff n r h' b).mp hb i
            exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
        let Pset : Finset (Equiv.Perm (Fin n)) :=
          Finset.univ.filter fun π => ∀ i : Fin r, π (Fin.castLE hr' i) = h' i
        have hP_split : Pset = (injAvail n r h').biUnion F := by
          ext π
          simp only [Pset, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            mem_injAvail_iff]
          constructor
          · intro hπ
            refine ⟨π ⟨r, hr⟩, fun j hEq => ?_, hπ, rfl⟩
            have hpi : π (Fin.castLE hr' j) = π ⟨r, hr⟩ := (hπ j).trans hEq
            have hj := π.injective hpi
            have hjval : (Fin.castLE hr' j).1 = (⟨r, hr⟩ : Fin n).1 := congrArg Fin.val hj
            exact absurd hjval j.isLt.ne
          · rintro ⟨_, _, hπ, _⟩; exact hπ
        have hP_disj : Set.PairwiseDisjoint (injAvail n r h' : Set (Fin n)) F := by
          intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro π h1 h2
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
        have hP_card : Pset.card = (n - r) * (F a).card := by
          rw [hP_split, Finset.card_biUnion (fun b₁ hb₁ b₂ hb₂ hne => hP_disj hb₁ hb₂ hne)]
          calc ∑ b ∈ injAvail n r h', (F b).card
              = ∑ _b ∈ injAvail n r h', (F a).card :=
                Finset.sum_congr rfl fun b hb => hF_card b hb
            _ = (injAvail n r h').card * (F a).card := by simp
            _ = (n - r) * (F a).card := by rw [injAvail_card_of_injective hinit]
        have hFa_eq : (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
              (fun π (i : Fin (r + 1)) => π (Fin.castLE hr i)) h =
            ((F a).card : ℝ≥0∞) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) := by
          rw [PMF.map_apply]
          have hfin : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
              h = fun i => π (Fin.castLE hr i)) = F a := by
            ext π
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, F]
            constructor
            · intro hEq
              refine ⟨fun i => ?_, ?_⟩
              · exact (congrFun hEq (Fin.castSucc i)).symm
              · exact (congrFun hEq (Fin.last r)).symm
            · rintro ⟨hπ', hlast⟩
              funext i
              refine Fin.lastCases ?_ ?_ i
              · exact hlast.symm
              · intro j; exact (hπ' j).symm
          simp only [PMF.uniformOfFintype_apply, tsum_fintype, div_eq_mul_inv]
          calc ∑ π : Equiv.Perm (Fin n),
                (if h = fun i => π (Fin.castLE hr i)
                  then (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ else 0)
              = ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                  h = fun i => π (Fin.castLE hr i)),
                  (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ :=
                (Finset.sum_filter _ _).symm
            _ = ((F a).card : ℝ≥0∞) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ := by
                rw [hfin, Finset.sum_const, nsmul_eq_mul]
        have hP_eq : injSeqProcess n hn r h' =
            ((Pset.card : ℕ) : ℝ≥0∞) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) := by
          rw [← ih, PMF.map_apply]
          have hfin : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
              h' = fun i => π (Fin.castLE hr' i)) = Pset := by
            ext π
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pset, funext_iff, eq_comm]
          simp only [PMF.uniformOfFintype_apply, tsum_fintype, div_eq_mul_inv]
          calc ∑ π : Equiv.Perm (Fin n),
                (if h' = fun i => π (Fin.castLE hr' i)
                  then (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ else 0)
              = ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                  h' = fun i => π (Fin.castLE hr' i)),
                  (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ :=
                (Finset.sum_filter _ _).symm
            _ = ((Pset.card : ℕ) : ℝ≥0∞) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ := by
                rw [hfin, Finset.sum_const, nsmul_eq_mul]
        have hsnoc : injSeqProcess n hn (r + 1) h =
            injSeqProcess n hn r h' * ((n - r : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [injSeqProcess, seqProcess_snoc_eq]
          change injSeqProcess n hn r h' * injStep n hn r h' a = _
          have hlt : r < n := hr
          rw [injStep, dite_eq_left hlt, uniformOfFinset_apply, ite_eq_left ha,
            injAvail_card_of_injective hinit]
        have hnr : ((n - r : ℕ) : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (show n - r ≠ 0 by omega)
        have hnr_top : ((n - r : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [hFa_eq, hsnoc, hP_eq, hP_card, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv]
        calc ((F a).card : ℝ≥0∞) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹
            = (((n - r : ℕ) : ℝ≥0∞) * ((n - r : ℕ) : ℝ≥0∞)⁻¹) *
                (((F a).card : ℝ≥0∞) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹) := by
              rw [ENNReal.mul_inv_cancel hnr hnr_top, one_mul]
          _ = (((n - r : ℕ) : ℝ≥0∞) * ((F a).card : ℝ≥0∞) *
                (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹) * ((n - r : ℕ) : ℝ≥0∞)⁻¹ := by
              ring
      · have hlhs : (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
              (fun π (i : Fin (r + 1)) => π (Fin.castLE hr i)) h = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
          intro π
          refine ite_eq_right fun heq => absurd ?_ hinj
          rw [heq]
          exact fun i j hij => Fin.castLE_injective hr (π.injective hij)
        have hrhs : injSeqProcess n hn (r + 1) h = 0 :=
          ((injSeqProcess n hn (r + 1)).apply_eq_zero_iff h).mpr
            (by rwa [mem_support_injSeqProcess_iff hn hr h])
        rw [hlhs, hrhs]

/-! ### Exact Conditional Expectation and Concentration -/

/-- Closed-form conditional expectation `𝔼[∑ j : Fin r, g j (σ j) | σ|_{< k} = h]` under
`injSeqProcess n hn r`. -/
noncomputable def injCondExp (n r : ℕ) (g : Fin r → Fin n → ℝ) (k : ℕ) (h : Fin k → Fin n) : ℝ :=
  if hk : k ≤ r then
    (∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ (h j)) +
      (∑ j : Fin r with k ≤ j.1, ∑ x ∈ injAvail n k h, g j x) / ((n - k : ℕ) : ℝ)
  else 0

private lemma injCondExp_self (n r : ℕ) (g : Fin r → Fin n → ℝ) (h : Fin r → Fin n) :
    injCondExp n r g r h = ∑ j : Fin r, g j (h j) := by
  simp [injCondExp, show ∀ j : Fin r, ¬ r ≤ j.1 from fun j => not_le.mpr j.isLt]

private lemma injCondExp_step {n r : ℕ} (hr : r ≤ n) (g : Fin r → Fin n → ℝ)
    {k : ℕ} (hk : k < r) (h : Fin k → Fin n) (hh : Function.Injective h) :
    (∑ a ∈ injAvail n k h, injCondExp n r g (k + 1) (Fin.snoc h a)) / ((n - k : ℕ) : ℝ) =
      injCondExp n r g k h := by
  have hk_le : k ≤ r := hk.le
  have hk1_le : k + 1 ≤ r := hk
  have hS_card : (injAvail n k h).card = n - k := injAvail_card_of_injective hh
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  let S := injAvail n k h
  have hsum_expand : ∀ a ∈ S,
      injCondExp n r g (k + 1) (Fin.snoc h a) =
        (∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ a +
          (∑ j : Fin r with k + 1 ≤ j.1, ((∑ x ∈ S, g j x) - g j a)) /
            ((n - (k + 1) : ℕ) : ℝ) := by
    intro a ha
    rw [injCondExp, dite_eq_left hk1_le, injAvail_snoc]
    have hpref : ∑ j : Fin (k + 1),
          g ⟨j.1, lt_of_lt_of_le j.isLt hk1_le⟩ (Fin.snoc (α := fun _ => Fin n) h a j) =
        (∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ a := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last]
    have hrem : (∑ j : Fin r with k + 1 ≤ j.1, ∑ x ∈ S.erase a, g j x) =
        ∑ j : Fin r with k + 1 ≤ j.1, ((∑ x ∈ S, g j x) - g j a) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.add_sum_erase S (fun x => g j x) ha]
      ring
    rw [hpref, hrem]
  rw [Finset.sum_congr rfl hsum_expand]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hS_card]
  have htail : (∑ a ∈ S, (∑ j : Fin r with k + 1 ≤ j.1, ((∑ x ∈ S, g j x) - g j a)) /
        ((n - (k + 1) : ℕ) : ℝ)) =
      ∑ j : Fin r with k + 1 ≤ j.1, ∑ x ∈ S, g j x := by
    by_cases hk1_eq : k + 1 = r
    · have hEmpty : (Finset.univ.filter fun j : Fin r => k + 1 ≤ j.1) = ∅ := by
        ext j; simp [hk1_eq, j.isLt]
      rw [hEmpty]; simp
    · have hk1_lt : k + 1 < r := lt_of_le_of_ne hk1_le hk1_eq
      have hnk1_pos : (0 : ℝ) < ((n - (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - (k + 1))
      rw [← Finset.sum_div, Finset.sum_comm]
      have hsub_sum : (∑ j : Fin r with k + 1 ≤ j.1,
            ∑ a ∈ S, ((∑ x ∈ S, g j x) - g j a)) =
          ((n - (k + 1) : ℕ) : ℝ) * ∑ j : Fin r with k + 1 ≤ j.1, ∑ x ∈ S, g j x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS_card]
        have hcast : ((n - k : ℕ) : ℝ) - 1 = ((n - (k + 1) : ℕ) : ℝ) := by
          have h1 : 1 ≤ n - k := by omega
          rw [Nat.sub_add_eq, Nat.cast_sub h1, Nat.cast_one]
        rw [← hcast]; ring
      rw [hsub_sum, mul_div_cancel_left₀ _ hnk1_pos.ne']
  rw [htail]
  have hk_split : (∑ j : Fin r with k ≤ j.1, ∑ x ∈ S, g j x) =
      (∑ x ∈ S, g ⟨k, hk⟩ x) + ∑ j : Fin r with k + 1 ≤ j.1, ∑ x ∈ S, g j x := by
    have hfilter : Finset.univ.filter (fun j : Fin r => k ≤ j.1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin r => k + 1 ≤ j.1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    rw [hfilter, Finset.sum_insert (by simp)]
  rw [injCondExp, dite_eq_left hk_le, hk_split]
  field_simp [hnk_pos.ne']
  ring

private lemma injCondExp_step_sum {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) (g : Fin r → Fin n → ℝ)
    {k : ℕ} (hk : k < r) (h : Fin k → Fin n) (hh : Function.Injective h) :
    ∑' a : Fin n, ((injStep n hn k h) a).toReal * injCondExp n r g (k + 1) (Fin.snoc h a) =
      injCondExp n r g k h := by
  have hk_lt_n : k < n := lt_of_lt_of_le hk hr
  rw [tsum_fintype]
  calc (∑ a : Fin n, ((injStep n hn k h) a).toReal *
          injCondExp n r g (k + 1) (Fin.snoc h a))
      = ∑ a : Fin n, if a ∈ injAvail n k h then
          ((n - k : ℕ) : ℝ)⁻¹ * injCondExp n r g (k + 1) (Fin.snoc h a) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ injAvail n k h
        · rw [ite_eq_left ha, injStep, dite_eq_left hk_lt_n, uniformOfFinset_apply,
            ite_eq_left ha, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            injAvail_card_of_injective hh]
        · simp [injStep, dite_eq_left hk_lt_n, ha]
    _ = ∑ a ∈ injAvail n k h,
          ((n - k : ℕ) : ℝ)⁻¹ * injCondExp n r g (k + 1) (Fin.snoc h a) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = (∑ a ∈ injAvail n k h, injCondExp n r g (k + 1) (Fin.snoc h a)) / ((n - k : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, inv_mul_eq_div]
    _ = injCondExp n r g k h := injCondExp_step hr g hk h hh

private theorem injCondExp_zero_eq_mean {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (g : Fin r → Fin n → ℝ) :
    injCondExp n r g 0 Fin.elim0 =
      ∑ h : Fin r → Fin n, ((injSeqProcess n hn r) h).toReal * ∑ j : Fin r, g j (h j) := by
  have hstep : ∀ d k, k + d = r →
      ∑ h : Fin k → Fin n, ((injSeqProcess n hn k) h).toReal * injCondExp n r g k h =
        ∑ h : Fin r → Fin n, ((injSeqProcess n hn r) h).toReal * ∑ j : Fin r, g j (h j) := by
    intro d
    induction d with
    | zero =>
        intro k hk
        simp only [add_zero] at hk
        subst hk
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [injCondExp_self]
    | succ d ih =>
        intro k hk
        have hklt : k < r := by omega
        rw [← ih (k + 1) (by omega)]
        have hC : ∃ C, ∀ h : Fin (k + 1) → Fin n, |injCondExp n r g (k + 1) h| ≤ C := by
          obtain ⟨h₀, _⟩ := (injSeqProcess n hn (k + 1)).support_nonempty
          let fabs := fun h : Fin (k + 1) → Fin n => |injCondExp n r g (k + 1) h|
          exact ⟨Finset.univ.sup' ⟨h₀, Finset.mem_univ _⟩ fabs,
            fun h => Finset.le_sup' fabs (Finset.mem_univ h)⟩
        obtain ⟨C, hC⟩ := hC
        have hts := tsum_toReal_seqProcess_step (injStep n hn) k (injCondExp n r g (k + 1)) hC
        simp only [tsum_fintype] at hts
        change ∑ h : Fin k → Fin n, ((injSeqProcess n hn k) h).toReal * injCondExp n r g k h =
          ∑ h : Fin (k + 1) → Fin n, ((injSeqProcess n hn (k + 1)) h).toReal *
            injCondExp n r g (k + 1) h
        dsimp only [injSeqProcess]
        rw [hts]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hh : h ∈ (injSeqProcess n hn k).support
        · have hinj : Function.Injective h :=
            (mem_support_injSeqProcess_iff hn (by omega : k ≤ n) h).mp hh
          have hs := injCondExp_step_sum hn hr g hklt h hinj
          rw [tsum_fintype] at hs
          rw [hs]
        · have hz : ((seqProcess (injStep n hn) k) h).toReal = 0 := by
            change ((injSeqProcess n hn k) h).toReal = 0
            rw [((injSeqProcess n hn k).apply_eq_zero_iff h).mpr hh, ENNReal.toReal_zero]
          rw [hz, zero_mul, zero_mul]
  have h0 := hstep r 0 (zero_add r)
  have h0' : ∑ h : Fin 0 → Fin n, ((injSeqProcess n hn 0) h).toReal * injCondExp n r g 0 h =
      injCondExp n r g 0 Fin.elim0 := by
    rw [Fintype.sum_eq_single Fin.elim0 (fun h hh => absurd (Subsingleton.elim h Fin.elim0) hh)]
    simp [injSeqProcess, seqProcess]
  exact h0'.symm.trans h0

private lemma injCondExp_diff_le {n r : ℕ} (hr : r ≤ n) (g : Fin r → Fin n → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ j a a', |g j a - g j a'| ≤ B)
    {k : ℕ} (hk : k < r) (h : Fin k → Fin n) (_hh : Function.Injective h)
    {a a' : Fin n} (ha : a ∈ injAvail n k h) (ha' : a' ∈ injAvail n k h) :
    |injCondExp n r g (k + 1) (Fin.snoc h a) - injCondExp n r g (k + 1) (Fin.snoc h a')| ≤
      2 * B := by
  have hk1 : k + 1 ≤ r := hk
  have hk_le : k ≤ r := hk.le
  let S := injAvail n k h
  have hexpand : ∀ x ∈ S,
      injCondExp n r g (k + 1) (Fin.snoc h x) =
        (∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ x +
          (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j x)) /
            ((n - (k + 1) : ℕ) : ℝ) := by
    intro x hx
    rw [injCondExp, dite_eq_left hk1, injAvail_snoc]
    have hpref : ∑ j : Fin (k + 1),
          g ⟨j.1, lt_of_lt_of_le j.isLt hk1⟩ (Fin.snoc (α := fun _ => Fin n) h x j) =
        (∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ x := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last]
    have hrem : (∑ j : Fin r with k + 1 ≤ j.1, ∑ z ∈ S.erase x, g j z) =
        ∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.add_sum_erase S (fun z => g j z) hx]
      ring
    rw [hpref, hrem]
  rw [hexpand a ha, hexpand a' ha']
  have hsub : ((∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ a +
        (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a)) /
          ((n - (k + 1) : ℕ) : ℝ)) -
      ((∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ a' +
        (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a')) /
          ((n - (k + 1) : ℕ) : ℝ)) =
      (g ⟨k, hk⟩ a - g ⟨k, hk⟩ a') +
        (∑ j : Fin r with k + 1 ≤ j.1, (g j a' - g j a)) / ((n - (k + 1) : ℕ) : ℝ) := by
    have hdiff_sum : (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a)) -
          (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a')) =
        ∑ j : Fin r with k + 1 ≤ j.1, (g j a' - g j a) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    calc ((∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ a +
            (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a)) /
              ((n - (k + 1) : ℕ) : ℝ)) -
          ((∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ a' +
            (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a')) /
              ((n - (k + 1) : ℕ) : ℝ))
        = (g ⟨k, hk⟩ a - g ⟨k, hk⟩ a') +
            ((∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a)) -
              (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a'))) /
              ((n - (k + 1) : ℕ) : ℝ) := by ring
      _ = _ := by rw [hdiff_sum]
  rw [hsub]
  refine (abs_add_le _ _).trans ?_
  have h1 : |g ⟨k, hk⟩ a - g ⟨k, hk⟩ a'| ≤ B := hg _ _ _
  have h2 : |(∑ j : Fin r with k + 1 ≤ j.1, (g j a' - g j a)) / ((n - (k + 1) : ℕ) : ℝ)| ≤ B := by
    let T : Finset (Fin r) := Finset.univ.filter fun j => k + 1 ≤ j.1
    by_cases hk1_eq : k + 1 = r
    · have hEmpty : T = ∅ := by ext j; simp [T, hk1_eq, j.isLt]
      rw [show (Finset.univ.filter fun j : Fin r => k + 1 ≤ j.1) = ∅ from hEmpty]
      simpa using hB
    · have hk1_lt : k + 1 < r := lt_of_le_of_ne hk1 hk1_eq
      have hnk1_pos : (0 : ℝ) < ((n - (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - (k + 1))
      rw [abs_div, abs_of_pos hnk1_pos, div_le_iff₀ hnk1_pos]
      calc |∑ j : Fin r with k + 1 ≤ j.1, (g j a' - g j a)|
          ≤ ∑ j : Fin r with k + 1 ≤ j.1, |g j a' - g j a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ T, B := Finset.sum_le_sum fun j _ => hg j a' a
        _ = (T.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n - (k + 1) : ℕ) : ℝ) * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB
            have hcard_le : T.card ≤ n - (k + 1) := by
              have hinj_sub : T.card ≤ r - (k + 1) := by
                have him : Finset.image Fin.val T ⊆ Finset.Ico (k + 1) r := by
                  intro m hm
                  rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
                  rw [Finset.mem_filter] at hj
                  exact Finset.mem_Ico.mpr ⟨hj.2, j.isLt⟩
                calc T.card = (Finset.image Fin.val T).card :=
                      (Finset.card_image_of_injective _ Fin.val_injective).symm
                  _ ≤ (Finset.Ico (k + 1) r).card := Finset.card_le_card him
                  _ = r - (k + 1) := Nat.card_Ico (k + 1) r
              omega
            exact_mod_cast hcard_le
        _ = B * ((n - (k + 1) : ℕ) : ℝ) := mul_comm _ _
  linarith

private lemma injCondExp_diff_le_weighted {n r : ℕ} (hr : r ≤ n) (g : Fin r → Fin n → ℝ)
    {w : Fin r → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_anti : Antitone w)
    (hg : ∀ j a a', |g j a - g j a'| ≤ w j)
    {k : ℕ} (hk : k < r) (h : Fin k → Fin n) (_hh : Function.Injective h)
    {a a' : Fin n} (ha : a ∈ injAvail n k h) (ha' : a' ∈ injAvail n k h) :
    |injCondExp n r g (k + 1) (Fin.snoc h a) - injCondExp n r g (k + 1) (Fin.snoc h a')| ≤
      2 * w ⟨k, hk⟩ := by
  have hk1 : k + 1 ≤ r := hk
  have hk_le : k ≤ r := hk.le
  let S := injAvail n k h
  have hexpand : ∀ x ∈ S,
      injCondExp n r g (k + 1) (Fin.snoc h x) =
        (∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ x +
          (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j x)) /
            ((n - (k + 1) : ℕ) : ℝ) := by
    intro x hx
    rw [injCondExp, dite_eq_left hk1, injAvail_snoc]
    have hpref : ∑ j : Fin (k + 1),
          g ⟨j.1, lt_of_lt_of_le j.isLt hk1⟩ (Fin.snoc (α := fun _ => Fin n) h x j) =
        (∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ x := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last]
    have hrem : (∑ j : Fin r with k + 1 ≤ j.1, ∑ z ∈ S.erase x, g j z) =
        ∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.add_sum_erase S (fun z => g j z) hx]
      ring
    rw [hpref, hrem]
  rw [hexpand a ha, hexpand a' ha']
  have hsub : ((∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ a +
        (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a)) /
          ((n - (k + 1) : ℕ) : ℝ)) -
      ((∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ a' +
        (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a')) /
          ((n - (k + 1) : ℕ) : ℝ)) =
      (g ⟨k, hk⟩ a - g ⟨k, hk⟩ a') +
        (∑ j : Fin r with k + 1 ≤ j.1, (g j a' - g j a)) / ((n - (k + 1) : ℕ) : ℝ) := by
    have hdiff_sum : (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a)) -
          (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a')) =
        ∑ j : Fin r with k + 1 ≤ j.1, (g j a' - g j a) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    calc ((∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ a +
            (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a)) /
              ((n - (k + 1) : ℕ) : ℝ)) -
          ((∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ (h j)) + g ⟨k, hk⟩ a' +
            (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a')) /
              ((n - (k + 1) : ℕ) : ℝ))
        = (g ⟨k, hk⟩ a - g ⟨k, hk⟩ a') +
            ((∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a)) -
              (∑ j : Fin r with k + 1 ≤ j.1, ((∑ z ∈ S, g j z) - g j a'))) /
              ((n - (k + 1) : ℕ) : ℝ) := by ring
      _ = _ := by rw [hdiff_sum]
  rw [hsub]
  refine (abs_add_le _ _).trans ?_
  have h1 : |g ⟨k, hk⟩ a - g ⟨k, hk⟩ a'| ≤ w ⟨k, hk⟩ := hg _ _ _
  have h2 : |(∑ j : Fin r with k + 1 ≤ j.1, (g j a' - g j a)) /
      ((n - (k + 1) : ℕ) : ℝ)| ≤ w ⟨k, hk⟩ := by
    let T : Finset (Fin r) := Finset.univ.filter fun j => k + 1 ≤ j.1
    by_cases hk1_eq : k + 1 = r
    · have hEmpty : T = ∅ := by ext j; simp [T, hk1_eq, j.isLt]
      rw [show (Finset.univ.filter fun j : Fin r => k + 1 ≤ j.1) = ∅ from hEmpty]
      simpa using hw_nonneg ⟨k, hk⟩
    · have hk1_lt : k + 1 < r := lt_of_le_of_ne hk1 hk1_eq
      have hnk1_pos : (0 : ℝ) < ((n - (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - (k + 1))
      rw [abs_div, abs_of_pos hnk1_pos, div_le_iff₀ hnk1_pos]
      calc |∑ j : Fin r with k + 1 ≤ j.1, (g j a' - g j a)|
          ≤ ∑ j : Fin r with k + 1 ≤ j.1, |g j a' - g j a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ T, w ⟨k, hk⟩ := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hkj : (⟨k, hk⟩ : Fin r) ≤ j := by
              rw [Finset.mem_filter] at hj
              exact Nat.le_of_lt hj.2
            exact (hg j a' a).trans (hw_anti hkj)
        _ = (T.card : ℝ) * w ⟨k, hk⟩ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n - (k + 1) : ℕ) : ℝ) * w ⟨k, hk⟩ := by
            refine mul_le_mul_of_nonneg_right ?_ (hw_nonneg ⟨k, hk⟩)
            have hcard_le : T.card ≤ n - (k + 1) := by
              have hinj_sub : T.card ≤ r - (k + 1) := by
                have him : Finset.image Fin.val T ⊆ Finset.Ico (k + 1) r := by
                  intro m hm
                  rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
                  rw [Finset.mem_filter] at hj
                  exact Finset.mem_Ico.mpr ⟨hj.2, j.isLt⟩
                calc T.card = (Finset.image Fin.val T).card :=
                      (Finset.card_image_of_injective _ Fin.val_injective).symm
                  _ ≤ (Finset.Ico (k + 1) r).card := Finset.card_le_card him
                  _ = r - (k + 1) := Nat.card_Ico (k + 1) r
              omega
            exact_mod_cast hcard_le
        _ = w ⟨k, hk⟩ * ((n - (k + 1) : ℕ) : ℝ) := mul_comm _ _
  linarith

private lemma injCondExp_range_bound {n r : ℕ} (hn : 0 < n) (g : Fin r → Fin n → ℝ) (c : ℕ → ℝ)
    (hdiff : ∀ k, k < r → ∀ h ∈ (seqProcess (injStep n hn) k).support,
      ∀ a ∈ (injStep n hn k h).support, ∀ a' ∈ (injStep n hn k h).support,
        |injCondExp n r g (k + 1) (Fin.snoc h a) -
          injCondExp n r g (k + 1) (Fin.snoc h a')| ≤ c k) :
    ∀ k, k < r → ∀ h ∈ (seqProcess (injStep n hn) k).support,
      ∃ a b : ℝ, b - a ≤ c k ∧
        ∀ x ∈ (injStep n hn k h).support,
          injCondExp n r g (k + 1) (Fin.snoc h x) ∈ Set.Icc a b := by
  classical
  intro k hk h hh
  obtain ⟨x₀, hx₀⟩ := (injStep n hn k h).support_nonempty
  let S : Finset (Fin n) := Finset.univ.filter (· ∈ (injStep n hn k h).support)
  have hSne : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  obtain ⟨xa, hxaS, hxa⟩ := Finset.exists_mem_eq_inf' hSne
    fun x => injCondExp n r g (k + 1) (Fin.snoc h x)
  obtain ⟨xb, hxbS, hxb⟩ := Finset.exists_mem_eq_sup' hSne
    fun x => injCondExp n r g (k + 1) (Fin.snoc h x)
  have hxa' : xa ∈ (injStep n hn k h).support := (Finset.mem_filter.mp hxaS).2
  have hxb' : xb ∈ (injStep n hn k h).support := (Finset.mem_filter.mp hxbS).2
  refine ⟨injCondExp n r g (k + 1) (Fin.snoc h xa),
      injCondExp n r g (k + 1) (Fin.snoc h xb), ?_, fun x hx => ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans (hdiff k hk h hh xb hxb' xa hxa')
  · rw [← hxa]
    exact Finset.inf'_le (fun y => injCondExp n r g (k + 1) (Fin.snoc h y))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  · rw [← hxb]
    exact Finset.le_sup' (fun y => injCondExp n r g (k + 1) (Fin.snoc h y))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

private lemma injSeqProcess_hdiff {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) (g : Fin r → Fin n → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ j a a', |g j a - g j a'| ≤ B) :
    ∀ k, k < r → ∀ h ∈ (seqProcess (injStep n hn) k).support,
      ∀ a ∈ (injStep n hn k h).support, ∀ a' ∈ (injStep n hn k h).support,
        |injCondExp n r g (k + 1) (Fin.snoc h a) -
          injCondExp n r g (k + 1) (Fin.snoc h a')| ≤ 2 * B := by
  intro k hk h hh a ha a' ha'
  have hk_le_n : k ≤ n := (hk.trans_le hr).le
  have hkn : k < n := hk.trans_le hr
  have hinj : Function.Injective h := (mem_support_injSeqProcess_iff hn hk_le_n h).mp hh
  have haS : a ∈ injAvail n k h := by
    simpa [injStep, dite_eq_left hkn, mem_support_uniformOfFinset_iff] using ha
  have ha'S : a' ∈ injAvail n k h := by
    simpa [injStep, dite_eq_left hkn, mem_support_uniformOfFinset_iff] using ha'
  exact injCondExp_diff_le hr g hB hg hk h hinj haS ha'S

private lemma injSeqProcess_hdiff_weighted {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (g : Fin r → Fin n → ℝ) {w : Fin r → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_anti : Antitone w)
    (hg : ∀ j a a', |g j a - g j a'| ≤ w j) :
    ∀ k, k < r → ∀ h ∈ (seqProcess (injStep n hn) k).support,
      ∀ a ∈ (injStep n hn k h).support, ∀ a' ∈ (injStep n hn k h).support,
        |injCondExp n r g (k + 1) (Fin.snoc h a) -
          injCondExp n r g (k + 1) (Fin.snoc h a')| ≤ if hk : k < r then 2 * w ⟨k, hk⟩ else 0 := by
  intro k hk h hh a ha a' ha'
  have hk_le_n : k ≤ n := (hk.trans_le hr).le
  have hkn : k < n := hk.trans_le hr
  have hinj : Function.Injective h := (mem_support_injSeqProcess_iff hn hk_le_n h).mp hh
  have haS : a ∈ injAvail n k h := by
    simpa [injStep, dite_eq_left hkn, mem_support_uniformOfFinset_iff] using ha
  have ha'S : a' ∈ injAvail n k h := by
    simpa [injStep, dite_eq_left hkn, mem_support_uniformOfFinset_iff] using ha'
  rw [dite_eq_left hk]
  exact injCondExp_diff_le_weighted hr g hw_nonneg hw_anti hg hk h hinj haS ha'S

private lemma exp_arg_eq (r : ℕ) (B t : ℝ) :
    -2 * t ^ 2 / ∑ _k ∈ Finset.range r, (2 * B) ^ 2 = -(t ^ 2) / (2 * (r : ℝ) * B ^ 2) := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_cases h0 : (r : ℝ) * (2 * B) ^ 2 = 0
  · have h2 : 2 * (r : ℝ) * B ^ 2 = 0 := by nlinarith
    rw [h0, h2, div_zero, div_zero]
  · field_simp [h0]

private lemma exp_arg_weighted_eq {r : ℕ} (w : Fin r → ℝ) (t : ℝ) :
    -2 * t ^ 2 / ∑ k ∈ Finset.range r, (if hk : k < r then 2 * w ⟨k, hk⟩ else 0) ^ 2 =
      -(t ^ 2) / (2 * ∑ j : Fin r, w j ^ 2) := by
  have hsum : ∑ k ∈ Finset.range r, (if hk : k < r then 2 * w ⟨k, hk⟩ else 0) ^ 2 =
      4 * ∑ j : Fin r, w j ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      (if hk : k < r then 2 * w ⟨k, hk⟩ else 0) ^ 2)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.isLt]
    ring
  rw [hsum]
  by_cases h0 : 4 * ∑ j : Fin r, w j ^ 2 = 0
  · have h2 : 2 * ∑ j : Fin r, w j ^ 2 = 0 := by linarith
    rw [h0, h2, div_zero, div_zero]
  · field_simp [h0]
    ring

/-- Two-sided concentration for additive functionals `∑ j : Fin r, g j (σ j)` under the uniform
random injection process `injSeqProcess n hn r` (`r ≤ n`). -/
theorem inj_averaged_bounded_differences {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (g : Fin r → Fin n → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hg : ∀ j a a', |g j a - g j a'| ≤ B) :
    ((injSeqProcess n hn r).toOuterMeasure
      {σ | t ≤ |(∑ j : Fin r, g j (σ j)) -
        ∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j)|}).toReal ≤
      2 * Real.exp (-(t ^ 2) / (2 * (r : ℝ) * B ^ 2)) := by
  let X := injCondExp n r g
  have hmean : ∀ k, k < r → ∀ h ∈ (seqProcess (injStep n hn) k).support,
      ∑' a : Fin n, ((injStep n hn k h) a).toReal * X (k + 1) (Fin.snoc h a) = X k h :=
    fun k hk h hh => injCondExp_step_sum hn hr g hk h
      ((mem_support_injSeqProcess_iff hn (by omega : k ≤ n) h).mp hh)
  have htail := seqProcess_abs_sub_ge_le (injStep n hn) X (fun _ => 2 * B) r hmean
    (injCondExp_range_bound hn g (fun _ => 2 * B) (injSeqProcess_hdiff hn hr g hB hg)) ht
  have heq : {σ : Fin r → Fin n | t ≤ |(∑ j : Fin r, g j (σ j)) -
        ∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j)|} =
      {σ : Fin r → Fin n | t ≤ |X r σ - X 0 Fin.elim0|} := by
    ext σ
    simp only [Set.mem_ofPred_eq, X, injCondExp_self, injCondExp_zero_eq_mean hn hr g]
  rw [heq, injSeqProcess]
  exact htail.trans_eq (by rw [exp_arg_eq])

/-- Lower tail concentration for additive functionals under `injSeqProcess n hn r`. -/
theorem inj_averaged_bounded_differences_le_mean_sub {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (g : Fin r → Fin n → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hg : ∀ j a a', |g j a - g j a'| ≤ B) :
    ((injSeqProcess n hn r).toOuterMeasure
      {σ | ∑ j : Fin r, g j (σ j) ≤
        (∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j)) - t}).toReal ≤
      Real.exp (-(t ^ 2) / (2 * (r : ℝ) * B ^ 2)) := by
  let X := injCondExp n r g
  have hmean : ∀ k, k < r → ∀ h ∈ (seqProcess (injStep n hn) k).support,
      X k h ≤ ∑' a : Fin n, ((injStep n hn k h) a).toReal * X (k + 1) (Fin.snoc h a) :=
    fun k hk h hh => (injCondExp_step_sum hn hr g hk h
      ((mem_support_injSeqProcess_iff hn (by omega : k ≤ n) h).mp hh)).ge
  have htail := seqProcess_le_le (injStep n hn) X (fun _ => 2 * B) r hmean
    (injCondExp_range_bound hn g (fun _ => 2 * B) (injSeqProcess_hdiff hn hr g hB hg)) ht
  have heq : {σ : Fin r → Fin n | ∑ j : Fin r, g j (σ j) ≤
        (∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j)) - t} =
      {σ : Fin r → Fin n | X r σ ≤ X 0 Fin.elim0 - t} := by
    ext σ
    simp only [Set.mem_ofPred_eq, X, injCondExp_self, injCondExp_zero_eq_mean hn hr g]
  rw [heq, injSeqProcess]
  exact htail.trans_eq (by rw [exp_arg_eq])

/-- Upper tail concentration for additive functionals under `injSeqProcess n hn r`. -/
theorem inj_averaged_bounded_differences_ge_mean_add {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (g : Fin r → Fin n → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hg : ∀ j a a', |g j a - g j a'| ≤ B) :
    ((injSeqProcess n hn r).toOuterMeasure
      {σ | (∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j)) + t ≤
        ∑ j : Fin r, g j (σ j)}).toReal ≤
      Real.exp (-(t ^ 2) / (2 * (r : ℝ) * B ^ 2)) := by
  let X := injCondExp n r g
  have hmean : ∀ k, k < r → ∀ h ∈ (seqProcess (injStep n hn) k).support,
      ∑' a : Fin n, ((injStep n hn k h) a).toReal * X (k + 1) (Fin.snoc h a) ≤ X k h :=
    fun k hk h hh => (injCondExp_step_sum hn hr g hk h
      ((mem_support_injSeqProcess_iff hn (by omega : k ≤ n) h).mp hh)).le
  have htail := seqProcess_ge_le (injStep n hn) X (fun _ => 2 * B) r hmean
    (injCondExp_range_bound hn g (fun _ => 2 * B) (injSeqProcess_hdiff hn hr g hB hg)) ht
  have heq : {σ : Fin r → Fin n |
        (∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j)) + t ≤
          ∑ j : Fin r, g j (σ j)} =
      {σ : Fin r → Fin n | X 0 Fin.elim0 + t ≤ X r σ} := by
    ext σ
    simp only [Set.mem_ofPred_eq, X, injCondExp_self, injCondExp_zero_eq_mean hn hr g]
  rw [heq, injSeqProcess]
  exact htail.trans_eq (by rw [exp_arg_eq])

/-- Lower tail concentration for `∑ j : Fin r, g j (π (Fin.castLE hr j))` under a uniformly
random permutation `π : Equiv.Perm (Fin n)`. -/
theorem perm_sum_eval_le_mean_sub {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (g : Fin r → Fin n → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hg : ∀ j a a', |g j a - g j a'| ≤ B) :
    let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
    let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (Fin.castLE hr j))
    (U.toOuterMeasure {π | f π ≤ (∑ π', (U π').toReal * f π') - t}).toReal ≤
      Real.exp (-(t ^ 2) / (2 * (r : ℝ) * B ^ 2)) := by
  dsimp only
  let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  let proj : Equiv.Perm (Fin n) → Fin r → Fin n := fun π i => π (Fin.castLE hr i)
  have hmap : U.map proj = injSeqProcess n hn r :=
    map_castLE_uniformPerm_eq_injSeqProcess n hn r hr
  have hmean : ∑ π', (U π').toReal * ∑ j : Fin r, g j (π' (Fin.castLE hr j)) =
      ∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j) := by
    rw [← hmap, sum_map_mul]
  rw [hmean]
  have hpre : {π : Equiv.Perm (Fin n) | ∑ j : Fin r, g j (π (Fin.castLE hr j)) ≤
        (∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j)) - t} =
      proj ⁻¹' {σ : Fin r → Fin n | ∑ j : Fin r, g j (σ j) ≤
        (∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j)) - t} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
  exact inj_averaged_bounded_differences_le_mean_sub hn hr g hB ht hg

/-- Upper tail concentration for `∑ j : Fin r, g j (π (Fin.castLE hr j))` under a uniformly
random permutation `π : Equiv.Perm (Fin n)`. -/
theorem perm_sum_eval_ge_mean_add {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (g : Fin r → Fin n → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hg : ∀ j a a', |g j a - g j a'| ≤ B) :
    let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
    let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (Fin.castLE hr j))
    (U.toOuterMeasure {π | (∑ π', (U π').toReal * f π') + t ≤ f π}).toReal ≤
      Real.exp (-(t ^ 2) / (2 * (r : ℝ) * B ^ 2)) := by
  dsimp only
  let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  let proj : Equiv.Perm (Fin n) → Fin r → Fin n := fun π i => π (Fin.castLE hr i)
  have hmap : U.map proj = injSeqProcess n hn r :=
    map_castLE_uniformPerm_eq_injSeqProcess n hn r hr
  have hmean : ∑ π', (U π').toReal * ∑ j : Fin r, g j (π' (Fin.castLE hr j)) =
      ∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j) := by
    rw [← hmap, sum_map_mul]
  rw [hmean]
  have hpre : {π : Equiv.Perm (Fin n) |
        (∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j)) + t ≤
          ∑ j : Fin r, g j (π (Fin.castLE hr j))} =
      proj ⁻¹' {σ : Fin r → Fin n |
        (∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g j (y j)) + t ≤
          ∑ j : Fin r, g j (σ j)} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
  exact inj_averaged_bounded_differences_ge_mean_add hn hr g hB ht hg

/-- Extend a permutation `p : Equiv.Perm (Fin r)` (`r ≤ n`) to `Equiv.Perm (Fin n)` fixing
coordinates `≥ r`. -/
def extendPermFin {r n : ℕ} (hr : r ≤ n) (p : Equiv.Perm (Fin r)) : Equiv.Perm (Fin n) where
  toFun x := if hx : x.1 < r then Fin.castLE hr (p ⟨x.1, hx⟩) else x
  invFun x := if hx : x.1 < r then Fin.castLE hr (p.symm ⟨x.1, hx⟩) else x
  left_inv x := by
    by_cases hx : x.1 < r
    · simp [hx]
    · simp [hx]
  right_inv x := by
    by_cases hx : x.1 < r
    · simp [hx]
    · simp [hx]

/-- Every weight vector `w : Fin r → ℝ` can be permuted into antitone (nonincreasing) order. -/
theorem exists_antitone_perm {r : ℕ} (w : Fin r → ℝ) :
    ∃ p : Equiv.Perm (Fin r), Antitone (w ∘ p) :=
  ⟨Tuple.sort (fun i => -w i), fun _ _ hij =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -w i) hij)⟩

/-- Weighted concentration for arbitrary (unsorted) coordinate oscillation bounds `w : Fin r → ℝ`
under a uniformly random permutation `π : Equiv.Perm (Fin n)`. -/
theorem perm_sum_eval_weighted_abs_sub_ge_le {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (g : Fin r → Fin n → ℝ) {w : Fin r → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j)
    (hg : ∀ j a a', |g j a - g j a'| ≤ w j) {t : ℝ} (ht : 0 ≤ t) :
    let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
    let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (Fin.castLE hr j))
    (U.toOuterMeasure {π | t ≤ |f π - ∑ π', (U π').toReal * f π'|}).toReal ≤
      2 * Real.exp (-(t ^ 2) / (2 * ∑ j : Fin r, w j ^ 2)) := by
  dsimp only
  obtain ⟨p, hp⟩ := exists_antitone_perm w
  let q : Equiv.Perm (Fin n) := extendPermFin hr p
  let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (Fin.castLE hr j))
  let g' : Fin r → Fin n → ℝ := fun j x => g (p j) x
  let w' : Fin r → ℝ := fun j => w (p j)
  let c' : ℕ → ℝ := fun k => if hk : k < r then 2 * w' ⟨k, hk⟩ else 0
  have hg' : ∀ j a a', |g' j a - g' j a'| ≤ w' j := fun j a a' => hg (p j) a a'
  let X := injCondExp n r g'
  have hmean : ∀ k, k < r → ∀ h ∈ (seqProcess (injStep n hn) k).support,
      ∑' a : Fin n, ((injStep n hn k h) a).toReal * X (k + 1) (Fin.snoc h a) = X k h :=
    fun k hk h hh => injCondExp_step_sum hn hr g' hk h
      ((mem_support_injSeqProcess_iff hn (by omega : k ≤ n) h).mp hh)
  have h_inj := seqProcess_abs_sub_ge_le (injStep n hn) X c' r hmean
    (injCondExp_range_bound hn g' c'
      (injSeqProcess_hdiff_weighted hn hr g' (fun j => hw_nonneg (p j)) hp hg')) ht
  have heq_inj : {σ : Fin r → Fin n | t ≤ |(∑ j : Fin r, g' j (σ j)) -
        ∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g' j (y j)|} =
      {σ : Fin r → Fin n | t ≤ |X r σ - X 0 Fin.elim0|} := by
    ext σ
    simp only [Set.mem_ofPred_eq, X, injCondExp_self, injCondExp_zero_eq_mean hn hr g']
  rw [exp_arg_weighted_eq] at h_inj
  have hsum_w : ∑ j : Fin r, w' j ^ 2 = ∑ j : Fin r, w j ^ 2 :=
    Equiv.sum_comp p fun j => w j ^ 2
  rw [hsum_w] at h_inj
  let proj : Equiv.Perm (Fin n) → Fin r → Fin n := fun π j => (π * q) (Fin.castLE hr j)
  have hq_apply : ∀ j : Fin r, q (Fin.castLE hr j) = Fin.castLE hr (p j) := by
    intro j
    simp [q, extendPermFin, j.isLt]
  have hf_eq : ∀ π : Equiv.Perm (Fin n),
      f π = ∑ j : Fin r, g' j (proj π j) := by
    intro π
    simp only [f, g', proj, Equiv.Perm.mul_apply, hq_apply]
    exact (Equiv.sum_comp p fun j => g j (π (Fin.castLE hr j))).symm
  have hU_mul : U.map (· * q) = U := by
    ext π
    rw [PMF.map_apply, tsum_eq_single (π * q⁻¹)]
    · simp [U, PMF.uniformOfFintype_apply]
    · intro π' hπ'
      refine ite_eq_right fun hEq => absurd ?_ hπ'
      rw [hEq, mul_assoc, mul_inv_cancel, mul_one]
  have hproj_map : U.map proj = injSeqProcess n hn r := by
    have : proj = (fun π i => π (Fin.castLE hr i)) ∘ (· * q) := rfl
    rw [this, ← PMF.map_comp, hU_mul]
    exact map_castLE_uniformPerm_eq_injSeqProcess n hn r hr
  have hmean_eq : ∑ π', (U π').toReal * f π' =
      ∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g' j (y j) := by
    calc ∑ π', (U π').toReal * f π'
        = ∑ π', (U π').toReal * ∑ j : Fin r, g' j (proj π' j) := by
          refine Finset.sum_congr rfl fun π' _ => by rw [hf_eq]
      _ = ∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g' j (y j) := by
          rw [← hproj_map, sum_map_mul]
  have hprob_eq : (U.toOuterMeasure {π | t ≤ |f π - ∑ π', (U π').toReal * f π'|}).toReal =
      ((injSeqProcess n hn r).toOuterMeasure
        {σ | t ≤ |(∑ j : Fin r, g' j (σ j)) -
          ∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g' j (y j)|}).toReal := by
    have hpre : {π : Equiv.Perm (Fin n) | t ≤ |f π - ∑ π', (U π').toReal * f π'|} =
        proj ⁻¹' {σ : Fin r → Fin n | t ≤ |(∑ j : Fin r, g' j (σ j)) -
          ∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g' j (y j)|} := by
      ext π
      rw [hmean_eq]
      simp [hf_eq]
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hproj_map]
  rw [hprob_eq, heq_inj]
  exact h_inj

/-- Weighted lower-tail concentration for arbitrary (unsorted) coordinate oscillation bounds
`w : Fin r → ℝ` under a uniformly random permutation `π : Equiv.Perm (Fin n)`. -/
theorem perm_sum_eval_weighted_le_mean_sub {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (g : Fin r → Fin n → ℝ) {w : Fin r → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j)
    (hg : ∀ j a a', |g j a - g j a'| ≤ w j) {t : ℝ} (ht : 0 ≤ t) :
    let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
    let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (Fin.castLE hr j))
    (U.toOuterMeasure {π | f π ≤ (∑ π', (U π').toReal * f π') - t}).toReal ≤
      Real.exp (-(t ^ 2) / (2 * ∑ j : Fin r, w j ^ 2)) := by
  dsimp only
  obtain ⟨p, hp⟩ := exists_antitone_perm w
  let q : Equiv.Perm (Fin n) := extendPermFin hr p
  let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (Fin.castLE hr j))
  let g' : Fin r → Fin n → ℝ := fun j x => g (p j) x
  let w' : Fin r → ℝ := fun j => w (p j)
  let c' : ℕ → ℝ := fun k => if hk : k < r then 2 * w' ⟨k, hk⟩ else 0
  have hg' : ∀ j a a', |g' j a - g' j a'| ≤ w' j := fun j a a' => hg (p j) a a'
  let X := injCondExp n r g'
  have hmean : ∀ k, k < r → ∀ h ∈ (seqProcess (injStep n hn) k).support,
      X k h ≤ ∑' a : Fin n, ((injStep n hn k h) a).toReal * X (k + 1) (Fin.snoc h a) :=
    fun k hk h hh => (injCondExp_step_sum hn hr g' hk h
      ((mem_support_injSeqProcess_iff hn (by omega : k ≤ n) h).mp hh)).ge
  have h_inj := seqProcess_le_le (injStep n hn) X c' r hmean
    (injCondExp_range_bound hn g' c'
      (injSeqProcess_hdiff_weighted hn hr g' (fun j => hw_nonneg (p j)) hp hg')) ht
  have heq_inj : {σ : Fin r → Fin n | ∑ j : Fin r, g' j (σ j) ≤
        (∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g' j (y j)) - t} =
      {σ : Fin r → Fin n | X r σ ≤ X 0 Fin.elim0 - t} := by
    ext σ
    simp only [Set.mem_ofPred_eq, X, injCondExp_self, injCondExp_zero_eq_mean hn hr g']
  rw [exp_arg_weighted_eq] at h_inj
  have hsum_w : ∑ j : Fin r, w' j ^ 2 = ∑ j : Fin r, w j ^ 2 :=
    Equiv.sum_comp p fun j => w j ^ 2
  rw [hsum_w] at h_inj
  let proj : Equiv.Perm (Fin n) → Fin r → Fin n := fun π j => (π * q) (Fin.castLE hr j)
  have hq_apply : ∀ j : Fin r, q (Fin.castLE hr j) = Fin.castLE hr (p j) := by
    intro j
    simp [q, extendPermFin, j.isLt]
  have hf_eq : ∀ π : Equiv.Perm (Fin n),
      f π = ∑ j : Fin r, g' j (proj π j) := by
    intro π
    simp only [f, g', proj, Equiv.Perm.mul_apply, hq_apply]
    exact (Equiv.sum_comp p fun j => g j (π (Fin.castLE hr j))).symm
  have hU_mul : U.map (· * q) = U := by
    ext π
    rw [PMF.map_apply, tsum_eq_single (π * q⁻¹)]
    · simp [U, PMF.uniformOfFintype_apply]
    · intro π' hπ'
      refine ite_eq_right fun hEq => absurd ?_ hπ'
      rw [hEq, mul_assoc, mul_inv_cancel, mul_one]
  have hproj_map : U.map proj = injSeqProcess n hn r := by
    have : proj = (fun π i => π (Fin.castLE hr i)) ∘ (· * q) := rfl
    rw [this, ← PMF.map_comp, hU_mul]
    exact map_castLE_uniformPerm_eq_injSeqProcess n hn r hr
  have hmean_eq : ∑ π', (U π').toReal * f π' =
      ∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g' j (y j) := by
    calc ∑ π', (U π').toReal * f π'
        = ∑ π', (U π').toReal * ∑ j : Fin r, g' j (proj π' j) := by
          refine Finset.sum_congr rfl fun π' _ => by rw [hf_eq]
      _ = ∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g' j (y j) := by
          rw [← hproj_map, sum_map_mul]
  have hprob_eq : (U.toOuterMeasure {π | f π ≤ (∑ π', (U π').toReal * f π') - t}).toReal =
      ((injSeqProcess n hn r).toOuterMeasure
        {σ | ∑ j : Fin r, g' j (σ j) ≤
          (∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g' j (y j)) - t}).toReal := by
    have hpre : {π : Equiv.Perm (Fin n) | f π ≤ (∑ π', (U π').toReal * f π') - t} =
        proj ⁻¹' {σ : Fin r → Fin n | ∑ j : Fin r, g' j (σ j) ≤
          (∑ y, ((injSeqProcess n hn r) y).toReal * ∑ j : Fin r, g' j (y j)) - t} := by
      ext π
      rw [hmean_eq]
      simp [hf_eq]
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hproj_map]
  rw [hprob_eq, heq_inj]
  exact h_inj

/-- Any injective map `a : Fin r → Fin n` extends to a permutation `p : Equiv.Perm (Fin n)`
mapping `Fin.castLE hr j` to `a j` for every `j : Fin r`. -/
theorem exists_perm_extend_inj {r n : ℕ} (hr : r ≤ n) (a : Fin r → Fin n)
    (ha : Function.Injective a) :
    ∃ p : Equiv.Perm (Fin n), ∀ j : Fin r, p (Fin.castLE hr j) = a j := by
  classical
  have hc_lt : Fintype.card {x : Fin n // x.1 < r} = r := by
    have he : {x : Fin n // x.1 < r} ≃ Fin r :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun j => ⟨Fin.castLE hr j, j.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr he, Fintype.card_fin]
  have hc_ge : Fintype.card {x : Fin n // ¬ x.1 < r} = n - r := by
    have hsum := Fintype.card_sum (α := {x : Fin n // x.1 < r}) (β := {x : Fin n // ¬ x.1 < r})
    rw [Fintype.card_congr (Equiv.sumCompl (fun x : Fin n => x.1 < r)), Fintype.card_fin,
      hc_lt] at hsum
    omega
  have hc_rng : Fintype.card {y : Fin n // y ∈ Set.range a} = r := by
    rw [Fintype.card_congr (Equiv.ofInjective a ha).symm, Fintype.card_fin]
  have hc_compl : Fintype.card {y : Fin n // y ∉ Set.range a} = n - r := by
    have hsum := Fintype.card_sum (α := {y : Fin n // y ∈ Set.range a})
      (β := {y : Fin n // y ∉ Set.range a})
    rw [Fintype.card_congr (Equiv.sumCompl (fun y : Fin n => y ∈ Set.range a)), Fintype.card_fin,
      hc_rng] at hsum
    omega
  let eLt : {x : Fin n // x.1 < r} ≃ {y : Fin n // y ∈ Set.range a} :=
    { toFun := fun x => ⟨a ⟨x.1.1, x.2⟩, ⟨⟨x.1.1, x.2⟩, rfl⟩⟩
      invFun := fun y =>
        let j := (Equiv.ofInjective a ha).symm y
        ⟨Fin.castLE hr j, j.isLt⟩
      left_inv := fun x => by
        ext
        have : (Equiv.ofInjective a ha).symm ⟨a ⟨x.1.1, x.2⟩, ⟨⟨x.1.1, x.2⟩, rfl⟩⟩ =
            ⟨x.1.1, x.2⟩ := by
          apply (Equiv.ofInjective a ha).injective
          simp [Equiv.ofInjective_apply]
        simp [this]
      right_inv := fun y => by
        apply Subtype.ext
        exact congrArg Subtype.val ((Equiv.ofInjective a ha).apply_symm_apply y) }
  let eGe : {x : Fin n // ¬ x.1 < r} ≃ {y : Fin n // y ∉ Set.range a} :=
    Fintype.equivOfCardEq (hc_ge.trans hc_compl.symm)
  let p : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (fun x : Fin n => x.1 < r)).symm.trans
      ((Equiv.sumCongr eLt eGe).trans (Equiv.sumCompl (fun y : Fin n => y ∈ Set.range a)))
  refine ⟨p, fun j => ?_⟩
  simp [p, eLt]

/-- Weighted two-sided concentration for `∑ j : Fin r, g j (π (a j))` along any injective
sequence `a : Fin r → Fin n`. -/
theorem perm_sum_eval_inj_weighted_abs_sub_ge_le {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (a : Fin r → Fin n) (ha : Function.Injective a)
    (g : Fin r → Fin n → ℝ) {w : Fin r → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j)
    (hg : ∀ j x x', |g j x - g j x'| ≤ w j) {t : ℝ} (ht : 0 ≤ t) :
    let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
    let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (a j))
    (U.toOuterMeasure {π | t ≤ |f π - ∑ π', (U π').toReal * f π'|}).toReal ≤
      2 * Real.exp (-(t ^ 2) / (2 * ∑ j : Fin r, w j ^ 2)) := by
  dsimp only
  obtain ⟨p, hp⟩ := exists_perm_extend_inj hr a ha
  let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (a j))
  let f₀ : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (Fin.castLE hr j))
  have hf_eq : ∀ π : Equiv.Perm (Fin n), f₀ (π * p) = f π := fun π => by
    simp only [f₀, f, Equiv.Perm.mul_apply, hp]
  have hU_mul : U.map (· * p) = U := by
    ext π
    rw [PMF.map_apply, tsum_eq_single (π * p⁻¹)]
    · simp [U, PMF.uniformOfFintype_apply]
    · intro π' hπ'
      refine ite_eq_right fun hEq => absurd ?_ hπ'
      rw [hEq, mul_assoc, mul_inv_cancel, mul_one]
  have hmean : ∑ π', (U π').toReal * f₀ π' = ∑ π', (U π').toReal * f π' := by
    calc ∑ π', (U π').toReal * f₀ π'
        = ∑ π', (U π').toReal * f₀ (π' * p) := by
          conv_lhs => rw [← hU_mul, sum_map_mul]
      _ = ∑ π', (U π').toReal * f π' := by
          refine Finset.sum_congr rfl fun π' _ => by rw [hf_eq]
  have hprob : (U.toOuterMeasure {π | t ≤ |f π - ∑ π', (U π').toReal * f π'|}).toReal =
      (U.toOuterMeasure {π | t ≤ |f₀ π - ∑ π', (U π').toReal * f₀ π'|}).toReal := by
    have hpre : {π | t ≤ |f π - ∑ π', (U π').toReal * f π'|} =
        (· * p) ⁻¹' {π | t ≤ |f₀ π - ∑ π', (U π').toReal * f₀ π'|} := by
      ext π; simp [hf_eq, hmean]
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hU_mul]
  rw [hprob]
  exact perm_sum_eval_weighted_abs_sub_ge_le hn hr g hw_nonneg hg ht

/-- Weighted lower-tail concentration for `∑ j : Fin r, g j (π (a j))` along any injective
sequence `a : Fin r → Fin n`. -/
theorem perm_sum_eval_inj_weighted_le_mean_sub {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (a : Fin r → Fin n) (ha : Function.Injective a)
    (g : Fin r → Fin n → ℝ) {w : Fin r → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j)
    (hg : ∀ j x x', |g j x - g j x'| ≤ w j) {t : ℝ} (ht : 0 ≤ t) :
    let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
    let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (a j))
    (U.toOuterMeasure {π | f π ≤ (∑ π', (U π').toReal * f π') - t}).toReal ≤
      Real.exp (-(t ^ 2) / (2 * ∑ j : Fin r, w j ^ 2)) := by
  dsimp only
  obtain ⟨p, hp⟩ := exists_perm_extend_inj hr a ha
  let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (a j))
  let f₀ : Equiv.Perm (Fin n) → ℝ := fun π => ∑ j : Fin r, g j (π (Fin.castLE hr j))
  have hf_eq : ∀ π : Equiv.Perm (Fin n), f₀ (π * p) = f π := fun π => by
    simp only [f₀, f, Equiv.Perm.mul_apply, hp]
  have hU_mul : U.map (· * p) = U := by
    ext π
    rw [PMF.map_apply, tsum_eq_single (π * p⁻¹)]
    · simp [U, PMF.uniformOfFintype_apply]
    · intro π' hπ'
      refine ite_eq_right fun hEq => absurd ?_ hπ'
      rw [hEq, mul_assoc, mul_inv_cancel, mul_one]
  have hmean : ∑ π', (U π').toReal * f₀ π' = ∑ π', (U π').toReal * f π' := by
    calc ∑ π', (U π').toReal * f₀ π'
        = ∑ π', (U π').toReal * f₀ (π' * p) := by
          conv_lhs => rw [← hU_mul, sum_map_mul]
      _ = ∑ π', (U π').toReal * f π' := by
          refine Finset.sum_congr rfl fun π' _ => by rw [hf_eq]
  have hprob : (U.toOuterMeasure {π | f π ≤ (∑ π', (U π').toReal * f π') - t}).toReal =
      (U.toOuterMeasure {π | f₀ π ≤ (∑ π', (U π').toReal * f₀ π') - t}).toReal := by
    have hpre : {π | f π ≤ (∑ π', (U π').toReal * f π') - t} =
        (· * p) ⁻¹' {π | f₀ π ≤ (∑ π', (U π').toReal * f₀ π') - t} := by
      ext π; simp [hf_eq, hmean]
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hU_mul]
  rw [hprob]
  exact perm_sum_eval_weighted_le_mean_sub hn hr g hw_nonneg hg ht

end CslibFrontier.Probability

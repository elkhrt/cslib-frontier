/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.PCRWeakRank.Operators
public import CslibFrontier.Logics.Propositional.Algebraic.PCRWeakRank.SizeDegree
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Calculus with Resolution, Weak Pigeonhole, and the Weak Rank Principle

This module combines Polynomial Calculus with Resolution (PCR), its degree–size tradeoffs and
Tseitin lower bounds (`CslibFrontier.Logics.Propositional.Algebraic.PCRWeakRank.SizeDegree`),
and algebraic lower-bound operators
(`CslibFrontier.Logics.Propositional.Algebraic.PCRWeakRank.Operators`)
to prove sharp degree and exponential monomial-size lower bounds for the weak functional
pigeonhole principle and the weak matrix rank principle over arbitrary fields and nontrivial
commutative rings.

## Main definitions

* `Cslib.Logic.PL.Algebraic.algFPHP_PCR`: the twin-variable PCR formulation of the algebraic
  functional pigeonhole principle `algFPHP(m, n)` (all axioms of degree at most `2`).
* `Cslib.Logic.PL.Algebraic.WeakRankVar`, `Cslib.Logic.PL.Algebraic.weakRankPoly`,
  `Cslib.Logic.PL.Algebraic.weakRankSystem`, `Cslib.Logic.PL.Algebraic.weakRankBool`,
  `Cslib.Logic.PL.Algebraic.weakRankPCR`: the weak matrix rank principle asserting `A * B = I_m`
  for an `m × n` matrix `A` and an `n × m` matrix `B`, in pure PC, Boolean PC, and twin-variable
  PCR forms.

## Main results

* `Cslib.Logic.PL.Algebraic.not_pc_refutableInDegree_algFPHP_of_le`,
  `Cslib.Logic.PL.Algebraic.not_pcr_refutableInDegree_algFPHP_of_le`: over any integral domain (in
  particular any field of arbitrary characteristic), for every `m` and `n ≥ 1`, neither `algFPHP`
  nor `algFPHP_PCR` admits a refutation of degree at most `(n + 1) / 2`.
* `Cslib.Logic.PL.Algebraic.two_pow_le_of_pc_refutableInSize_algFPHP`: over any nontrivial
  commutative ring, for every `m > n`, every PC refutation of `algFPHP m n` has monomial size at
  least `2 ^ (n / 12)`.
* `Cslib.Logic.PL.Algebraic.exists_commonZero_weakRankSystem_iff`,
  `Cslib.Logic.PL.Algebraic.exists_pcr_refutableInDegree_weakRankPCR_iff`: over any field,
  `weakRankSystem m n` is satisfiable iff `m ≤ n` and refutable in PC/PCR iff `n < m`.
* `Cslib.Logic.PL.Algebraic.not_pc_refutableInDegree_weakRankSystem`,
  `Cslib.Logic.PL.Algebraic.not_pc_refutableInDegree_weakRankBool`,
  `Cslib.Logic.PL.Algebraic.not_pcr_refutableInDegree_weakRankPCR`: over any integral domain, for
  every `m` and `n ≥ 1`, the weak rank principle requires PC and PCR degree greater than
  `(n + 1) / 2`.
* `Cslib.Logic.PL.Algebraic.two_pow_le_of_pc_refutableInSize_weakRankSystem`,
  `Cslib.Logic.PL.Algebraic.two_pow_le_of_pc_refutableInSize_weakRankBool`: over any nontrivial
  commutative ring, for every `m > n`, every PC refutation of the weak rank principle has monomial
  size at least `2 ^ (n / 12)`.
* `Cslib.Logic.PL.Algebraic.pc_refutableInDegree_two_algFPHP_two_one`,
  `Cslib.Logic.PL.Algebraic.pc_refutableInDegree_three_weakRankSystem_two_one`: concrete explicit
  refutations witnessing tightness and non-vacuity.
-/

public section

namespace Cslib.Logic.PL.Algebraic

open MvPolynomial Finset
open Cslib.Logic.PL

private theorem exists_mem_support_of_mem_support_sum {ι α M : Type*} [AddCommMonoid M]
    {s : Finset ι} {f : ι → α →₀ M} {a : α} (ha : a ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, a ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx] at ha
    rcases Finset.mem_union.1 (Finsupp.support_add ha) with hax | has
    · exact ⟨x, Finset.mem_insert_self _ _, hax⟩
    · obtain ⟨i, hi, hai⟩ := ih has
      exact ⟨i, Finset.mem_insert_of_mem hi, hai⟩

private theorem exists_mem_support_mv_sum {ι σ R : Type*} [CommSemiring R]
    {s : Finset ι} {f : ι → MvPolynomial σ R} {μ : σ →₀ ℕ} (hμ : μ ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, μ ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hμ
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx] at hμ
    rcases Finset.mem_union.1 (MvPolynomial.support_add hμ) with hμx | hμs
    · exact ⟨x, Finset.mem_insert_self _ _, hμx⟩
    · obtain ⟨i, hi, hμi⟩ := ih hμs
      exact ⟨i, Finset.mem_insert_of_mem hi, hμi⟩

/-! ### Degree lower bounds for weak functional pigeonhole in PC and PCR -/

section WeakFPHPDegree

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- The twin-variable PCR formulation of `algFPHP m n R`: the pigeon, functionality, and hole
constraints embedded into positive twin variables (combined with `PCR.axioms`). -/
@[expose] noncomputable def algFPHP_PCR (m n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (Literal (Fin m × Fin n)) R) :=
  (algFPHPConstraints m n R).map (PCR.embedPos R)

private theorem totalDegree_algFPHPPigeonPoly_eq_one [Nontrivial R] (hn : 1 ≤ n) (i : Fin m) :
    (algFPHPPigeonPoly (n := n) (R := R) i).totalDegree = 1 := by
  refine le_antisymm (totalDegree_algFPHPPigeonPoly_le i) ?_
  let j₀ : Fin n := ⟨0, hn⟩
  have hmem : Finsupp.single (i, j₀) 1 ∈ (algFPHPPigeonPoly (n := n) (R := R) i).support := by
    rw [mem_support_iff, algFPHPPigeonPoly, coeff_sub, coeff_one,
      ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, zero_sub, neg_ne_zero, coeff_sum]
    rw [Finset.sum_eq_single j₀]
    · simp [coeff_X]
    · intro j _ hne
      have hpne : (i, j) ≠ (i, j₀) := fun e => hne (Prod.mk.inj e).2
      simp [coeff_X, Finsupp.single_eq_single_iff, hpne]
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  have hle := le_totalDegree hmem
  simpa using hle

private theorem card_le_totalDegree_of_mem_matchingProj_support {ι κ : Type*}
    {p : MvPolynomial (ι × κ) R} {T : Finset (ι × κ)} (hT : T ∈ (matchingProj R p).support) :
    T.card ≤ p.totalDegree := by
  classical
  have hmem : T ∈ (∑ μ ∈ p.support, matchingProj R (monomial μ (p.coeff μ))).support := by
    rw [← map_sum, ← p.as_sum]
    exact hT
  obtain ⟨μ, hμ, hμT⟩ := exists_mem_support_of_mem_support_sum hmem
  rw [matchingProj_monomial] at hμT
  split_ifs at hμT with hm
  · have hEq : T = μ.support := Finset.mem_singleton.1 (Finsupp.support_single_subset hμT)
    subst hEq
    have hcard : μ.support.card ≤ μ.degree := by
      change μ.support.card ≤ ∑ v ∈ μ.support, μ v
      calc μ.support.card = ∑ _v ∈ μ.support, 1 := by simp
        _ ≤ ∑ v ∈ μ.support, μ v := Finset.sum_le_sum fun v hv =>
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
    exact hcard.trans (le_totalDegree hμ)
  · simp at hμT

/-- **PC degree lower bound for the weak functional pigeonhole principle**: over any integral
domain `R` (in particular any field of arbitrary characteristic), for every `m : ℕ` and `n ≥ 1`,
`algFPHP m n R` has no Polynomial Calculus refutation of degree at most `(n + 1) / 2`. -/
theorem not_pc_refutableInDegree_algFPHP_of_le [IsDomain R] (hn : 1 ≤ n) {d : ℕ}
    (hd : d ≤ (n + 1) / 2) : ¬ PC.RefutableInDegree (algFPHP m n R) d := by
  have hdH : 2 * d ≤ (Finset.univ : Finset (Fin n)).card + 1 := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  refine PC.not_refutableInDegree_of_projection (matchingProj R)
    (matchingIdeal R Finset.univ Finset.univ d) ?_ ?_ ?_
  · rw [matchingProj_one]
    exact single_empty_notMem_matchingIdeal hdH
  · intro f hf hfd
    rcases mem_algFPHP.1 hf with hc | ⟨v, rfl⟩
    · rcases mem_algFPHPConstraints.1 hc with ⟨i, rfl⟩ | ⟨i, j, j', hlt, rfl⟩ |
          ⟨i, i', j, hlt, rfl⟩
      · have hd1 : 1 ≤ d := by
          have := totalDegree_algFPHPPigeonPoly_eq_one (R := R) hn i
          omega
        rw [algFPHPPigeonPoly, matchingProj_pigeonPoly]
        exact pigeonVec_mem_matchingIdeal isMatching_empty (Finset.empty_subset _)
          (Finset.empty_subset _) (by simp; omega) (by simp)
      · rw [matchingProj_funcAxiom i hlt.ne]
        exact Submodule.zero_mem _
      · rw [matchingProj_holeAxiom hlt.ne j]
        exact Submodule.zero_mem _
    · rw [matchingProj_boolAxiom v]
      exact Submodule.zero_mem _
  · intro v p hp hXp
    by_cases hp0 : p = 0
    · rw [hp0, mul_zero, map_zero]
      exact Submodule.zero_mem _
    have hpd : p.totalDegree + 1 ≤ d := by
      have := hXp
      rw [totalDegree_mul_of_isDomain (X_ne_zero v) hp0, totalDegree_X] at this
      omega
    have hd1 : 1 ≤ d := by omega
    have hdrop : matchingProj R p ∈ matchingIdeal R Finset.univ Finset.univ (d - 1) :=
      mem_matchingIdeal_of_card_le hd1 hdH hp fun T hT =>
        (card_le_totalDegree_of_mem_matchingProj_support hT).trans (by omega)
    rw [matchingProj_X_mul]
    exact mulMatch_mem_matchingIdeal_of_lt (Finset.mem_univ v.1) (Finset.mem_univ v.2) hdrop

/-- **PCR degree lower bound for the weak functional pigeonhole principle**: over any integral
domain `R` (in particular any field of arbitrary characteristic), for every `m : ℕ` and `n ≥ 1`,
`algFPHP_PCR m n R` has no PCR refutation of degree at most `(n + 1) / 2`. -/
theorem not_pcr_refutableInDegree_algFPHP_of_le [IsDomain R] (hn : 1 ≤ n) {d : ℕ}
    (hd : d ≤ (n + 1) / 2) : ¬ PCR.RefutableInDegree (algFPHP_PCR m n R) d := by
  rw [algFPHP_PCR, PCR.refutableInDegree_embedPos_iff, ← algFPHP_eq_append_boolAxioms]
  exact not_pc_refutableInDegree_algFPHP_of_le hn hd

end WeakFPHPDegree

/-! ### Restricted matching projection, greedy matching restrictions, and exponential PC size -/

section MatchingSizeLowerBound

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- The matching projection restricted to pairs inside `P ×ˢ H`: sends a monomial `μ` to
`e_{μ.support}` when `μ.support` is a partial matching contained in `P ×ˢ H`, and to `0`
otherwise. -/
private noncomputable def matchingProjOn (P : Finset (Fin m)) (H : Finset (Fin n)) :
    MvPolynomial (Fin m × Fin n) R →ₗ[R] MatchVec R (Fin m) (Fin n) :=
  PC.monomialOp R fun μ =>
    if IsMatching μ.support ∧ μ.support ⊆ P ×ˢ H then Finsupp.single μ.support 1 else 0

private theorem matchingProjOn_monomial (P : Finset (Fin m)) (H : Finset (Fin n))
    (μ : (Fin m × Fin n) →₀ ℕ) (a : R) :
    matchingProjOn (R := R) P H (monomial μ a) =
      if IsMatching μ.support ∧ μ.support ⊆ P ×ˢ H then Finsupp.single μ.support a else 0 := by
  rw [matchingProjOn, PC.monomialOp_monomial]
  split_ifs <;> simp

private theorem matchingProjOn_one (P : Finset (Fin m)) (H : Finset (Fin n)) :
    matchingProjOn (R := R) P H 1 = Finsupp.single ∅ 1 := by
  rw [matchingProjOn, PC.monomialOp_one]
  simp [isMatching_empty]

private theorem matchingProjOn_X (P : Finset (Fin m)) (H : Finset (Fin n)) (v : Fin m × Fin n) :
    matchingProjOn (R := R) P H (X v) =
      if v ∈ P ×ˢ H then Finsupp.single {v} 1 else 0 := by
  rw [X, matchingProjOn_monomial]
  have hsupp : (Finsupp.single v 1 : (Fin m × Fin n) →₀ ℕ).support = {v} :=
    Finsupp.support_single v one_ne_zero
  have hm : IsMatching ({v} : Finset (Fin m × Fin n)) := by simp [IsMatching]
  rw [hsupp]
  by_cases hv : v ∈ P ×ˢ H
  · rw [ite_eq_left hv, ite_eq_left ⟨hm, Finset.singleton_subset_iff.2 hv⟩]
  · rw [ite_eq_right hv, ite_eq_right (fun h => hv (Finset.singleton_subset_iff.1 h.2))]

private theorem matchingProjOn_X_mul_mem (P : Finset (Fin m)) (H : Finset (Fin n))
    {v : Fin m × Fin n} (hv : v ∈ P ×ˢ H) (p : MvPolynomial (Fin m × Fin n) R) :
    matchingProjOn (R := R) P H (X v * p) = mulMatch v (matchingProjOn P H p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [X, monomial_mul_monomial, one_mul, matchingProjOn_monomial, matchingProjOn_monomial]
    have hsupp : (Finsupp.single v 1 + μ).support = insert v μ.support := by
      ext u
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert]
      by_cases huv : v = u
      · subst huv; simp
      · simp [huv, Ne.symm huv]
    rw [hsupp]
    by_cases hcond : IsMatching μ.support ∧ μ.support ⊆ P ×ˢ H
    · rw [ite_eq_left hcond, mulMatch_single]
      have hsub : insert v μ.support ⊆ P ×ˢ H := Finset.insert_subset_iff.2 ⟨hv, hcond.2⟩
      by_cases hm : IsMatching (insert v μ.support)
      · rw [ite_eq_left hm, ite_eq_left ⟨hm, hsub⟩]
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.1)]
    · rw [ite_eq_right hcond, map_zero, ite_eq_right]
      rintro ⟨hm, hsub⟩
      exact hcond ⟨hm.subset (Finset.subset_insert _ _), (Finset.subset_insert _ _).trans hsub⟩
  | add p q hp hq =>
    rw [mul_add, map_add, map_add, map_add, hp, hq]

private theorem matchingProjOn_X_mul_notMem (P : Finset (Fin m)) (H : Finset (Fin n))
    {v : Fin m × Fin n} (hv : v ∉ P ×ˢ H) (p : MvPolynomial (Fin m × Fin n) R) :
    matchingProjOn (R := R) P H (X v * p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [X, monomial_mul_monomial, one_mul, matchingProjOn_monomial, ite_eq_right]
    rintro ⟨_, hsub⟩
    apply hv
    apply hsub
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, add_zero]

private theorem matchingProjOn_boolAxiom (P : Finset (Fin m)) (H : Finset (Fin n))
    (v : Fin m × Fin n) : matchingProjOn (R := R) P H (boolAxiom v) = 0 := by
  rw [boolAxiom, pow_two, map_sub]
  by_cases hv : v ∈ P ×ˢ H
  · rw [matchingProjOn_X_mul_mem P H hv, matchingProjOn_X, ite_eq_left hv, mulMatch_single]
    have hm : IsMatching (insert v ({v} : Finset (Fin m × Fin n))) := by simp [IsMatching]
    rw [ite_eq_left hm, Finset.insert_eq_of_mem (Finset.mem_singleton_self v), sub_self]
  · rw [matchingProjOn_X_mul_notMem P H hv, matchingProjOn_X, ite_eq_right hv, sub_self]

private theorem matchingProjOn_X_mul_X_eq_zero_of_fst_eq (P : Finset (Fin m)) (H : Finset (Fin n))
    (i : Fin m) {j j' : Fin n} (hne : j ≠ j') :
    matchingProjOn (R := R) P H (X (i, j) * X (i, j')) = 0 := by
  by_cases hv : (i, j) ∈ P ×ˢ H
  · rw [matchingProjOn_X_mul_mem P H hv, matchingProjOn_X]
    split_ifs with hv'
    · rw [mulMatch_single, ite_eq_right]
      intro hm
      exact hne (hm.1 (i, j) (Finset.mem_insert_self _ _) (i, j')
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) rfl)
    · rw [map_zero]
  · exact matchingProjOn_X_mul_notMem P H hv _

private theorem matchingProjOn_X_mul_X_eq_zero_of_snd_eq (P : Finset (Fin m)) (H : Finset (Fin n))
    {i i' : Fin m} (hne : i ≠ i') (j : Fin n) :
    matchingProjOn (R := R) P H (X (i, j) * X (i', j)) = 0 := by
  by_cases hv : (i, j) ∈ P ×ˢ H
  · rw [matchingProjOn_X_mul_mem P H hv, matchingProjOn_X]
    split_ifs with hv'
    · rw [mulMatch_single, ite_eq_right]
      intro hm
      exact hne (hm.2 (i, j) (Finset.mem_insert_self _ _) (i', j)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) rfl)
    · rw [map_zero]
  · exact matchingProjOn_X_mul_notMem P H hv _

private theorem matchingProjOn_pigeonPoly (P : Finset (Fin m)) (H : Finset (Fin n))
    {i : Fin m} (hi : i ∈ P) :
    matchingProjOn (R := R) P H (1 - ∑ j ∈ H, X (i, j)) = pigeonVec H ∅ i := by
  rw [map_sub, matchingProjOn_one, map_sum, pigeonVec, matchRan_empty, Finset.sdiff_empty]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [matchingProjOn_X, ite_eq_left (Finset.mem_product.2 ⟨hi, hj⟩)]
  rfl

private theorem matchingProjOn_symRankPoly (P : Finset (Fin m)) (H : Finset (Fin n))
    {i i' : Fin m} (hi : i ∈ P) :
    matchingProjOn (R := R) P H
      ((∑ j ∈ H, X (i, j) * X (i', j)) - if i = i' then 1 else 0) =
      if i = i' then - pigeonVec H ∅ i else 0 := by
  by_cases heq : i = i'
  · subst heq
    rw [ite_eq_left rfl, ite_eq_left rfl, map_sub, matchingProjOn_one, map_sum, pigeonVec,
      matchRan_empty, Finset.sdiff_empty, neg_sub]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hv : (i, j) ∈ P ×ˢ H := Finset.mem_product.2 ⟨hi, hj⟩
    rw [matchingProjOn_X_mul_mem P H hv, matchingProjOn_X, ite_eq_left hv, mulMatch_single]
    have hm : IsMatching (insert (i, j) ({(i, j)} : Finset (Fin m × Fin n))) := by simp [IsMatching]
    rw [ite_eq_left hm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
    rfl
  · rw [ite_eq_right heq, ite_eq_right heq, sub_zero, map_sum]
    exact Finset.sum_eq_zero fun j _ => matchingProjOn_X_mul_X_eq_zero_of_snd_eq P H heq j

/-- **Matching-degree lower bound (general form)**: over any nontrivial commutative ring `R`,
whenever `2 * d ≤ H.card`, if every input polynomial in `F` with no matching monomial in `P ×ˢ H`
of size `> d` maps under `matchingProjOn P H` into `matchingIdeal R P H d`, then every PC
refutation of `0 :: F` must contain a line with a matching monomial in `P ×ˢ H` of size `> d`. -/
private theorem exists_gt_card_matching_of_isProof_on [Nontrivial R]
    {P : Finset (Fin m)} {H : Finset (Fin n)} {d : ℕ} (hdH : 2 * d ≤ H.card)
    {F ls : List (MvPolynomial (Fin m × Fin n) R)}
    (hF : ∀ f ∈ F, (∀ μ ∈ f.support, IsMatching μ.support ∧ μ.support ⊆ P ×ˢ H →
        μ.support.card ≤ d) → matchingProjOn P H f ∈ matchingIdeal R P H d)
    (hls : PC.IsProof (0 :: F) ls) (h1 : 1 ∈ ls) :
    ∃ p ∈ ls, ∃ μ ∈ p.support, IsMatching μ.support ∧ μ.support ⊆ P ×ˢ H ∧ d < μ.support.card := by
  by_contra! hle
  have hmem : ∀ p ∈ ls, matchingProjOn (R := R) P H p ∈ matchingIdeal R P H d := by
    have hinv : ∀ ms, PC.IsProof (0 :: F) ms →
        (∀ p ∈ ms, ∀ μ ∈ p.support, IsMatching μ.support ∧ μ.support ⊆ P ×ˢ H →
          μ.support.card ≤ d) →
        ∀ p ∈ ms, matchingProjOn (R := R) P H p ∈ matchingIdeal R P H d := by
      intro ms hms
      induction hms with
      | nil => intro _ _ hp; simp at hp
      | @mem ms p _ hp ih =>
        intro hbd q hq
        rcases List.mem_cons.1 hq with hqp | hqms
        · subst hqp
          rcases List.mem_cons.1 hp with rfl | hpF
          · rw [map_zero]; exact Submodule.zero_mem _
          · exact hF _ hpF (hbd _ List.mem_cons_self)
        · exact ih (fun r hr => hbd r (List.mem_cons_of_mem _ hr)) q hqms
      | @linear ms p q a b _ hp hq ih =>
        intro hbd r hr
        have hprev := ih fun s hs => hbd s (List.mem_cons_of_mem _ hs)
        rcases List.mem_cons.1 hr with rfl | hrms
        · rw [map_add, C_mul', C_mul', map_smul, map_smul]
          exact Submodule.add_mem _ (Submodule.smul_mem _ a (hprev p hp))
            (Submodule.smul_mem _ b (hprev q hq))
        · exact hprev r hrms
      | @mulVar ms p v _ hp ih =>
        intro hbd r hr
        have hprev := ih fun s hs => hbd s (List.mem_cons_of_mem _ hs)
        rcases List.mem_cons.1 hr with rfl | hrms
        · by_cases hv : v ∈ P ×ˢ H
          · rw [matchingProjOn_X_mul_mem P H hv]
            have hsupp : ∀ T ∈ (mulMatch v (matchingProjOn P H p)).support, T.card ≤ d := by
              intro T hT
              rw [← matchingProjOn_X_mul_mem P H hv] at hT
              have hsum : matchingProjOn (R := R) P H (X v * p) =
                  ∑ μ ∈ (X v * p).support,
                    matchingProjOn (R := R) P H (monomial μ ((X v * p).coeff μ)) := by
                conv_lhs => rw [MvPolynomial.as_sum (X v * p), map_sum]
              have hmemS : T ∈ (∑ μ ∈ (X v * p).support,
                  matchingProjOn (R := R) P H (monomial μ ((X v * p).coeff μ))).support := by
                rwa [← hsum]
              obtain ⟨μ, hμ, hμT⟩ := exists_mem_support_of_mem_support_sum hmemS
              rw [matchingProjOn_monomial] at hμT
              split_ifs at hμT with hcond
              · have hEq : T = μ.support :=
                  Finset.mem_singleton.1 (Finsupp.support_single_subset hμT)
                exact hEq ▸ hbd (X v * p) List.mem_cons_self μ hμ hcond
              · simp at hμT
            exact mulMatch_mem_matchingIdeal_of_support_le hdH (Finset.mem_product.1 hv).1
              (Finset.mem_product.1 hv).2 (hprev p hp) hsupp
          · rw [matchingProjOn_X_mul_notMem P H hv]
            exact Submodule.zero_mem _
        · exact hprev r hrms
    exact hinv ls hls fun p hp μ hμ h => hle p hp μ hμ h.1 h.2
  have h1mem := hmem 1 h1
  rw [matchingProjOn_one] at h1mem
  exact single_empty_notMem_matchingIdeal (by omega) h1mem

/-- Greedy matching restriction assignment: sets `(i₀, j₀) ↦ 1`, other variables in row `i₀` or
column `j₀` to `0`, and keeps remaining variables unchanged. -/
private noncomputable def restrictMatchAssign (i₀ : Fin m) (j₀ : Fin n) (v : Fin m × Fin n) :
    MvPolynomial (Fin m × Fin n) R :=
  if v = (i₀, j₀) then 1 else if v.1 = i₀ ∨ v.2 = j₀ then 0 else X v

/-- The algebra endomorphism restricting a polynomial by matching pigeon `i₀` to hole `j₀`. -/
private noncomputable def restrictMatch (i₀ : Fin m) (j₀ : Fin n) :
    MvPolynomial (Fin m × Fin n) R →ₐ[R] MvPolynomial (Fin m × Fin n) R :=
  aeval (restrictMatchAssign i₀ j₀)

private theorem restrictMatch_X_self (i₀ : Fin m) (j₀ : Fin n) :
    restrictMatch (R := R) i₀ j₀ (X (i₀, j₀)) = 1 := by
  simp [restrictMatch, restrictMatchAssign]

private theorem restrictMatch_X_row (i₀ : Fin m) {j j₀ : Fin n} (hne : j ≠ j₀) :
    restrictMatch (R := R) i₀ j₀ (X (i₀, j)) = 0 := by
  have hpne : (i₀, j) ≠ (i₀, j₀) := fun e => hne (Prod.mk.inj e).2
  simp [restrictMatch, restrictMatchAssign, hpne]

private theorem restrictMatch_X_col {i i₀ : Fin m} (hne : i ≠ i₀) (j₀ : Fin n) :
    restrictMatch (R := R) i₀ j₀ (X (i, j₀)) = 0 := by
  have hpne : (i, j₀) ≠ (i₀, j₀) := fun e => hne (Prod.mk.inj e).1
  simp [restrictMatch, restrictMatchAssign, hpne]

private theorem restrictMatch_X_free {i i₀ : Fin m} {j j₀ : Fin n} (hi : i ≠ i₀) (hj : j ≠ j₀) :
    restrictMatch (R := R) i₀ j₀ (X (i, j)) = X (i, j) := by
  have hpne : (i, j) ≠ (i₀, j₀) := fun e => hi (Prod.mk.inj e).1
  simp [restrictMatch, restrictMatchAssign, hpne, hi, hj]

private theorem restrictMatch_boolAxiom (i₀ : Fin m) (j₀ : Fin n) (v : Fin m × Fin n) :
    restrictMatch (R := R) i₀ j₀ (boolAxiom v) =
      if v.1 = i₀ ∨ v.2 = j₀ then 0 else boolAxiom v := by
  obtain ⟨i, j⟩ := v
  by_cases hi : i = i₀ <;> by_cases hj : j = j₀
  · subst hi; subst hj; simp [boolAxiom, restrictMatch_X_self]
  · subst hi; simp [boolAxiom, restrictMatch_X_row i hj]
  · subst hj; simp [boolAxiom, restrictMatch_X_col hi j]
  · simp [boolAxiom, restrictMatch_X_free hi hj, hi, hj]

private theorem restrictMatch_monomial (i₀ : Fin m) (j₀ : Fin n) (μ : (Fin m × Fin n) →₀ ℕ)
    (a : R) :
    restrictMatch (R := R) i₀ j₀ (monomial μ a) =
      if ∃ v ∈ μ.support, v ≠ (i₀, j₀) ∧ (v.1 = i₀ ∨ v.2 = j₀) then 0
      else monomial (μ.erase (i₀, j₀)) a := by
  classical
  rw [restrictMatch, aeval_monomial, algebraMap_eq]
  by_cases hkill : ∃ v ∈ μ.support, v ≠ (i₀, j₀) ∧ (v.1 = i₀ ∨ v.2 = j₀)
  · rw [ite_eq_left hkill]
    obtain ⟨v, hv, hne, hrc⟩ := hkill
    have hzero : (μ.prod fun w e => restrictMatchAssign (R := R) i₀ j₀ w ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hv ?_
      have hne0 : μ v ≠ 0 := Finsupp.mem_support_iff.1 hv
      simp [restrictMatchAssign, hne, hrc, zero_pow hne0]
    rw [hzero, mul_zero]
  · rw [ite_eq_right hkill]
    push Not at hkill
    have hprod : (μ.prod fun w e => restrictMatchAssign (R := R) i₀ j₀ w ^ e) =
        (μ.erase (i₀, j₀)).prod fun w e => (X w : MvPolynomial (Fin m × Fin n) R) ^ e := by
      rw [Finsupp.prod, Finsupp.prod]
      have hsub : (μ.erase (i₀, j₀)).support ⊆ μ.support := by
        intro w hw
        rw [Finsupp.mem_support_iff, Finsupp.erase_apply] at hw
        split_ifs at hw with hEq
        · exact absurd rfl hw
        · exact Finsupp.mem_support_iff.2 hw
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun w hw => ?_
        have hwne : w ≠ (i₀, j₀) := by
          intro hEq
          rw [Finsupp.mem_support_iff, hEq, Finsupp.erase_same] at hw
          exact hw rfl
        have hwfree := hkill w (hsub hw) hwne
        simp [restrictMatchAssign, hwne, hwfree.1, hwfree.2, Finsupp.erase_ne hwne]
      · intro w hw hnot
        have hweq : w = (i₀, j₀) := by
          by_contra hne
          apply hnot
          rw [Finsupp.mem_support_iff, Finsupp.erase_ne hne]
          exact Finsupp.mem_support_iff.1 hw
        subst hweq
        simp [restrictMatchAssign]
    rw [hprod, ← monomial_eq]

private theorem exists_mem_support_of_mem_support_restrictMatch (i₀ : Fin m) (j₀ : Fin n)
    {p : MvPolynomial (Fin m × Fin n) R} {μ' : (Fin m × Fin n) →₀ ℕ}
    (hμ' : μ' ∈ (restrictMatch i₀ j₀ p).support) :
    ∃ μ ∈ p.support,
      (∀ v ∈ μ.support, v ≠ (i₀, j₀) → v.1 ≠ i₀ ∧ v.2 ≠ j₀) ∧ μ' = μ.erase (i₀, j₀) := by
  classical
  have hmem : μ' ∈ (∑ μ ∈ p.support, restrictMatch i₀ j₀ (monomial μ (p.coeff μ))).support := by
    rw [← map_sum, ← p.as_sum]; exact hμ'
  obtain ⟨μ, hμ, hμ''⟩ := exists_mem_support_mv_sum hmem
  rw [restrictMatch_monomial] at hμ''
  split_ifs at hμ'' with hkill
  · simp at hμ''
  · push Not at hkill
    exact ⟨μ, hμ, hkill, Finset.mem_singleton.1 (support_monomial_subset hμ'')⟩

private theorem isProof_map_restrictMatch (i₀ : Fin m) (j₀ : Fin n)
    {F G ls : List (MvPolynomial (Fin m × Fin n) R)}
    (hFG : ∀ f ∈ F, restrictMatch i₀ j₀ f ∈ (0 :: G))
    (h : PC.IsProof (0 :: F) ls) :
    PC.IsProof (0 :: G) (ls.map (restrictMatch i₀ j₀)) := by
  induction h with
  | nil => exact .nil
  | @mem ls p _ hp ih =>
    refine ih.mem ?_
    rcases List.mem_cons.1 hp with rfl | hpF
    · simp
    · exact hFG p hpF
  | @linear ls p q a b _ hp hq ih =>
    have heq : restrictMatch i₀ j₀ (C a * p + C b * q) =
        C a * restrictMatch i₀ j₀ p + C b * restrictMatch i₀ j₀ q := by
      simp [restrictMatch, map_add, map_mul]
    rw [List.map_cons, heq]
    exact ih.linear a b (List.mem_map.2 ⟨p, hp, rfl⟩) (List.mem_map.2 ⟨q, hq, rfl⟩)
  | @mulVar ls p v _ hp ih =>
    rw [List.map_cons, map_mul]
    obtain ⟨i, j⟩ := v
    by_cases hi : i = i₀ <;> by_cases hj : j = j₀
    · subst hi; subst hj
      rw [restrictMatch_X_self, one_mul]
      have heq : restrictMatch i j p = C (1 : R) * restrictMatch i j p +
          C (0 : R) * restrictMatch i j p := by simp
      exact heq ▸ ih.linear 1 0 (List.mem_map.2 ⟨p, hp, rfl⟩) (List.mem_map.2 ⟨p, hp, rfl⟩)
    · subst hi
      rw [restrictMatch_X_row i hj, zero_mul]
      exact ih.mem List.mem_cons_self
    · subst hj
      rw [restrictMatch_X_col hi j, zero_mul]
      exact ih.mem List.mem_cons_self
    · rw [restrictMatch_X_free hi hj]
      exact ih.mulVar (i, j) (List.mem_map.2 ⟨p, hp, rfl⟩)

/-- Distinct partial matchings in `P ×ˢ H` of cardinality `> d` occurring as supports of monomials
in a proof `ls`. -/
private noncomputable def allMonomialSupports (ls : List (MvPolynomial (Fin m × Fin n) R)) :
    Finset (Finset (Fin m × Fin n)) :=
  ls.foldr (fun (p : MvPolynomial (Fin m × Fin n) R) (acc : Finset (Finset (Fin m × Fin n))) =>
    p.support.image Finsupp.support ∪ acc) ∅

private noncomputable def highMatchings (P : Finset (Fin m)) (H : Finset (Fin n)) (d : ℕ)
    (ls : List (MvPolynomial (Fin m × Fin n) R)) : Finset (Finset (Fin m × Fin n)) :=
  (allMonomialSupports ls).filter fun S => IsMatching S ∧ S ⊆ P ×ˢ H ∧ d < S.card

private theorem mem_allMonomialSupports {ls : List (MvPolynomial (Fin m × Fin n) R)}
    {S : Finset (Fin m × Fin n)} :
    S ∈ allMonomialSupports ls ↔ ∃ p ∈ ls, ∃ μ ∈ p.support, μ.support = S := by
  induction ls with
  | nil => simp [allMonomialSupports]
  | cons p ls ih =>
    simp only [allMonomialSupports, List.foldr_cons, Finset.mem_union, Finset.mem_image,
      List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro (⟨μ, hμ, rfl⟩ | ⟨q, hq, μ, hμ, rfl⟩)
      · exact ⟨p, Or.inl rfl, μ, hμ, rfl⟩
      · exact ⟨q, Or.inr hq, μ, hμ, rfl⟩
    · rintro ⟨q, rfl | hq, μ, hμ, rfl⟩
      · exact Or.inl ⟨μ, hμ, rfl⟩
      · exact Or.inr ⟨q, hq, μ, hμ, rfl⟩

private theorem mem_highMatchings {P : Finset (Fin m)} {H : Finset (Fin n)} {d : ℕ}
    {ls : List (MvPolynomial (Fin m × Fin n) R)} {S : Finset (Fin m × Fin n)} :
    S ∈ highMatchings P H d ls ↔
      (∃ p ∈ ls, ∃ μ ∈ p.support, μ.support = S) ∧ IsMatching S ∧ S ⊆ P ×ˢ H ∧ d < S.card := by
  simp only [highMatchings, Finset.mem_filter, mem_allMonomialSupports]

private theorem card_highMatchings_le_size (P : Finset (Fin m)) (H : Finset (Fin n)) (d : ℕ)
    (ls : List (MvPolynomial (Fin m × Fin n) R)) :
    (highMatchings P H d ls).card ≤ PC.size ls := by
  have h1 : (highMatchings P H d ls).card ≤ (allMonomialSupports ls).card :=
    Finset.card_filter_le _ _
  refine h1.trans ?_
  clear h1
  induction ls with
  | nil => simp [allMonomialSupports]
  | cons p ls ih =>
    simp only [allMonomialSupports, List.foldr_cons, PC.size_cons] at ih ⊢
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ih)

private theorem highMatchings_restrictMatch_subset (P : Finset (Fin m)) (H : Finset (Fin n))
    (d : ℕ) {i₀ : Fin m} {j₀ : Fin n} (hi₀ : i₀ ∈ P) (hj₀ : j₀ ∈ H)
    (ls : List (MvPolynomial (Fin m × Fin n) R)) :
    highMatchings (P.erase i₀) (H.erase j₀) d (ls.map (restrictMatch i₀ j₀)) ⊆
      ((highMatchings P H d ls).filter fun S => ¬ (j₀ ∈ matchRan S ∧ (i₀, j₀) ∉ S)).image
        fun S => S.erase (i₀, j₀) := by
  intro S hS
  obtain ⟨⟨q, hq, μ', hμ', rfl⟩, hSm, hSsub, hScard⟩ := mem_highMatchings.1 hS
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  obtain ⟨μ, hμ, hfree, rfl⟩ := exists_mem_support_of_mem_support_restrictMatch i₀ j₀ hμ'
  have hsupp_er : (μ.erase (i₀, j₀)).support = μ.support.erase (i₀, j₀) := by
    ext v
    simp only [Finsupp.mem_support_iff, Finset.mem_erase]
    by_cases hv : v = (i₀, j₀)
    · subst hv; simp
    · simp [Finsupp.erase_ne hv, hv]
  have hμ_match : IsMatching μ.support := by
    rw [hsupp_er] at hSm
    by_cases hmem0 : (i₀, j₀) ∈ μ.support
    · have h1 : i₀ ∉ matchDom (μ.support.erase (i₀, j₀)) := by
        intro h
        obtain ⟨j, hj⟩ := mem_matchDom.1 h
        have hne := Finset.ne_of_mem_erase hj
        exact (hfree (i₀, j) (Finset.mem_of_mem_erase hj) hne).1 rfl
      have h2 : j₀ ∉ matchRan (μ.support.erase (i₀, j₀)) := by
        intro h
        obtain ⟨i, hi⟩ := mem_matchRan.1 h
        have hne := Finset.ne_of_mem_erase hi
        exact (hfree (i, j₀) (Finset.mem_of_mem_erase hi) hne).2 rfl
      have hins := hSm.insert_of_notMem h1 h2
      rwa [Finset.insert_erase hmem0] at hins
    · rwa [Finset.erase_eq_of_notMem hmem0] at hSm
  have hμ_sub : μ.support ⊆ P ×ˢ H := by
    intro v hv
    by_cases hveq : v = (i₀, j₀)
    · subst hveq
      exact Finset.mem_product.2 ⟨hi₀, hj₀⟩
    · exact Finset.product_subset_product (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        (hSsub (hsupp_er ▸ Finset.mem_erase.2 ⟨hveq, hv⟩))
  have hμ_card : d < μ.support.card := by
    rw [hsupp_er] at hScard
    exact lt_of_lt_of_le hScard (Finset.card_erase_le)
  have hnotkill : ¬ (j₀ ∈ matchRan μ.support ∧ (i₀, j₀) ∉ μ.support) := by
    rintro ⟨hj0, hnot⟩
    obtain ⟨i, hi⟩ := mem_matchRan.1 hj0
    have hne : (i, j₀) ≠ (i₀, j₀) := fun e => hnot (e ▸ hi)
    exact (hfree (i, j₀) hi hne).2 rfl
  exact Finset.mem_image.2 ⟨μ.support,
    Finset.mem_filter.2 ⟨mem_highMatchings.2 ⟨⟨p, hp, μ, hμ, rfl⟩, hμ_match, hμ_sub, hμ_card⟩,
      hnotkill⟩, hsupp_er.symm⟩

/-- Double-counting step for greedy matching restriction: when `2 ≤ P.card`, `1 ≤ H.card`, and
`H.card ≤ 4 * (d + 1)`, there is a matching edge `(i₀, j₀) ∈ P ×ˢ H` whose restriction shrinks
`highMatchings` by a factor of at most `7 / 8`. -/
private theorem exists_restrictMatch_card_highMatchings_le {P : Finset (Fin m)} {H : Finset (Fin n)}
    {d : ℕ} (hP : 2 ≤ P.card) (hH : 1 ≤ H.card) (hHd : H.card ≤ 4 * (d + 1))
    (ls : List (MvPolynomial (Fin m × Fin n) R)) :
    ∃ i₀ ∈ P, ∃ j₀ ∈ H,
      8 * (highMatchings (P.erase i₀) (H.erase j₀) d (ls.map (restrictMatch i₀ j₀))).card ≤
        7 * (highMatchings P H d ls).card := by
  let M := highMatchings P H d ls
  let kill (p : Fin m × Fin n) (S : Finset (Fin m × Fin n)) : Prop :=
    p.2 ∈ matchRan S ∧ p ∉ S
  have hdouble :
      ∑ p ∈ P ×ˢ H, (M.filter (kill p)).card =
      ∑ S ∈ M, ((P ×ˢ H).filter fun p => kill p S).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hkill_lb : ∀ S ∈ M, (d + 1) * (P.card - 1) ≤ ((P ×ˢ H).filter fun p => kill p S).card := by
    intro S hS
    obtain ⟨_, hSm, hSsub, hScard⟩ := mem_highMatchings.1 hS
    have hran : matchRan S ⊆ H := by
      intro j hj
      obtain ⟨i, hi⟩ := mem_matchRan.1 hj
      exact (Finset.mem_product.1 (hSsub hi)).2
    have hSsub' : S ⊆ P ×ˢ matchRan S := fun ⟨i, j⟩ hij =>
      Finset.mem_product.2 ⟨(Finset.mem_product.1 (hSsub hij)).1, mem_matchRan.2 ⟨i, hij⟩⟩
    have hfilt : (P ×ˢ H).filter (fun p => kill p S) = (P ×ˢ matchRan S) \ S := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, kill]
      exact ⟨fun ⟨⟨hi, _⟩, hjr, hn⟩ => ⟨⟨hi, hjr⟩, hn⟩,
        fun ⟨⟨hi, hjr⟩, hn⟩ => ⟨⟨hi, hran hjr⟩, hjr, hn⟩⟩
    rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.2 hSsub', Finset.card_product,
      hSm.card_matchRan]
    have heq : P.card * S.card - S.card = S.card * (P.card - 1) := by
      cases hPc : P.card with
      | zero => omega
      | succ k => simp [Nat.succ_mul, Nat.mul_comm]
    rw [heq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsum_lb : M.card * ((d + 1) * (P.card - 1)) ≤
      ∑ p ∈ P ×ˢ H, (M.filter (kill p)).card := by
    rw [hdouble]
    calc M.card * ((d + 1) * (P.card - 1))
        = ∑ _S ∈ M, (d + 1) * (P.card - 1) := by simp
      _ ≤ ∑ S ∈ M, ((P ×ˢ H).filter fun p => kill p S).card := Finset.sum_le_sum hkill_lb
  have hnePH : (P ×ˢ H).Nonempty :=
    Finset.Nonempty.product (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by omega))
  have hex : ∃ p ∈ P ×ˢ H,
      M.card * ((d + 1) * (P.card - 1)) ≤ (P ×ˢ H).card * (M.filter (kill p)).card := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hnePH hlt
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum_lt
    have hmul := Nat.mul_le_mul_left (P ×ˢ H).card hsum_lb
    omega
  obtain ⟨⟨i₀, j₀⟩, hp, hgood⟩ := hex
  obtain ⟨hi₀, hj₀⟩ := Finset.mem_product.1 hp
  refine ⟨i₀, hi₀, j₀, hj₀, ?_⟩
  have hsub := highMatchings_restrictMatch_subset P H d hi₀ hj₀ ls
  have hsurv_le :
      (highMatchings (P.erase i₀) (H.erase j₀) d (ls.map (restrictMatch i₀ j₀))).card ≤
        (M.filter fun S => ¬ kill (i₀, j₀) S).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hpart : (M.filter (kill (i₀, j₀))).card + (M.filter fun S => ¬ kill (i₀, j₀) S).card =
      M.card := Finset.card_filter_add_card_filter_not _
  have hPH_pos : 0 < P.card * H.card := Nat.mul_pos (by omega) (by omega)
  have hPH_le : P.card * H.card ≤ 8 * ((d + 1) * (P.card - 1)) := by
    have h1 : P.card ≤ 2 * (P.card - 1) := by omega
    have h2 := Nat.mul_le_mul h1 hHd
    linarith
  have hgood' : M.card * ((d + 1) * (P.card - 1)) ≤
      (P.card * H.card) * (M.filter (kill (i₀, j₀))).card := by
    simpa [Finset.card_product] using hgood
  have h8 : (P.card * H.card) * (8 * (M.filter fun S => ¬ kill (i₀, j₀) S).card) ≤
      (P.card * H.card) * (7 * M.card) := by
    have hmul8 : 8 * (M.card * ((d + 1) * (P.card - 1))) ≤
        8 * ((P.card * H.card) * (M.filter (kill (i₀, j₀))).card) :=
      Nat.mul_le_mul_left 8 hgood'
    have hM : M.card * (P.card * H.card) ≤ 8 * (M.card * ((d + 1) * (P.card - 1))) := by
      calc M.card * (P.card * H.card)
          ≤ M.card * (8 * ((d + 1) * (P.card - 1))) := Nat.mul_le_mul_left M.card hPH_le
        _ = 8 * (M.card * ((d + 1) * (P.card - 1))) := by ring
    have hcomb : M.card * (P.card * H.card) ≤
        8 * ((P.card * H.card) * (M.filter (kill (i₀, j₀))).card) := hM.trans hmul8
    have hpart_mul :
        (P.card * H.card) * (8 * (M.filter (kill (i₀, j₀))).card) +
        (P.card * H.card) * (8 * (M.filter fun S => ¬ kill (i₀, j₀) S).card) =
        (P.card * H.card) * (8 * M.card) := by
      calc _ = (P.card * H.card) * (8 * ((M.filter (kill (i₀, j₀))).card +
                  (M.filter fun S => ¬ kill (i₀, j₀) S).card)) := by ring
        _ = (P.card * H.card) * (8 * M.card) := by rw [hpart]
    have hcomb' : M.card * (P.card * H.card) ≤
        (P.card * H.card) * (8 * (M.filter (kill (i₀, j₀))).card) := by linarith
    have h8eq : (P.card * H.card) * (8 * M.card) =
        M.card * (P.card * H.card) + (P.card * H.card) * (7 * M.card) := by ring
    omega
  have h7 := Nat.le_of_mul_le_mul_left h8 hPH_pos
  exact (Nat.mul_le_mul_left 8 hsurv_le).trans h7

/-- Iterated greedy matching restriction over `t` steps: starting from a PC refutation on `(P, H)`
with `H.card < P.card`, `2 * d ≤ H.card - t`, `H.card ≤ 4 * (d + 1)`, and `t + 1 ≤ H.card`, the
number of high-degree matching monomials satisfies `8 ^ t ≤ 7 ^ t * #(highMatchings P H d ls)`. -/
private theorem pow_le_mul_card_highMatchings [Nontrivial R]
    (FOn : Finset (Fin m) → Finset (Fin n) → List (MvPolynomial (Fin m × Fin n) R))
    (hres : ∀ P H, ∀ i₀ ∈ P, ∀ j₀ ∈ H, ∀ f ∈ FOn P H,
      restrictMatch (R := R) i₀ j₀ f ∈ 0 :: FOn (P.erase i₀) (H.erase j₀))
    (hax : ∀ P H d, 1 ≤ H.card → 2 * d ≤ H.card →
      ∀ f ∈ FOn P H,
        (∀ μ ∈ f.support, IsMatching μ.support ∧ μ.support ⊆ P ×ˢ H → μ.support.card ≤ d) →
        matchingProjOn (R := R) P H f ∈ matchingIdeal R P H d) :
    ∀ (t : ℕ) (P : Finset (Fin m)) (H : Finset (Fin n)) (d : ℕ)
      (ls : List (MvPolynomial (Fin m × Fin n) R)),
      H.card < P.card → t + 1 ≤ H.card → 2 * d ≤ H.card - t → H.card ≤ 4 * (d + 1) →
      PC.IsProof (0 :: FOn P H) ls → 1 ∈ ls →
      8 ^ t ≤ 7 ^ t * (highMatchings P H d ls).card := by
  intro t
  induction t with
  | zero =>
    intro P H d ls _ hH1 hdH _ hls h1
    obtain ⟨p, hp, μ, hμ, hmatch, hsub, hcard⟩ :=
      exists_gt_card_matching_of_isProof_on (by omega) (hax P H d (by omega) (by omega)) hls h1
    have hmem : μ.support ∈ highMatchings P H d ls :=
      mem_highMatchings.2 ⟨⟨p, hp, μ, hμ, rfl⟩, hmatch, hsub, hcard⟩
    have hpos : 0 < (highMatchings P H d ls).card := Finset.card_pos.2 ⟨μ.support, hmem⟩
    simp only [pow_zero, one_mul]
    omega
  | succ t ih =>
    intro P H d ls hlt hHcard hdH hHd hls h1
    obtain ⟨i₀, hi₀, j₀, hj₀, hstep⟩ :=
      exists_restrictMatch_card_highMatchings_le (P := P) (H := H) (by omega) (by omega) hHd ls
    have hP' : (P.erase i₀).card = P.card - 1 := Finset.card_erase_of_mem hi₀
    have hH' : (H.erase j₀).card = H.card - 1 := Finset.card_erase_of_mem hj₀
    have hls' : PC.IsProof (0 :: FOn (P.erase i₀) (H.erase j₀)) (ls.map (restrictMatch i₀ j₀)) :=
      isProof_map_restrictMatch i₀ j₀ (hres P H i₀ hi₀ j₀ hj₀) hls
    have h1' : (1 : MvPolynomial (Fin m × Fin n) R) ∈ ls.map (restrictMatch i₀ j₀) :=
      List.mem_map.2 ⟨1, h1, map_one _⟩
    have hrec := ih (P.erase i₀) (H.erase j₀) d (ls.map (restrictMatch i₀ j₀))
      (by omega) (by omega) (by omega) (by omega) hls' h1'
    calc 8 ^ (t + 1) = 8 * 8 ^ t := by ring
      _ ≤ 8 * (7 ^ t *
          (highMatchings (P.erase i₀) (H.erase j₀) d (ls.map (restrictMatch i₀ j₀))).card) :=
            Nat.mul_le_mul_left 8 hrec
      _ = 7 ^ t *
          (8 * (highMatchings (P.erase i₀) (H.erase j₀) d (ls.map (restrictMatch i₀ j₀))).card) :=
            by ring
      _ ≤ 7 ^ t * (7 * (highMatchings P H d ls).card) := Nat.mul_le_mul_left _ hstep
      _ = 7 ^ (t + 1) * (highMatchings P H d ls).card := by ring

/-- Master exponential PC monomial-size lower bound via iterated greedy matching restriction:
for any restriction-closed family `FOn` satisfying the matching-ideal axiom condition, every PC
refutation of `0 :: FOn Finset.univ Finset.univ` with `n < m` has monomial size at least
`2 ^ (n / 12)`. -/
private theorem two_pow_le_of_pc_refutableInSize_on [Nontrivial R]
    (FOn : Finset (Fin m) → Finset (Fin n) → List (MvPolynomial (Fin m × Fin n) R))
    (hres : ∀ P H, ∀ i₀ ∈ P, ∀ j₀ ∈ H, ∀ f ∈ FOn P H,
      restrictMatch (R := R) i₀ j₀ f ∈ 0 :: FOn (P.erase i₀) (H.erase j₀))
    (hax : ∀ P H d, 1 ≤ H.card → 2 * d ≤ H.card →
      ∀ f ∈ FOn P H,
        (∀ μ ∈ f.support, IsMatching μ.support ∧ μ.support ⊆ P ×ˢ H → μ.support.card ≤ d) →
        matchingProjOn (R := R) P H f ∈ matchingIdeal R P H d)
    {s : ℕ} (hnm : n < m)
    (h : PC.RefutableInSize (0 :: FOn Finset.univ Finset.univ) s) :
    2 ^ (n / 12) ≤ s := by
  obtain ⟨ls, hls, h1, hsize⟩ := h
  by_cases hn2 : n < 2
  · have hq0 : n / 12 = 0 := by omega
    rw [hq0, pow_zero]
    have h1size : 1 ≤ PC.size ls := by
      have hcard : (1 : MvPolynomial (Fin m × Fin n) R).support.card = 1 := by
        rw [support_one, Finset.card_singleton]
      have hle : (1 : MvPolynomial (Fin m × Fin n) R).support.card ≤ PC.size ls := by
        clear hls hsize hnm hn2 hq0
        induction ls with
        | nil => simp at h1
        | cons p ps ih =>
          rw [PC.size_cons]
          rcases List.mem_cons.1 h1 with rfl | hmem
          · omega
          · exact (ih hmem).trans (Nat.le_add_left _ _)
      omega
    exact h1size.trans hsize
  · have hpow := pow_le_mul_card_highMatchings FOn hres hax (n / 2) Finset.univ Finset.univ
      (n / 4) ls (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) hls h1
    have hMle : (highMatchings Finset.univ Finset.univ (n / 4) ls).card ≤ s :=
      (card_highMatchings_le_size _ _ _ _).trans hsize
    have h87 : 8 ^ (n / 2) ≤ 7 ^ (n / 2) * s := hpow.trans (Nat.mul_le_mul_left _ hMle)
    set q := n / 12
    have h6q : 6 * q ≤ n / 2 := by omega
    have h276 : 2 * 7 ^ 6 ≤ 8 ^ 6 := by decide
    have hmulq : 2 ^ q * 7 ^ (6 * q) ≤ 8 ^ (6 * q) := by
      calc 2 ^ q * 7 ^ (6 * q)
          = 2 ^ q * (7 ^ 6) ^ q := by rw [pow_mul]
        _ = (2 * 7 ^ 6) ^ q := by rw [mul_pow]
        _ ≤ (8 ^ 6) ^ q := Nat.pow_le_pow_left h276 q
        _ = 8 ^ (6 * q) := by rw [← pow_mul]
    have hrem : 7 ^ (n / 2 - 6 * q) ≤ 8 ^ (n / 2 - 6 * q) := Nat.pow_le_pow_left (by omega) _
    have hcomb : 7 ^ (n / 2) * 2 ^ q ≤ 7 ^ (n / 2) * s := by
      calc 7 ^ (n / 2) * 2 ^ q
          = (2 ^ q * 7 ^ (6 * q)) * 7 ^ (n / 2 - 6 * q) := by
              rw [show 7 ^ (n / 2) = 7 ^ (6 * q) * 7 ^ (n / 2 - 6 * q) by
                rw [← pow_add, Nat.add_sub_of_le h6q]]; ring
        _ ≤ 8 ^ (6 * q) * 8 ^ (n / 2 - 6 * q) := Nat.mul_le_mul hmulq hrem
        _ = 8 ^ (n / 2) := by rw [← pow_add, Nat.add_sub_of_le h6q]
        _ ≤ 7 ^ (n / 2) * s := h87
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pos_of_ne_zero (by positivity))

/-! ### Exponential PC monomial-size lower bound for weak functional pigeonhole -/

/-- The restricted `algFPHP` system on active pigeons `P` and active holes `H`. -/
private noncomputable def algFPHPOn (P : Finset (Fin m)) (H : Finset (Fin n))
    (R : Type*) [CommRing R] : List (MvPolynomial (Fin m × Fin n) R) :=
  (P.toList.map fun i => (1 : MvPolynomial (Fin m × Fin n) R) - ∑ j ∈ H, X (i, j)) ++
  ((P ×ˢ H).toList.flatMap fun v => (H.toList.filter (v.2 ≠ ·)).map fun j' => X v * X (v.1, j')) ++
  ((P ×ˢ H).toList.flatMap fun v => (P.toList.filter (v.1 ≠ ·)).map fun i' => X v * X (i', v.2)) ++
  (P ×ˢ H).toList.map boolAxiom

private theorem mem_algFPHPOn {P : Finset (Fin m)} {H : Finset (Fin n)}
    {f : MvPolynomial (Fin m × Fin n) R} :
    f ∈ algFPHPOn P H R ↔
      (∃ i ∈ P, f = 1 - ∑ j ∈ H, X (i, j)) ∨
      (∃ i ∈ P, ∃ j ∈ H, ∃ j' ∈ H, j ≠ j' ∧ f = X (i, j) * X (i, j')) ∨
      (∃ i ∈ P, ∃ i' ∈ P, ∃ j ∈ H, i ≠ i' ∧ f = X (i, j) * X (i', j)) ∨
      (∃ v ∈ P ×ˢ H, f = boolAxiom v) := by
  simp only [algFPHPOn, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    Finset.mem_toList, decide_eq_true_eq, Finset.mem_product]
  constructor
  · rintro (((⟨i, hi, rfl⟩ | ⟨⟨i, j⟩, ⟨hi, hj⟩, j', ⟨hj', hne⟩, rfl⟩) |
        ⟨⟨i, j⟩, ⟨hi, hj⟩, i', ⟨hi', hne⟩, rfl⟩) | ⟨v, hv, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, j, hj, j', hj', hne, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, i', hi', j, hj, hne, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩))
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, j', hj', hne, rfl⟩ |
        ⟨i, hi, i', hi', j, hj, hne, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(i, j), ⟨hi, hj⟩, j', ⟨hj', hne⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨(i, j), ⟨hi, hj⟩, i', ⟨hi', hne⟩, rfl⟩)
    · exact Or.inr ⟨v, hv, rfl⟩

private theorem restrictMatch_mem_algFPHPOn {P : Finset (Fin m)} {H : Finset (Fin n)}
    {i₀ : Fin m} {j₀ : Fin n} (hi₀ : i₀ ∈ P) (hj₀ : j₀ ∈ H)
    {f : MvPolynomial (Fin m × Fin n) R} (hf : f ∈ algFPHPOn P H R) :
    restrictMatch i₀ j₀ f ∈ 0 :: algFPHPOn (P.erase i₀) (H.erase j₀) R := by
  rcases mem_algFPHPOn.1 hf with ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, j', hj', hne, rfl⟩ |
      ⟨i, hi, i', hi', j, hj, hne, rfl⟩ | ⟨v, hv, rfl⟩
  · rw [map_sub, map_one, map_sum, ← Finset.add_sum_erase _ _ hj₀]
    by_cases hii₀ : i = i₀
    · subst hii₀
      rw [restrictMatch_X_self]
      have h0 : ∑ j ∈ H.erase j₀, restrictMatch (R := R) i j₀ (X (i, j)) = 0 :=
        Finset.sum_eq_zero fun j hj => restrictMatch_X_row i (Finset.ne_of_mem_erase hj)
      rw [h0, add_zero, sub_self]
      exact List.mem_cons_self
    · rw [restrictMatch_X_col hii₀ j₀, zero_add]
      have hsum : ∑ j ∈ H.erase j₀, restrictMatch (R := R) i₀ j₀ (X (i, j)) =
          ∑ j ∈ H.erase j₀, X (i, j) :=
        Finset.sum_congr rfl fun j hj =>
          restrictMatch_X_free hii₀ (Finset.ne_of_mem_erase hj)
      rw [hsum]
      exact List.mem_cons_of_mem _ (mem_algFPHPOn.2
        (Or.inl ⟨i, Finset.mem_erase.2 ⟨hii₀, hi⟩, rfl⟩))
  · rw [map_mul]
    by_cases hii₀ : i = i₀
    · subst hii₀
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        rw [restrictMatch_X_row i hne.symm, mul_zero]; exact List.mem_cons_self
      · rw [restrictMatch_X_row i hjj₀, zero_mul]; exact List.mem_cons_self
    · by_cases hjj₀ : j = j₀
      · subst hjj₀
        rw [restrictMatch_X_col hii₀ j, zero_mul]; exact List.mem_cons_self
      · by_cases hj'j₀ : j' = j₀
        · subst hj'j₀
          rw [restrictMatch_X_col hii₀ j', mul_zero]; exact List.mem_cons_self
        · rw [restrictMatch_X_free hii₀ hjj₀, restrictMatch_X_free hii₀ hj'j₀]
          exact List.mem_cons_of_mem _ (mem_algFPHPOn.2 (Or.inr (Or.inl
            ⟨i, Finset.mem_erase.2 ⟨hii₀, hi⟩, j, Finset.mem_erase.2 ⟨hjj₀, hj⟩,
              j', Finset.mem_erase.2 ⟨hj'j₀, hj'⟩, hne, rfl⟩)))
  · rw [map_mul]
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      by_cases hii₀ : i = i₀
      · subst hii₀
        rw [restrictMatch_X_col hne.symm j, mul_zero]; exact List.mem_cons_self
      · rw [restrictMatch_X_col hii₀ j, zero_mul]; exact List.mem_cons_self
    · by_cases hii₀ : i = i₀
      · subst hii₀
        rw [restrictMatch_X_row i hjj₀, zero_mul]; exact List.mem_cons_self
      · by_cases hi'i₀ : i' = i₀
        · subst hi'i₀
          rw [restrictMatch_X_row i' hjj₀, mul_zero]; exact List.mem_cons_self
        · rw [restrictMatch_X_free hii₀ hjj₀, restrictMatch_X_free hi'i₀ hjj₀]
          exact List.mem_cons_of_mem _ (mem_algFPHPOn.2 (Or.inr (Or.inr (Or.inl
            ⟨i, Finset.mem_erase.2 ⟨hii₀, hi⟩, i', Finset.mem_erase.2 ⟨hi'i₀, hi'⟩,
              j, Finset.mem_erase.2 ⟨hjj₀, hj⟩, hne, rfl⟩))))
  · rw [restrictMatch_boolAxiom]
    split_ifs with hrc
    · exact List.mem_cons_self
    · push Not at hrc
      obtain ⟨hv1, hv2⟩ := Finset.mem_product.1 hv
      exact List.mem_cons_of_mem _ (mem_algFPHPOn.2 (Or.inr (Or.inr (Or.inr
        ⟨v, Finset.mem_product.2
          ⟨Finset.mem_erase.2 ⟨hrc.1, hv1⟩, Finset.mem_erase.2 ⟨hrc.2, hv2⟩⟩, rfl⟩))))

private theorem matchingProjOn_mem_algFPHPOn [Nontrivial R] {P : Finset (Fin m)}
    {H : Finset (Fin n)} {d : ℕ} (hH1 : 1 ≤ H.card)
    {f : MvPolynomial (Fin m × Fin n) R} (hf : f ∈ algFPHPOn P H R)
    (hdeg : ∀ μ ∈ f.support, IsMatching μ.support ∧ μ.support ⊆ P ×ˢ H → μ.support.card ≤ d) :
    matchingProjOn (R := R) P H f ∈ matchingIdeal R P H d := by
  rcases mem_algFPHPOn.1 hf with ⟨i, hi, rfl⟩ | ⟨i, _, j, _, j', _, hne, rfl⟩ |
      ⟨i, _, i', _, j, _, hne, rfl⟩ | ⟨v, _, rfl⟩
  · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (by omega : 0 < H.card)
    have hmem : Finsupp.single (i, j₀) 1 ∈
        ((1 : MvPolynomial (Fin m × Fin n) R) - ∑ j ∈ H, X (i, j)).support := by
      rw [mem_support_iff, coeff_sub, coeff_one,
        ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, zero_sub, neg_ne_zero, coeff_sum]
      rw [Finset.sum_eq_single j₀]
      · simp [coeff_X]
      · intro j _ hne
        have hpne : (i, j) ≠ (i, j₀) := fun e => hne (Prod.mk.inj e).2
        simp [coeff_X, Finsupp.single_eq_single_iff, hpne]
      · intro hnot; exact absurd hj₀ hnot
    have hsupp : (Finsupp.single (i, j₀) 1 : (Fin m × Fin n) →₀ ℕ).support = {(i, j₀)} :=
      Finsupp.support_single (i, j₀) one_ne_zero
    have hd1 : 1 ≤ d := by
      have hle := hdeg _ hmem ⟨by rw [hsupp]; simp [IsMatching],
        by rw [hsupp]; exact Finset.singleton_subset_iff.2 (Finset.mem_product.2 ⟨hi, hj₀⟩)⟩
      rw [hsupp, Finset.card_singleton] at hle
      exact hle
    rw [matchingProjOn_pigeonPoly P H hi]
    exact pigeonVec_mem_matchingIdeal isMatching_empty (Finset.empty_subset _)
      (Finset.empty_subset _) (by simp; omega) (Finset.mem_sdiff.2 ⟨hi, by simp⟩)
  · rw [matchingProjOn_X_mul_X_eq_zero_of_fst_eq P H i hne]
    exact Submodule.zero_mem _
  · rw [matchingProjOn_X_mul_X_eq_zero_of_snd_eq P H hne j]
    exact Submodule.zero_mem _
  · rw [matchingProjOn_boolAxiom]
    exact Submodule.zero_mem _

/-- **Exponential PC monomial-size lower bound for the weak functional pigeonhole principle**:
over any nontrivial commutative ring `R`, for every `m > n` (arbitrarily weak pigeonhole), every
Polynomial Calculus refutation of `algFPHP m n R` has monomial size at least `2 ^ (n / 12)`. -/
theorem two_pow_le_of_pc_refutableInSize_algFPHP [Nontrivial R] {m n s : ℕ} (hnm : n < m)
    (h : PC.RefutableInSize (algFPHP m n R) s) : 2 ^ (n / 12) ≤ s := by
  have hsub : ∀ f ∈ algFPHP m n R, f ∈ 0 :: algFPHPOn Finset.univ Finset.univ R := by
    intro f hf
    refine List.mem_cons_of_mem _ (mem_algFPHPOn.2 ?_)
    rcases mem_algFPHP.1 hf with hc | ⟨v, rfl⟩
    · rcases mem_algFPHPConstraints.1 hc with ⟨i, rfl⟩ | ⟨i, j, j', hlt, rfl⟩ |
          ⟨i, i', j, hlt, rfl⟩
      · exact Or.inl ⟨i, Finset.mem_univ _, rfl⟩
      · exact Or.inr (Or.inl ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, j', Finset.mem_univ _,
          hlt.ne, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, Finset.mem_univ _, i', Finset.mem_univ _,
          j, Finset.mem_univ _, hlt.ne, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v, Finset.mem_univ _, rfl⟩))
  obtain ⟨ls, hls, h1, hsize⟩ := h
  exact two_pow_le_of_pc_refutableInSize_on (algFPHPOn (m := m) (n := n) (R := R))
    (fun _ _ _ hi₀ _ hj₀ _ hf => restrictMatch_mem_algFPHPOn hi₀ hj₀ hf)
    (fun _ _ _ hH1 _ _ hf hdeg => matchingProjOn_mem_algFPHPOn hH1 hf hdeg)
    hnm ⟨ls, hls.mono hsub, h1, hsize⟩

end MatchingSizeLowerBound

/-! ### Weak Matrix Rank Principle: definitions, semantics, and degree / size lower bounds -/

section WeakRankPrinciple

/-- Variable index type for the weak matrix rank principle `A * B = I_m` where `A` is `m × n` and
`B` is `n × m`: `Sum.inl (i, k)` represents `A_{i, k}` and `Sum.inr (k, j)` represents
`B_{k, j}`. -/
abbrev WeakRankVar (m n : ℕ) := (Fin m × Fin n) ⊕ (Fin n × Fin m)

/-- The `(i, j)`-entry polynomial `(∑_k A_{i, k} B_{k, j}) - δ_{i, j}` of the matrix equation
`A * B = I_m` for an `m × n` matrix `A` and an `n × m` matrix `B`. -/
@[expose] noncomputable def weakRankPoly (m n : ℕ) (R : Type*) [CommRing R] (i j : Fin m) :
    MvPolynomial (WeakRankVar m n) R :=
  (∑ k : Fin n, X (Sum.inl (i, k)) * X (Sum.inr (k, j))) - if i = j then 1 else 0

/-- The pure algebraic weak matrix rank principle `A * B = I_m` (without Boolean axioms). -/
@[expose] noncomputable def weakRankSystem (m n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (WeakRankVar m n) R) :=
  (List.finRange m).flatMap fun i => (List.finRange m).map fun j => weakRankPoly m n R i j

/-- The Boolean PC formulation of the weak matrix rank principle `A * B = I_m`. -/
@[expose] noncomputable def weakRankBool (m n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (WeakRankVar m n) R) :=
  weakRankSystem m n R ++ boolAxioms (WeakRankVar m n) R

/-- The twin-variable PCR formulation of the weak matrix rank principle `A * B = I_m`. -/
@[expose] noncomputable def weakRankPCR (m n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (Literal (WeakRankVar m n)) R) :=
  (weakRankSystem m n R).map (PCR.embedPos R)

/-- The symmetric identification `A_{i, k} ↦ x_{i, k}`, `B_{k, j} ↦ x_{j, k}` projecting the weak
matrix rank principle onto the symmetric `m × n` variables `Fin m × Fin n`. -/
@[expose] noncomputable def symRankMap (m n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (WeakRankVar m n) R →ₐ[R] MvPolynomial (Fin m × Fin n) R :=
  rename (Sum.elim id Prod.swap)

section WeakRankBasic

variable {m n : ℕ} {R : Type*} [CommRing R]

theorem mem_weakRankSystem {f : MvPolynomial (WeakRankVar m n) R} :
    f ∈ weakRankSystem m n R ↔ ∃ i j : Fin m, f = weakRankPoly m n R i j := by
  simp only [weakRankSystem, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨i, j, h⟩ => ⟨i, j, h.symm⟩, fun ⟨i, j, h⟩ => ⟨i, j, h.symm⟩⟩

theorem mem_weakRankBool {f : MvPolynomial (WeakRankVar m n) R} :
    f ∈ weakRankBool m n R ↔
      (∃ i j : Fin m, f = weakRankPoly m n R i j) ∨ ∃ v : WeakRankVar m n, f = boolAxiom v := by
  simp only [weakRankBool, List.mem_append, mem_weakRankSystem, mem_boolAxioms, eq_comm]

theorem totalDegree_weakRankPoly_le (i j : Fin m) :
    (weakRankPoly m n R i j).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · have hsum : ∀ s : Finset (Fin n),
        (∑ k ∈ s, (X (Sum.inl (i, k)) : MvPolynomial (WeakRankVar m n) R) *
          X (Sum.inr (k, j))).totalDegree ≤ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk]
        refine (totalDegree_add _ _).trans (max_le ?_ ih)
        exact (totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_X_le _) (totalDegree_X_le _))
    exact hsum Finset.univ
  · split_ifs
    · simp
    · simp

theorem symRankMap_weakRankPoly (i j : Fin m) :
    symRankMap m n R (weakRankPoly m n R i j) =
      (∑ k : Fin n, X (i, k) * X (j, k)) - if i = j then 1 else 0 := by
  rw [weakRankPoly, map_sub, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [symRankMap]
  · split_ifs <;> simp

theorem symRankMap_boolAxiom (v : WeakRankVar m n) :
    symRankMap m n R (boolAxiom v) = boolAxiom (Sum.elim id Prod.swap v) := by
  simp [symRankMap, boolAxiom]

end WeakRankBasic

section WeakRankSemantics

variable {m n : ℕ} {K : Type*} [Field K]

/-- Over any field `K`, the matrix equation `A * B = I_m` (`A : m × n`, `B : n × m`) has a common
zero iff `m ≤ n`. -/
theorem exists_commonZero_weakRankSystem_iff :
    (∃ α : WeakRankVar m n → K, ∀ f ∈ weakRankSystem m n K, eval α f = 0) ↔ m ≤ n := by
  constructor
  · rintro ⟨α, hα⟩
    let A : Matrix (Fin m) (Fin n) K := Matrix.of fun i k => α (Sum.inl (i, k))
    let B : Matrix (Fin n) (Fin m) K := Matrix.of fun k j => α (Sum.inr (k, j))
    have hAB : A * B = 1 := by
      ext i j
      have h0 := hα (weakRankPoly m n K i j) (mem_weakRankSystem.2 ⟨i, j, rfl⟩)
      simp only [weakRankPoly, map_sub, map_sum, map_mul, eval_X, sub_eq_zero] at h0
      simp only [Matrix.mul_apply, Matrix.one_apply, A, B, Matrix.of_apply]
      split_ifs at h0 ⊢ <;> simpa using h0
    have hinj : Function.Injective (Matrix.mulVecLin B) := by
      intro u v huv
      have h1 := congrArg (Matrix.mulVecLin A) huv
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAB] using h1
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa only [Module.finrank_fin_fun] using hle
  · intro hmn
    let α : WeakRankVar m n → K :=
      Sum.elim (fun p => if (p.1 : ℕ) = (p.2 : ℕ) then 1 else 0)
        (fun p => if (p.1 : ℕ) = (p.2 : ℕ) then 1 else 0)
    refine ⟨α, fun f hf => ?_⟩
    obtain ⟨i, j, rfl⟩ := mem_weakRankSystem.1 hf
    simp only [weakRankPoly, map_sub, map_sum, map_mul, eval_X, α, Sum.elim_inl, Sum.elim_inr,
      sub_eq_zero]
    let k₀ : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
    rw [Finset.sum_eq_single k₀]
    · by_cases hij : i = j
      · subst hij; simp [k₀]
      · have hne : (k₀ : ℕ) ≠ (j : ℕ) := fun e => hij (Fin.ext e)
        simp [k₀, hij, hne]
    · intro k _ hkne
      have hne : (i : ℕ) ≠ (k : ℕ) := fun e => hkne (Fin.ext e.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ k₀) hnot

/-- Over any field `K`, `weakRankSystem m n K` has a `0/1` Boolean solution iff `m ≤ n`. -/
theorem exists_isBoolSolution_weakRankSystem_iff :
    (∃ x : WeakRankVar m n → Bool, IsBoolSolution (weakRankSystem m n K) x) ↔ m ≤ n := by
  constructor
  · rintro ⟨x, hx⟩
    exact exists_commonZero_weakRankSystem_iff.1 ⟨Cslib.BitString.bitPoint x, hx⟩
  · intro hmn
    let x : WeakRankVar m n → Bool :=
      Sum.elim (fun p => decide ((p.1 : ℕ) = (p.2 : ℕ)))
        (fun p => decide ((p.1 : ℕ) = (p.2 : ℕ)))
    refine ⟨x, fun f hf => ?_⟩
    obtain ⟨i, j, rfl⟩ := mem_weakRankSystem.1 hf
    simp only [weakRankPoly, map_sub, map_sum, map_mul, eval_X, Cslib.BitString.bitPoint,
      Cslib.BitString.bitVal, x, Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq, sub_eq_zero]
    let k₀ : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
    rw [Finset.sum_eq_single k₀]
    · by_cases hij : i = j
      · subst hij; simp [k₀]
      · have hne : (k₀ : ℕ) ≠ (j : ℕ) := fun e => hij (Fin.ext e)
        simp [k₀, hij, hne]
    · intro k _ hkne
      have hne : (i : ℕ) ≠ (k : ℕ) := fun e => hkne (Fin.ext e.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ k₀) hnot

/-- Over any field `K`, `weakRankBool m n K` is refutable in Polynomial Calculus iff `n < m`. -/
theorem exists_pc_refutableInDegree_weakRankBool_iff :
    (∃ d, PC.RefutableInDegree (weakRankBool m n K) d) ↔ n < m := by
  rw [weakRankBool, PC.exists_refutableInDegree_iff]
  constructor
  · intro h
    by_contra hmn
    obtain ⟨x, hx⟩ := exists_isBoolSolution_weakRankSystem_iff (m := m) (n := n) (K := K).2
      (by omega)
    exact h x hx
  · intro hnm x hx
    have hmn := exists_isBoolSolution_weakRankSystem_iff (K := K).1 ⟨x, hx⟩
    omega

/-- Over any field `K`, `weakRankPCR m n K` is refutable in PCR iff `n < m`. -/
theorem exists_pcr_refutableInDegree_weakRankPCR_iff :
    (∃ d, PCR.RefutableInDegree (weakRankPCR m n K) d) ↔ n < m := by
  simp only [weakRankPCR, PCR.refutableInDegree_embedPos_iff]
  exact exists_pc_refutableInDegree_weakRankBool_iff

end WeakRankSemantics

section WeakRankLowerBounds

variable {m n : ℕ} {R : Type*} [CommRing R]

private theorem isProof_map_rename {σ τ : Type*} (g : σ → τ)
    {F ls : List (MvPolynomial σ R)} (h : PC.IsProof F ls) :
    PC.IsProof (F.map (rename g)) (ls.map (rename g)) := by
  induction h with
  | nil => exact .nil
  | @mem ls p _ hp ih => exact ih.mem (List.mem_map.2 ⟨p, hp, rfl⟩)
  | @linear ls p q a b _ hp hq ih =>
    have heq : rename g (C a * p + C b * q) =
        C a * rename g p + C b * rename g q := by
      simp [map_add, map_mul]
    rw [List.map_cons, heq]
    exact ih.linear a b (List.mem_map.2 ⟨p, hp, rfl⟩) (List.mem_map.2 ⟨q, hq, rfl⟩)
  | @mulVar ls p v _ hp ih =>
    rw [List.map_cons, map_mul, rename_X]
    exact ih.mulVar (g v) (List.mem_map.2 ⟨p, hp, rfl⟩)

private theorem degree_map_rename_le {σ τ : Type*} (g : σ → τ) (ls : List (MvPolynomial σ R)) :
    PC.degree (ls.map (rename g)) ≤ PC.degree ls := by
  induction ls with
  | nil => simp [PC.degree]
  | cons p ls ih =>
    simp only [List.map_cons, PC.degree_cons]
    exact max_le_max (totalDegree_rename_le g p) ih

private theorem size_map_rename_le {σ τ : Type*} (g : σ → τ) (ls : List (MvPolynomial σ R)) :
    PC.size (ls.map (rename g)) ≤ PC.size ls := by
  classical
  induction ls with
  | nil => simp [PC.size]
  | cons p ls ih =>
    simp only [List.map_cons, PC.size_cons]
    have hcard : (rename g p).support.card ≤ p.support.card := by
      have hsub : (rename g p).support ⊆ p.support.image (Finsupp.mapDomain g) := by
        intro μ hμ
        have heq : rename g p =
            ∑ ν ∈ p.support, (monomial (Finsupp.mapDomain g ν) (p.coeff ν) : MvPolynomial τ R) := by
          conv_lhs => rw [p.as_sum, map_sum]
          refine Finset.sum_congr rfl fun ν _ => by rw [rename_monomial]
        have hmem : μ ∈ (∑ ν ∈ p.support,
            (monomial (Finsupp.mapDomain g ν) (p.coeff ν) : MvPolynomial τ R)).support := by
          rwa [← heq]
        obtain ⟨ν, hν, hμν⟩ := exists_mem_support_mv_sum hmem
        exact Finset.mem_image.2
          ⟨ν, hν, (Finset.mem_singleton.1 (support_monomial_subset hμν)).symm⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    exact Nat.add_le_add hcard ih

private theorem refutableInDegree_map_rename {σ τ : Type*} (g : σ → τ)
    {F : List (MvPolynomial σ R)} {d : ℕ} (h : PC.RefutableInDegree F d) :
    PC.RefutableInDegree (F.map (rename g)) d := by
  obtain ⟨ls, hls, h1, hdeg⟩ := h
  exact ⟨ls.map (rename g), isProof_map_rename g hls,
    List.mem_map.2 ⟨1, h1, map_one _⟩, (degree_map_rename_le g ls).trans hdeg⟩

private theorem refutableInSize_map_rename {σ τ : Type*} (g : σ → τ)
    {F : List (MvPolynomial σ R)} {s : ℕ} (h : PC.RefutableInSize F s) :
    PC.RefutableInSize (F.map (rename g)) s := by
  obtain ⟨ls, hls, h1, hsize⟩ := h
  exact ⟨ls.map (rename g), isProof_map_rename g hls,
    List.mem_map.2 ⟨1, h1, map_one _⟩, (size_map_rename_le g ls).trans hsize⟩

private theorem mem_support_symRankDiag [Nontrivial R] {H : Finset (Fin n)} {k₀ : Fin n}
    (hk₀ : k₀ ∈ H) (i : Fin m) :
    Finsupp.single (i, k₀) 2 ∈
      ((∑ k ∈ H, (X (i, k) : MvPolynomial (Fin m × Fin n) R) * X (i, k)) - 1).support := by
  rw [mem_support_iff, coeff_sub, coeff_one,
    ite_eq_right (Finsupp.single_ne_zero.2 (by decide)).symm, sub_zero, coeff_sum]
  rw [Finset.sum_eq_single k₀]
  · have hmul : (X (i, k₀) : MvPolynomial (Fin m × Fin n) R) * X (i, k₀) =
        monomial (Finsupp.single (i, k₀) 2) 1 := by
      rw [X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    rw [hmul, coeff_monomial, ite_eq_left rfl]
    exact one_ne_zero
  · intro k _ hne
    have hmul : (X (i, k) : MvPolynomial (Fin m × Fin n) R) * X (i, k) =
        monomial (Finsupp.single (i, k) 2) 1 := by
      rw [X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    have hpne : (i, k) ≠ (i, k₀) := fun e => hne (Prod.mk.inj e).2
    rw [hmul, coeff_monomial, ite_eq_right]
    intro hEq
    exact hpne (((Finsupp.single_eq_single_iff (i, k) (i, k₀) 2 2).1 hEq).resolve_right
      (by decide)).1
  · intro hnot; exact absurd hk₀ hnot

/-- **PC degree lower bound for the Boolean weak matrix rank principle**: over any integral domain
`R` (in particular any field of arbitrary characteristic), for every `m` and `n ≥ 1`,
`weakRankBool m n R` has no Polynomial Calculus refutation of degree at most `(n + 1) / 2`. -/
theorem not_pc_refutableInDegree_weakRankBool [IsDomain R] (hn : 1 ≤ n) {d : ℕ}
    (hd : d ≤ (n + 1) / 2) : ¬ PC.RefutableInDegree (weakRankBool m n R) d := by
  intro href
  have hsym : PC.RefutableInDegree ((weakRankBool m n R).map (symRankMap m n R)) d :=
    refutableInDegree_map_rename (Sum.elim id Prod.swap) href
  have hdH : 2 * d ≤ (Finset.univ : Finset (Fin n)).card + 1 := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  refine PC.not_refutableInDegree_of_projection (matchingProj R)
    (matchingIdeal R Finset.univ Finset.univ d) ?_ ?_ ?_ hsym
  · rw [matchingProj_one]
    exact single_empty_notMem_matchingIdeal hdH
  · intro f hf hfd
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    rcases mem_weakRankBool.1 hg with ⟨i, j, rfl⟩ | ⟨v, rfl⟩
    · rw [symRankMap_weakRankPoly] at hfd ⊢
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl] at hfd ⊢
        have hd1 : 1 ≤ d := by
          let k₀ : Fin n := ⟨0, hn⟩
          have hmem := mem_support_symRankDiag (R := R) (Finset.mem_univ k₀) i
          have hle := le_totalDegree hmem
          rw [Finsupp.sum_single_index (by rfl)] at hle
          omega
        have hproj : matchingProj R
            ((∑ k : Fin n, (X (i, k) : MvPolynomial (Fin m × Fin n) R) * X (i, k)) - 1) =
            - pigeonVec Finset.univ ∅ i := by
          rw [map_sub, matchingProj_one, map_sum, pigeonVec, matchRan_empty, Finset.sdiff_empty,
            neg_sub]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [matchingProj_X_mul, matchingProj_X, mulMatch_single]
          have hm : IsMatching (insert (i, k) ({(i, k)} : Finset (Fin m × Fin n))) := by
            simp [IsMatching]
          rw [ite_eq_left hm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
          rfl
        rw [hproj]
        exact Submodule.neg_mem _ (pigeonVec_mem_matchingIdeal isMatching_empty
          (Finset.empty_subset _) (Finset.empty_subset _) (by simp; omega) (by simp))
      · rw [ite_eq_right hij, sub_zero, map_sum]
        rw [Finset.sum_eq_zero fun k _ => matchingProj_holeAxiom hij k]
        exact Submodule.zero_mem _
    · rw [symRankMap_boolAxiom, matchingProj_boolAxiom]
      exact Submodule.zero_mem _
  · intro v p hp hXp
    by_cases hp0 : p = 0
    · rw [hp0, mul_zero, map_zero]
      exact Submodule.zero_mem _
    have hpd : p.totalDegree + 1 ≤ d := by
      have := hXp
      rw [totalDegree_mul_of_isDomain (X_ne_zero v) hp0, totalDegree_X] at this
      omega
    have hd1 : 1 ≤ d := by omega
    have hdrop : matchingProj R p ∈ matchingIdeal R Finset.univ Finset.univ (d - 1) :=
      mem_matchingIdeal_of_card_le hd1 hdH hp fun T hT =>
        (card_le_totalDegree_of_mem_matchingProj_support hT).trans (by omega)
    rw [matchingProj_X_mul]
    exact mulMatch_mem_matchingIdeal_of_lt (Finset.mem_univ v.1) (Finset.mem_univ v.2) hdrop

/-- **PC degree lower bound for the pure weak matrix rank principle `A * B = I_m`**: over any
integral domain `R`, for every `m` and `n ≥ 1`, `weakRankSystem m n R` has no PC refutation of
degree at most `(n + 1) / 2`. -/
theorem not_pc_refutableInDegree_weakRankSystem [IsDomain R] (hn : 1 ≤ n) {d : ℕ}
    (hd : d ≤ (n + 1) / 2) : ¬ PC.RefutableInDegree (weakRankSystem m n R) d := fun h =>
  not_pc_refutableInDegree_weakRankBool hn hd
    (h.mono (fun _ hf => List.mem_append_left _ hf) le_rfl)

/-- **PCR degree lower bound for the weak matrix rank principle**: over any integral domain `R`,
for every `m` and `n ≥ 1`, `weakRankPCR m n R` has no PCR refutation of degree at most
`(n + 1) / 2`. -/
theorem not_pcr_refutableInDegree_weakRankPCR [IsDomain R] (hn : 1 ≤ n) {d : ℕ}
    (hd : d ≤ (n + 1) / 2) : ¬ PCR.RefutableInDegree (weakRankPCR m n R) d := by
  rw [weakRankPCR, PCR.refutableInDegree_embedPos_iff]
  exact not_pc_refutableInDegree_weakRankBool hn hd

/-- The restricted symmetric rank system on active rows `P` and active columns `H`. -/
private noncomputable def symRankOn (P : Finset (Fin m)) (H : Finset (Fin n))
    (R : Type*) [CommRing R] : List (MvPolynomial (Fin m × Fin n) R) :=
  (P.toList.flatMap fun i => P.toList.map fun j =>
    (∑ k ∈ H, X (i, k) * X (j, k)) - if i = j then 1 else 0) ++
  (P ×ˢ H).toList.map boolAxiom

private theorem mem_symRankOn {P : Finset (Fin m)} {H : Finset (Fin n)}
    {f : MvPolynomial (Fin m × Fin n) R} :
    f ∈ symRankOn P H R ↔
      (∃ i ∈ P, ∃ j ∈ P, f = (∑ k ∈ H, X (i, k) * X (j, k)) - if i = j then 1 else 0) ∨
      (∃ v ∈ P ×ˢ H, f = boolAxiom v) := by
  simp only [symRankOn, List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList]
  constructor
  · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl ⟨i, hi, j, hj, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl ⟨i, hi, j, hj, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩

private theorem restrictMatch_mem_symRankOn {P : Finset (Fin m)} {H : Finset (Fin n)}
    {i₀ : Fin m} {j₀ : Fin n} (hi₀ : i₀ ∈ P) (hj₀ : j₀ ∈ H)
    {f : MvPolynomial (Fin m × Fin n) R} (hf : f ∈ symRankOn P H R) :
    restrictMatch i₀ j₀ f ∈ 0 :: symRankOn (P.erase i₀) (H.erase j₀) R := by
  rcases mem_symRankOn.1 hf with ⟨i, hi, j, hj, rfl⟩ | ⟨v, hv, rfl⟩
  · rw [map_sub, map_sum, ← Finset.add_sum_erase _ _ hj₀]
    by_cases hii₀ : i = i₀ <;> by_cases hji₀ : j = i₀
    · subst hii₀; subst hji₀
      rw [ite_eq_left rfl, map_one, map_mul, restrictMatch_X_self, mul_one]
      have h0 : ∑ k ∈ H.erase j₀,
          restrictMatch (R := R) j j₀ (X (j, k) * X (j, k)) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [map_mul, restrictMatch_X_row j (Finset.ne_of_mem_erase hk), zero_mul]
      rw [h0, add_zero, sub_self]
      exact List.mem_cons_self
    · subst hii₀
      rw [ite_eq_right (Ne.symm hji₀), map_zero, sub_zero, map_mul, restrictMatch_X_self,
        restrictMatch_X_col hji₀ j₀, mul_zero, zero_add]
      have h0 : ∑ k ∈ H.erase j₀,
          restrictMatch (R := R) i j₀ (X (i, k) * X (j, k)) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [map_mul, restrictMatch_X_row i (Finset.ne_of_mem_erase hk), zero_mul]
      rw [h0]
      exact List.mem_cons_self
    · subst hji₀
      rw [ite_eq_right hii₀, map_zero, sub_zero, map_mul, restrictMatch_X_col hii₀ j₀,
        zero_mul, zero_add]
      have h0 : ∑ k ∈ H.erase j₀,
          restrictMatch (R := R) j j₀ (X (i, k) * X (j, k)) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [map_mul, restrictMatch_X_row j (Finset.ne_of_mem_erase hk), mul_zero]
      rw [h0]
      exact List.mem_cons_self
    · rw [map_mul, restrictMatch_X_col hii₀ j₀, zero_mul, zero_add]
      have hsum : ∑ k ∈ H.erase j₀, restrictMatch (R := R) i₀ j₀ (X (i, k) * X (j, k)) =
          ∑ k ∈ H.erase j₀, X (i, k) * X (j, k) :=
        Finset.sum_congr rfl fun k hk => by
          rw [map_mul, restrictMatch_X_free hii₀ (Finset.ne_of_mem_erase hk),
            restrictMatch_X_free hji₀ (Finset.ne_of_mem_erase hk)]
      have hite : restrictMatch (R := R) i₀ j₀ (if i = j then 1 else 0) =
          if i = j then 1 else 0 := by
        split_ifs <;> simp
      rw [hsum, hite]
      exact List.mem_cons_of_mem _ (mem_symRankOn.2 (Or.inl
        ⟨i, Finset.mem_erase.2 ⟨hii₀, hi⟩, j, Finset.mem_erase.2 ⟨hji₀, hj⟩, rfl⟩))
  · rw [restrictMatch_boolAxiom]
    split_ifs with hrc
    · exact List.mem_cons_self
    · push Not at hrc
      obtain ⟨hv1, hv2⟩ := Finset.mem_product.1 hv
      exact List.mem_cons_of_mem _ (mem_symRankOn.2 (Or.inr
        ⟨v, Finset.mem_product.2
          ⟨Finset.mem_erase.2 ⟨hrc.1, hv1⟩, Finset.mem_erase.2 ⟨hrc.2, hv2⟩⟩, rfl⟩))

private theorem matchingProjOn_mem_symRankOn [Nontrivial R] {P : Finset (Fin m)}
    {H : Finset (Fin n)} {d : ℕ} (hH1 : 1 ≤ H.card)
    {f : MvPolynomial (Fin m × Fin n) R} (hf : f ∈ symRankOn P H R)
    (hdeg : ∀ μ ∈ f.support, IsMatching μ.support ∧ μ.support ⊆ P ×ˢ H → μ.support.card ≤ d) :
    matchingProjOn (R := R) P H f ∈ matchingIdeal R P H d := by
  rcases mem_symRankOn.1 hf with ⟨i, hi, j, _, rfl⟩ | ⟨v, _, rfl⟩
  · rw [matchingProjOn_symRankPoly P H hi]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1 (by omega : 0 < H.card)
      have hmem : Finsupp.single (i, k₀) 2 ∈
          ((∑ k ∈ H, (X (i, k) : MvPolynomial (Fin m × Fin n) R) * X (i, k)) -
            if i = i then 1 else 0).support := by
        rw [ite_eq_left rfl]
        exact mem_support_symRankDiag hk₀ i
      have hsupp : (Finsupp.single (i, k₀) 2 : (Fin m × Fin n) →₀ ℕ).support = {(i, k₀)} :=
        Finsupp.support_single (i, k₀) (by decide)
      have hd1 : 1 ≤ d := by
        have hle := hdeg _ hmem ⟨by rw [hsupp]; simp [IsMatching],
          by rw [hsupp]; exact Finset.singleton_subset_iff.2 (Finset.mem_product.2 ⟨hi, hk₀⟩)⟩
        rw [hsupp, Finset.card_singleton] at hle
        exact hle
      exact Submodule.neg_mem _ (pigeonVec_mem_matchingIdeal isMatching_empty
        (Finset.empty_subset _) (Finset.empty_subset _) (by simp; omega)
        (Finset.mem_sdiff.2 ⟨hi, by simp⟩))
    · rw [ite_eq_right hij]
      exact Submodule.zero_mem _
  · rw [matchingProjOn_boolAxiom]
    exact Submodule.zero_mem _

/-- **Exponential PC monomial-size lower bound for the Boolean weak matrix rank principle**: over
any nontrivial commutative ring `R`, for every `m > n`, every Polynomial Calculus refutation of
`weakRankBool m n R` has monomial size at least `2 ^ (n / 12)`. -/
theorem two_pow_le_of_pc_refutableInSize_weakRankBool [Nontrivial R] {m n s : ℕ} (hnm : n < m)
    (h : PC.RefutableInSize (weakRankBool m n R) s) : 2 ^ (n / 12) ≤ s := by
  have hsym : PC.RefutableInSize ((weakRankBool m n R).map (symRankMap m n R)) s :=
    refutableInSize_map_rename (Sum.elim id Prod.swap) h
  have hsub : ∀ f ∈ (weakRankBool m n R).map (symRankMap m n R),
      f ∈ 0 :: symRankOn Finset.univ Finset.univ R := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    refine List.mem_cons_of_mem _ (mem_symRankOn.2 ?_)
    rcases mem_weakRankBool.1 hg with ⟨i, j, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inl ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, symRankMap_weakRankPoly i j⟩
    · exact Or.inr ⟨Sum.elim id Prod.swap v, Finset.mem_univ _, symRankMap_boolAxiom v⟩
  obtain ⟨ls, hls, h1, hsize⟩ := hsym
  exact two_pow_le_of_pc_refutableInSize_on (symRankOn (m := m) (n := n) (R := R))
    (fun _ _ _ hi₀ _ hj₀ _ hf => restrictMatch_mem_symRankOn hi₀ hj₀ hf)
    (fun _ _ _ hH1 _ _ hf hdeg => matchingProjOn_mem_symRankOn hH1 hf hdeg)
    hnm ⟨ls, hls.mono hsub, h1, hsize⟩

/-- **Exponential PC monomial-size lower bound for the pure weak matrix rank principle
`A * B = I_m`**: over any nontrivial commutative ring `R`, for every `m > n`, every Polynomial
Calculus refutation of `weakRankSystem m n R` has monomial size at least `2 ^ (n / 12)`. -/
theorem two_pow_le_of_pc_refutableInSize_weakRankSystem [Nontrivial R] {m n s : ℕ} (hnm : n < m)
    (h : PC.RefutableInSize (weakRankSystem m n R) s) : 2 ^ (n / 12) ≤ s := by
  obtain ⟨ls, hls, h1, hsize⟩ := h
  exact two_pow_le_of_pc_refutableInSize_weakRankBool hnm
    ⟨ls, hls.mono fun _ hf => List.mem_append_left _ hf, h1, hsize⟩

end WeakRankLowerBounds

end WeakRankPrinciple

/-! ### Concrete tightness and non-vacuity witnesses -/

section ConcreteWitnesses

variable {R : Type*} [CommRing R]

/-- **Tightness witness for `algFPHP(2, 1)` in PC**: over any commutative ring `R`, `algFPHP 2 1 R`
has an explicit degree-`2` Polynomial Calculus refutation, matching the lower bound
`¬ PC.RefutableInDegree (algFPHP 2 1 R) 1` from `not_pc_refutableInDegree_algFPHP`. -/
theorem pc_refutableInDegree_two_algFPHP_two_one :
    PC.RefutableInDegree (algFPHP 2 1 R) 2 := by
  let x₀ : MvPolynomial (Fin 2 × Fin 1) R := X ((0 : Fin 2), (0 : Fin 1))
  let x₁ : MvPolynomial (Fin 2 × Fin 1) R := X ((1 : Fin 2), (0 : Fin 1))
  let p₀ : MvPolynomial (Fin 2 × Fin 1) R := 1 - x₀
  let p₁ : MvPolynomial (Fin 2 × Fin 1) R := 1 - x₁
  let h₀₁ : MvPolynomial (Fin 2 × Fin 1) R := x₀ * x₁
  have hp₀ : p₀ ∈ algFPHP 2 1 R :=
    mem_algFPHP.2 (Or.inl (mem_algFPHPConstraints.2 (Or.inl ⟨0, by
      simp [algFPHPPigeonPoly, p₀, x₀]⟩)))
  have hp₁ : p₁ ∈ algFPHP 2 1 R :=
    mem_algFPHP.2 (Or.inl (mem_algFPHPConstraints.2 (Or.inl ⟨1, by
      simp [algFPHPPigeonPoly, p₁, x₁]⟩)))
  have hh₀₁ : h₀₁ ∈ algFPHP 2 1 R :=
    mem_algFPHP.2 (Or.inl (mem_algFPHPConstraints.2 (Or.inr (Or.inr
      ⟨0, 1, 0, by decide, rfl⟩))))
  have h1 : PC.IsProof (algFPHP 2 1 R) [p₀] := PC.IsProof.nil.mem hp₀
  have h2 : PC.IsProof (algFPHP 2 1 R) [p₁, p₀] := h1.mem hp₁
  have h3 : PC.IsProof (algFPHP 2 1 R) [h₀₁, p₁, p₀] := h2.mem hh₀₁
  have h4 : PC.IsProof (algFPHP 2 1 R) [x₀ * p₁, h₀₁, p₁, p₀] :=
    h3.mulVar ((0 : Fin 2), (0 : Fin 1)) (by simp)
  have h5 : PC.IsProof (algFPHP 2 1 R) [C 1 * p₀ + C 1 * (x₀ * p₁), x₀ * p₁, h₀₁, p₁, p₀] :=
    h4.linear 1 1 (by simp) (by simp)
  have h6 : PC.IsProof (algFPHP 2 1 R)
      [C 1 * (C 1 * p₀ + C 1 * (x₀ * p₁)) + C 1 * h₀₁,
       C 1 * p₀ + C 1 * (x₀ * p₁), x₀ * p₁, h₀₁, p₁, p₀] :=
    h5.linear 1 1 (by simp) (by simp)
  have hlast : C (1 : R) * (C 1 * p₀ + C 1 * (x₀ * p₁)) + C 1 * h₀₁ = 1 := by
    simp only [map_one, one_mul, p₀, p₁, h₀₁]
    ring
  have hdeg_p₀ : p₀.totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_X_le _).trans (by omega)))
  have hdeg_p₁ : p₁.totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_X_le _).trans (by omega)))
  have hdeg_h₀₁ : h₀₁.totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le _) (totalDegree_X_le _))
  have hdeg_x₀p₁ : (x₀ * p₁).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le _)
      ((totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le _))))
  have hdeg_mid : (C (1 : R) * p₀ + C 1 * (x₀ * p₁)).totalDegree ≤ 2 := by
    simp only [map_one, one_mul]
    exact (totalDegree_add _ _).trans (max_le hdeg_p₀ hdeg_x₀p₁)
  refine ⟨_, h6, hlast ▸ List.mem_cons_self, ?_⟩
  rw [PC.degree_le_iff]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hlast]; simp
  · exact hdeg_mid
  · exact hdeg_x₀p₁
  · exact hdeg_h₀₁
  · exact hdeg_p₁
  · exact hdeg_p₀

/-- **Tightness witness for `algFPHP_PCR(2, 1)` in PCR**: over any commutative ring `R`,
`algFPHP_PCR 2 1 R` has a degree-`2` PCR refutation, matching the lower bound
`¬ PCR.RefutableInDegree (algFPHP_PCR 2 1 R) 1`. -/
theorem pcr_refutableInDegree_two_algFPHP_two_one :
    PCR.RefutableInDegree (algFPHP_PCR 2 1 R) 2 := by
  have h : PC.RefutableInDegree (algFPHPConstraints 2 1 R ++ boolAxioms (Fin 2 × Fin 1) R) 2 := by
    rw [← algFPHP_eq_append_boolAxioms]
    exact pc_refutableInDegree_two_algFPHP_two_one
  exact PCR.RefutableInDegree.of_pc h

/-- **Non-vacuity witness for the pure weak matrix rank principle `A * B = I_2`** (`2 × 1`,
`1 × 2`): over any commutative ring `R`, `weakRankSystem 2 1 R` has an explicit degree-`3`
Polynomial Calculus refutation without using Boolean axioms. -/
theorem pc_refutableInDegree_three_weakRankSystem_two_one :
    PC.RefutableInDegree (weakRankSystem 2 1 R) 3 := by
  let a₀ : MvPolynomial (WeakRankVar 2 1) R := X (Sum.inl ((0 : Fin 2), (0 : Fin 1)))
  let a₁ : MvPolynomial (WeakRankVar 2 1) R := X (Sum.inl ((1 : Fin 2), (0 : Fin 1)))
  let b₀ : MvPolynomial (WeakRankVar 2 1) R := X (Sum.inr ((0 : Fin 1), (0 : Fin 2)))
  let b₁ : MvPolynomial (WeakRankVar 2 1) R := X (Sum.inr ((0 : Fin 1), (1 : Fin 2)))
  let e₀₀ := weakRankPoly 2 1 R 0 0
  let e₀₁ := weakRankPoly 2 1 R 0 1
  let e₁₁ := weakRankPoly 2 1 R 1 1
  have he₀₀_eq : e₀₀ = a₀ * b₀ - 1 := by simp [e₀₀, weakRankPoly, a₀, b₀]
  have he₀₁_eq : e₀₁ = a₀ * b₁ := by simp [e₀₁, weakRankPoly, a₀, b₁]
  have he₁₁_eq : e₁₁ = a₁ * b₁ - 1 := by simp [e₁₁, weakRankPoly, a₁, b₁]
  have h1 : PC.IsProof (weakRankSystem 2 1 R) [e₀₀] :=
    PC.IsProof.nil.mem (mem_weakRankSystem.2 ⟨0, 0, rfl⟩)
  have h2 : PC.IsProof (weakRankSystem 2 1 R) [e₀₁, e₀₀] :=
    h1.mem (mem_weakRankSystem.2 ⟨0, 1, rfl⟩)
  have h3 : PC.IsProof (weakRankSystem 2 1 R) [e₁₁, e₀₁, e₀₀] :=
    h2.mem (mem_weakRankSystem.2 ⟨1, 1, rfl⟩)
  have h4 : PC.IsProof (weakRankSystem 2 1 R) [a₀ * e₁₁, e₁₁, e₀₁, e₀₀] :=
    h3.mulVar (Sum.inl ((0 : Fin 2), (0 : Fin 1))) (by simp)
  have h5 : PC.IsProof (weakRankSystem 2 1 R) [a₁ * e₀₁, a₀ * e₁₁, e₁₁, e₀₁, e₀₀] :=
    h4.mulVar (Sum.inl ((1 : Fin 2), (0 : Fin 1))) (by simp)
  let negA₀ := C (1 : R) * (a₀ * e₁₁) + C (-1 : R) * (a₁ * e₀₁)
  have hnegA₀_eq : negA₀ = - a₀ := by
    simp only [negA₀, he₁₁_eq, he₀₁_eq, map_one, map_neg, one_mul, neg_one_mul]
    ring
  have h6 : PC.IsProof (weakRankSystem 2 1 R) [negA₀, a₁ * e₀₁, a₀ * e₁₁, e₁₁, e₀₁, e₀₀] :=
    h5.linear 1 (-1) (by simp) (by simp)
  have h7 : PC.IsProof (weakRankSystem 2 1 R)
      [b₀ * negA₀, negA₀, a₁ * e₀₁, a₀ * e₁₁, e₁₁, e₀₁, e₀₀] :=
    h6.mulVar (Sum.inr ((0 : Fin 1), (0 : Fin 2))) (by simp)
  let top := C (-1 : R) * (b₀ * negA₀) + C (-1 : R) * e₀₀
  have htop_eq : top = 1 := by
    simp only [top, hnegA₀_eq, he₀₀_eq, map_neg, map_one, neg_one_mul]
    ring
  have h8 : PC.IsProof (weakRankSystem 2 1 R)
      [top, b₀ * negA₀, negA₀, a₁ * e₀₁, a₀ * e₁₁, e₁₁, e₀₁, e₀₀] :=
    h7.linear (-1) (-1) (by simp) (by simp)
  refine ⟨_, h8, htop_eq ▸ List.mem_cons_self, ?_⟩
  rw [PC.degree_le_iff]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [htop_eq]; simp
  · rw [hnegA₀_eq, mul_neg, totalDegree_neg]
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (totalDegree_X_le _) (totalDegree_X_le _)).trans (by omega))
  · rw [hnegA₀_eq, totalDegree_neg]
    exact (totalDegree_X_le _).trans (by omega)
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X_le _) (totalDegree_weakRankPoly_le 0 1))
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X_le _) (totalDegree_weakRankPoly_le 1 1))
  · exact (totalDegree_weakRankPoly_le 1 1).trans (by omega)
  · exact (totalDegree_weakRankPoly_le 0 1).trans (by omega)
  · exact (totalDegree_weakRankPoly_le 0 0).trans (by omega)

/-- **Non-vacuity witness for satisfiable instances of the weak matrix rank principle**: over any
field `K`, `weakRankSystem 2 2 K` admits a `0/1` Boolean solution (namely `A = B = I_2`). -/
theorem exists_isBoolSolution_weakRankSystem_two_two (K : Type*) [Field K] :
    ∃ x : WeakRankVar 2 2 → Bool, IsBoolSolution (weakRankSystem 2 2 K) x :=
  exists_isBoolSolution_weakRankSystem_iff.2 le_rfl

end ConcreteWitnesses

end Cslib.Logic.PL.Algebraic

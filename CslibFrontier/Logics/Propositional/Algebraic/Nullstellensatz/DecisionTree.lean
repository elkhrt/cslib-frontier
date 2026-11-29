/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nullstellensatz Refutations from Path-Distinct Decision Trees

This module formalizes the standard algebraic simulation of decision trees by the Nullstellensatz
propositional proof system. Given a CNF formula `φ` and a decision tree `t` solving the
falsified-clause search problem such that no variable is queried twice along any root-to-leaf path
and every leaf clause has distinct variables (`IsValidNSDecisionTree`), the leaf path-indicator
polynomials telescope to `1` and yield a Nullstellensatz refutation of `φ.toBoolPolys R` with
degree at most `t.depth` and monomial size at most `t.leafCount * 2 ^ t.depth`.

We also include a simultaneous size- and degree-preserving right-append monotonicity lemma
(`ns_append_right`) for Nullstellensatz proofs, useful when adjoining Boolean axioms `x^2 - x`.

## Main definitions

* `CslibFrontier.Logics.Propositional.NS.IsValidNSDecisionTree`: path-distinct decision tree
  solving the falsified-clause search problem for a CNF formula.
* `CslibFrontier.Logics.Propositional.NS.pathPoly`: product of literal truth polynomials along a
  path.

## Main results

* `CslibFrontier.Logics.Propositional.NS.exists_ns_refutation_of_valid_decisionTree`: every
  path-valid decision tree yields a Nullstellensatz refutation of degree at most `t.depth` and
  monomial size at most `t.leafCount * 2 ^ t.depth`.
* `CslibFrontier.Logics.Propositional.NS.ns_append_right`: appending additional polynomial axioms
  preserves Nullstellensatz validity, monomial size, and degree.
-/

public section

namespace CslibFrontier.Logics.Propositional.NS

open Cslib Cslib.Logic.PL MvPolynomial Finset

/-- A decision tree `t` is **path-valid** for `φ` under already-queried literals `path` if:
- no variable is queried twice along any root-to-leaf path, and
- at every leaf `.leaf c`, `c ∈ φ`, all variables of `c` are distinct, and every literal of `c`
  is falsified by `path` (i.e. `l.negate ∈ path`). -/
@[expose] def IsValidNSDecisionTree {V : Type*} (φ : CNF V) :
    List (Literal V) → DecisionTree V (Clause V) → Prop
  | path, .leaf c =>
      c ∈ φ ∧ (c.map Prod.fst).Nodup ∧ ∀ l ∈ c, l.negate ∈ path
  | path, .node v l r =>
      v ∉ path.map Prod.fst ∧
      IsValidNSDecisionTree φ ((v, false) :: path) l ∧
      IsValidNSDecisionTree φ ((v, true) :: path) r

/-- The path indicator polynomial `∏_{l ∈ path} truthPoly R l`. -/
@[expose] noncomputable def pathPoly {V : Type*} (R : Type*) [CommRing R]
    (path : List (Literal V)) : MvPolynomial V R :=
  (path.map (Literal.truthPoly R)).prod

private theorem totalDegree_pathPoly_le {V R : Type*} [CommRing R] (path : List (Literal V)) :
    (pathPoly R path).totalDegree ≤ path.length := by
  induction path with
  | nil => simp [pathPoly]
  | cons l ps ih =>
    have hmul : pathPoly R (l :: ps) = Literal.truthPoly R l * pathPoly R ps := rfl
    rw [hmul, List.length_cons]
    have h1 := Literal.totalDegree_truthPoly_le (R := R) l
    have h2 := totalDegree_mul (Literal.truthPoly R l) (pathPoly R ps)
    omega

private theorem card_support_one_le {V R : Type*} [CommRing R] :
    (1 : MvPolynomial V R).support.card ≤ 1 := by
  classical
  have hsub : (1 : MvPolynomial V R).support ⊆ {0} := by
    intro m hm
    rw [Finset.mem_singleton]
    by_contra h0
    apply mem_support_iff.mp hm
    rw [MvPolynomial.coeff_one]
    split_ifs with h
    · exact absurd h.symm h0
    · rfl
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem card_support_X_le {V R : Type*} [CommRing R] (v : V) :
    (X v : MvPolynomial V R).support.card ≤ 1 := by
  classical
  have hsub : (X v : MvPolynomial V R).support ⊆ {Finsupp.single v 1} := by
    intro m hm
    rw [Finset.mem_singleton]
    by_contra hne
    apply mem_support_iff.mp hm
    rw [MvPolynomial.coeff_X]
    split_ifs with h
    · exact absurd h.symm hne
    · rfl
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem card_support_truthPoly_le {V R : Type*} [CommRing R] (l : Literal V) :
    (Literal.truthPoly R l).support.card ≤ 2 := by
  classical
  unfold Literal.truthPoly
  split_ifs
  · exact (card_support_X_le l.1).trans (by decide)
  · calc (1 - X l.1 : MvPolynomial V R).support.card
        ≤ (1 : MvPolynomial V R).support.card + (X l.1 : MvPolynomial V R).support.card := by
          rw [sub_eq_add_neg]
          refine (Finset.card_le_card support_add).trans ((Finset.card_union_le _ _).trans ?_)
          rw [support_neg]
      _ ≤ 1 + 1 := Nat.add_le_add card_support_one_le (card_support_X_le l.1)
      _ = 2 := rfl

private theorem card_support_pathPoly_le {V R : Type*} [CommRing R] (path : List (Literal V)) :
    (pathPoly R path).support.card ≤ 2 ^ path.length := by
  induction path with
  | nil =>
    simp only [pathPoly, List.map_nil, List.prod_nil, List.length_nil, pow_zero]
    exact card_support_one_le
  | cons l ps ih =>
    have hmul : pathPoly R (l :: ps) = Literal.truthPoly R l * pathPoly R ps := rfl
    rw [hmul, List.length_cons, pow_succ']
    calc (Literal.truthPoly R l * pathPoly R ps).support.card
        ≤ (Literal.truthPoly R l).support.card * (pathPoly R ps).support.card :=
          card_support_mul_le _ _
      _ ≤ 2 * 2 ^ ps.length := Nat.mul_le_mul (card_support_truthPoly_le l) ih

private theorem toBoolPoly_eq_pathPoly_negate {V R : Type*} [CommRing R] (c : Clause V) :
    c.toBoolPoly R = pathPoly R (c.map Std.Sat.Literal.negate) := by
  induction c with
  | nil => simp [pathPoly]
  | cons l cs ih =>
    simp only [Clause.toBoolPoly_cons, List.map_cons, pathPoly, List.prod_cons,
      Literal.truthPoly_negate] at ih ⊢
    rw [ih]

private theorem card_support_toBoolPoly_le {V R : Type*} [CommRing R] (c : Clause V) :
    (c.toBoolPoly R).support.card ≤ 2 ^ c.length := by
  rw [toBoolPoly_eq_pathPoly_negate]
  simpa using card_support_pathPoly_le (R := R) (c.map Std.Sat.Literal.negate)

private theorem pathPoly_eq_toBoolPoly_mul {V R : Type*} [DecidableEq V] [CommRing R]
    {path : List (Literal V)} {c : Clause V}
    (hpath : (path.map Prod.fst).Nodup) (hc : (c.map Prod.fst).Nodup)
    (hsub : ∀ l ∈ c, l.negate ∈ path) :
    let rest := path.filter fun l => decide (l.negate ∉ c)
    pathPoly R path = c.toBoolPoly R * pathPoly R rest ∧
      c.length + rest.length = path.length := by
  intro rest
  have hpath_nodup : path.Nodup := List.Nodup.of_map Prod.fst hpath
  have hcneg_nodup : (c.map Std.Sat.Literal.negate).Nodup := by
    have hmap : (c.map Std.Sat.Literal.negate).map Prod.fst = c.map Prod.fst := by
      rw [List.map_map]
      exact List.map_congr_left fun l _ => rfl
    exact List.Nodup.of_map Prod.fst (hmap ▸ hc)
  have hrest_nodup : rest.Nodup := hpath_nodup.filter _
  have hdisj : List.Disjoint (c.map Std.Sat.Literal.negate) rest := by
    intro l hl₁ hl₂
    obtain ⟨l', hl'c, rfl⟩ := List.mem_map.mp hl₁
    have h2 := of_decide_eq_true (List.mem_filter.mp hl₂).2
    rw [negate_negate] at h2
    exact h2 hl'c
  have hperm : path.Perm (c.map Std.Sat.Literal.negate ++ rest) := by
    refine (List.perm_ext_iff_of_nodup hpath_nodup (hcneg_nodup.append hrest_nodup hdisj)).mpr ?_
    intro l
    simp only [List.mem_append, List.mem_map, rest, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hlp
      by_cases hlc : l.negate ∈ c
      · exact Or.inl ⟨l.negate, hlc, negate_negate l⟩
      · exact Or.inr ⟨hlp, hlc⟩
    · rintro (⟨l', hl'c, rfl⟩ | ⟨hlp, _⟩)
      · exact hsub l' hl'c
      · exact hlp
  refine ⟨?_, ?_⟩
  · rw [toBoolPoly_eq_pathPoly_negate, pathPoly, pathPoly, pathPoly, ← List.prod_append,
      ← List.map_append]
    exact (hperm.map (Literal.truthPoly R)).prod_eq
  · have hlen := hperm.length_eq
    simp only [List.length_append, List.length_map] at hlen
    exact hlen.symm

private noncomputable def collectNSTerms {V R : Type*} [DecidableEq V] [CommRing R] :
    List (Literal V) → DecisionTree V (Clause V) → List (Clause V × MvPolynomial V R)
  | path, .leaf c => [(c, pathPoly R (path.filter fun l => decide (l.negate ∉ c)))]
  | path, .node v l r =>
      collectNSTerms ((v, false) :: path) l ++ collectNSTerms ((v, true) :: path) r

private theorem collectNSTerms_spec {V R : Type*} [DecidableEq V] [CommRing R]
    {φ : CNF V} :
    ∀ (t : DecisionTree V (Clause V)) (path : List (Literal V)),
      (path.map Prod.fst).Nodup → IsValidNSDecisionTree φ path t →
      (collectNSTerms (R := R) path t).length = t.leafCount ∧
      ((collectNSTerms (R := R) path t).map fun p => p.1.toBoolPoly R * p.2).sum =
        pathPoly R path ∧
      ∀ p ∈ collectNSTerms (R := R) path t,
        p.1 ∈ φ ∧
        (p.1.toBoolPoly R).totalDegree + p.2.totalDegree ≤ path.length + t.depth ∧
        (p.1.toBoolPoly R).support.card * p.2.support.card ≤ 2 ^ (path.length + t.depth)
  | .leaf c, path, hnodup, ⟨hcφ, hcnodup, hsub⟩ => by
    obtain ⟨hpoly, hlen⟩ := pathPoly_eq_toBoolPoly_mul (R := R) hnodup hcnodup hsub
    refine ⟨rfl, by simp [collectNSTerms, hpoly], ?_⟩
    intro p hp
    simp only [collectNSTerms, List.mem_singleton] at hp
    subst hp
    refine ⟨hcφ, ?_, ?_⟩
    · have h1 := Clause.totalDegree_toBoolPoly_le (R := R) c
      have h2 := totalDegree_pathPoly_le (R := R) (path.filter fun l => decide (l.negate ∉ c))
      simp only [DecisionTree.depth_leaf, add_zero]
      omega
    · have h1 := card_support_toBoolPoly_le (R := R) c
      have h2 := card_support_pathPoly_le (R := R) (path.filter fun l => decide (l.negate ∉ c))
      simp only [DecisionTree.depth_leaf, add_zero]
      calc (c.toBoolPoly R).support.card *
              (pathPoly R (path.filter fun l => decide (l.negate ∉ c))).support.card
          ≤ 2 ^ c.length * 2 ^ (path.filter fun l => decide (l.negate ∉ c)).length :=
            Nat.mul_le_mul h1 h2
        _ = 2 ^ (c.length + (path.filter fun l => decide (l.negate ∉ c)).length) :=
            (pow_add 2 _ _).symm
        _ = 2 ^ path.length := by rw [hlen]
  | .node v l r, path, hnodup, ⟨hv, hl, hr⟩ => by
    have hnodup_l : (((v, false) :: path).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hv, hnodup⟩
    have hnodup_r : (((v, true) :: path).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hv, hnodup⟩
    obtain ⟨hlenL, hsumL, hmemL⟩ := collectNSTerms_spec (R := R) l ((v, false) :: path) hnodup_l hl
    obtain ⟨hlenR, hsumR, hmemR⟩ := collectNSTerms_spec (R := R) r ((v, true) :: path) hnodup_r hr
    refine ⟨by simp [collectNSTerms, DecisionTree.leafCount, hlenL, hlenR], ?_, ?_⟩
    · simp only [collectNSTerms, List.map_append, List.sum_append, hsumL, hsumR, pathPoly,
        List.map_cons, List.prod_cons, Literal.truthPoly]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    · intro p hp
      simp only [collectNSTerms, List.mem_append] at hp
      have hdL : path.length + 1 + l.depth ≤ path.length + (DecisionTree.node v l r).depth := by
        simp only [DecisionTree.depth_node]; omega
      have hdR : path.length + 1 + r.depth ≤ path.length + (DecisionTree.node v l r).depth := by
        simp only [DecisionTree.depth_node]; omega
      rcases hp with hpL | hpR
      · obtain ⟨hφ, hdeg, hsupp⟩ := hmemL p hpL
        exact ⟨hφ, hdeg.trans (by simpa using hdL),
          hsupp.trans (Nat.pow_le_pow_right (by norm_num) (by simpa using hdL))⟩
      · obtain ⟨hφ, hdeg, hsupp⟩ := hmemR p hpR
        exact ⟨hφ, hdeg.trans (by simpa using hdR),
          hsupp.trans (Nat.pow_le_pow_right (by norm_num) (by simpa using hdR))⟩

/-- Every path-valid decision tree `t` for `φ` yields a Nullstellensatz refutation of
`φ.toBoolPolys R` of degree at most `t.depth` and monomial size at most
`t.leafCount * 2 ^ t.depth`. -/
theorem exists_ns_refutation_of_valid_decisionTree {V R : Type*} [CommRing R]
    {φ : CNF V} {t : DecisionTree V (Clause V)} (ht : IsValidNSDecisionTree φ [] t) :
    ∃ P : Fin (φ.toBoolPolys R).length → MvPolynomial V R,
      Cslib.Logic.PL.NS.IsProof (φ.toBoolPolys R) P 1 ∧
      Cslib.Logic.PL.NS.degree (φ.toBoolPolys R) P ≤ t.depth ∧
      Cslib.Logic.PL.NS.size (φ.toBoolPolys R) P ≤ t.leafCount * 2 ^ t.depth := by
  classical
  set terms := collectNSTerms (R := R) [] t
  obtain ⟨hlen, hsum, hmem⟩ := collectNSTerms_spec (R := R) t [] List.nodup_nil ht
  let F := φ.toBoolPolys R
  have hmemF : ∀ k : Fin terms.length, (terms.get k).1.toBoolPoly R ∈ F := fun k =>
    List.mem_map_of_mem (hmem (terms.get k) (List.get_mem terms k)).1
  choose idx hidx using fun k : Fin terms.length => List.get_of_mem (hmemF k)
  let fiber (i : Fin F.length) : Finset (Fin terms.length) :=
    Finset.univ.filter fun k => idx k = i
  let P (i : Fin F.length) : MvPolynomial V R := ∑ k ∈ fiber i, (terms.get k).2
  refine ⟨P, ?_, ?_, ?_⟩
  · change (∑ i : Fin F.length, F.get i * P i) = 1
    calc ∑ i : Fin F.length, F.get i * P i
        = ∑ i : Fin F.length, ∑ k ∈ fiber i, (terms.get k).1.toBoolPoly R * (terms.get k).2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [P, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← (Finset.mem_filter.mp hk).2, hidx k]
      _ = ∑ k : Fin terms.length, (terms.get k).1.toBoolPoly R * (terms.get k).2 :=
          Finset.sum_fiberwise _ _ _
      _ = (terms.map fun p => p.1.toBoolPoly R * p.2).sum := by
          have hsum_get : ∀ (l : List (Clause V × MvPolynomial V R))
              (g : Clause V × MvPolynomial V R → MvPolynomial V R),
              (∑ k : Fin l.length, g (l.get k)) = (l.map g).sum := by
            intro l g
            induction l with
            | nil => simp
            | cons a as ih =>
              change (∑ k : Fin (as.length + 1), g ((a :: as).get k)) = _
              rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
              congr 1
          exact hsum_get terms (fun p => p.1.toBoolPoly R * p.2)
      _ = 1 := by simpa [pathPoly] using hsum
  · rw [Cslib.Logic.PL.NS.degree_le_iff]
    intro i hi
    have hne : (fiber i).Nonempty := Finset.nonempty_of_ne_empty fun h => hi (by simp [P, h])
    obtain ⟨k, hk, hmax⟩ := (fiber i).exists_mem_eq_sup hne (fun u => (terms.get u).2.totalDegree)
    have hP : (P i).totalDegree ≤ (terms.get k).2.totalDegree :=
      (totalDegree_finsetSum (fiber i) (fun u => (terms.get u).2)).trans_eq hmax
    have hdeg := (hmem (terms.get k) (List.get_mem terms k)).2.1
    have hFi : F.get i = (terms.get k).1.toBoolPoly R := by
      rw [← (Finset.mem_filter.mp hk).2, hidx k]
    rw [hFi]
    simp only [List.length_nil, zero_add] at hdeg
    omega
  · calc Cslib.Logic.PL.NS.size F P
        = ∑ i : Fin F.length, (F.get i).support.card * (P i).support.card := rfl
      _ ≤ ∑ i : Fin F.length,
            (F.get i).support.card * ∑ k ∈ fiber i, (terms.get k).2.support.card := by
          refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
          have hsupp : (∑ k ∈ fiber i, (terms.get k).2).support ⊆
              (fiber i).biUnion fun k => (terms.get k).2.support := MvPolynomial.support_sum
          exact (Finset.card_le_card hsupp).trans Finset.card_biUnion_le
      _ = ∑ i : Fin F.length, ∑ k ∈ fiber i,
            ((terms.get k).1.toBoolPoly R).support.card * (terms.get k).2.support.card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← (Finset.mem_filter.mp hk).2, hidx k]
      _ = ∑ k : Fin terms.length,
            ((terms.get k).1.toBoolPoly R).support.card * (terms.get k).2.support.card :=
          Finset.sum_fiberwise _ _ _
      _ ≤ ∑ _k : Fin terms.length, 2 ^ t.depth := by
          refine Finset.sum_le_sum fun k _ => ?_
          simpa using (hmem (terms.get k) (List.get_mem terms k)).2.2
      _ = t.leafCount * 2 ^ t.depth := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          exact congrArg (· * 2 ^ t.depth) hlen

/-- Appending extra polynomial axioms preserves Nullstellensatz validity, monomial size, and
degree simultaneously. -/
theorem ns_append_right {V R : Type*} [CommSemiring R] {F G : List (MvPolynomial V R)}
    {P : Fin F.length → MvPolynomial V R} {q : MvPolynomial V R}
    (hP : Cslib.Logic.PL.NS.IsProof F P q) :
    ∃ Q : Fin (F ++ G).length → MvPolynomial V R,
      Cslib.Logic.PL.NS.IsProof (F ++ G) Q q ∧
      Cslib.Logic.PL.NS.size (F ++ G) Q = Cslib.Logic.PL.NS.size F P ∧
      Cslib.Logic.PL.NS.degree (F ++ G) Q = Cslib.Logic.PL.NS.degree F P := by
  let Q : Fin (F ++ G).length → MvPolynomial V R := fun i =>
    if hi : i.1 < F.length then P ⟨i.1, hi⟩ else 0
  let e : Fin (F.length + G.length) ≃ Fin (F ++ G).length := finCongr List.length_append.symm
  have hlt : ∀ j : Fin F.length, j.1 < (F ++ G).length := fun j =>
    Nat.lt_of_lt_of_le j.2 (by rw [List.length_append]; exact Nat.le_add_right _ _)
  have hsum_poly : ∀ (f : Fin (F ++ G).length → MvPolynomial V R),
      (∀ i, ¬ i.1 < F.length → f i = 0) →
      (∑ i : Fin (F ++ G).length, f i) = ∑ j : Fin F.length, f ⟨j.1, hlt j⟩ := by
    intro f hf
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hzero : (∑ i : Fin G.length, f (e (Fin.natAdd F.length i))) = 0 :=
      Finset.sum_eq_zero fun i _ => hf _ (by simp [e])
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by simp [e]))
  have hsum_nat : ∀ (f : Fin (F ++ G).length → ℕ),
      (∀ i, ¬ i.1 < F.length → f i = 0) →
      (∑ i : Fin (F ++ G).length, f i) = ∑ j : Fin F.length, f ⟨j.1, hlt j⟩ := by
    intro f hf
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hzero : (∑ i : Fin G.length, f (e (Fin.natAdd F.length i))) = 0 :=
      Finset.sum_eq_zero fun i _ => hf _ (by simp [e])
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by simp [e]))
  refine ⟨Q, ?_, ?_, ?_⟩
  · change (∑ i : Fin (F ++ G).length, (F ++ G).get i * Q i) = q
    rw [hsum_poly _ (fun i hi => by simp [Q, hi])]
    trans ∑ j : Fin F.length, F.get j * P j
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Q, j.2, List.get_eq_getElem, List.getElem_append_left]
    · exact hP
  · unfold Cslib.Logic.PL.NS.size
    rw [hsum_nat _ (fun i hi => by simp [Q, hi])]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Q, j.2, List.get_eq_getElem, List.getElem_append_left]
  · unfold Cslib.Logic.PL.NS.degree
    refine le_antisymm ?_ ?_
    · simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const]
      intro i m hm
      by_cases hi : i.1 < F.length
      · have hm' : m ∈ (P ⟨i.1, hi⟩).support := by simpa [Q, hi] using hm
        have hget : (F ++ G).get i = F.get ⟨i.1, hi⟩ := by
          simp [List.get_eq_getElem, List.getElem_append_left hi]
        rw [hget]
        exact Finset.le_sup_of_le (Finset.mem_univ ⟨i.1, hi⟩)
          (Finset.le_sup (f := fun m => (F.get ⟨i.1, hi⟩).totalDegree + m.degree) hm')
      · simp [Q, hi] at hm
    · simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const]
      intro j m hm
      let i : Fin (F ++ G).length := ⟨j.1, hlt j⟩
      have hm' : m ∈ (Q i).support := by simpa [Q, i, j.2] using hm
      have hget : (F ++ G).get i = F.get j := by
        simp [i, List.get_eq_getElem, List.getElem_append_left j.2]
      rw [← hget]
      exact Finset.le_sup_of_le (Finset.mem_univ i)
        (Finset.le_sup (f := fun m => ((F ++ G).get i).totalDegree + m.degree) hm')

end CslibFrontier.Logics.Propositional.NS

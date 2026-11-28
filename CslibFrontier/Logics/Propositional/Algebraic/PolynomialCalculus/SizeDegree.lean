module

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Calculus Size–Degree Tradeoff

This module formalizes the size–degree tradeoff for multilinear polynomial calculus refutations
over Boolean polynomial systems: any multilinear polynomial calculus refutation of a low-degree
system containing the Boolean axioms `x^2 - x` whose minimum refutation degree is `W` must have
size at least `exp ((W - k - 2)^2 / (4 * N))`, where `N` is the number of variables and `k` is
the maximum degree of the initial axioms.

## Main definitions

* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.restrictPoly`:
  Boolean restriction of a multivariate polynomial by substituting `0` or `1` for a variable.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.IsMultilinearProof`:
  polynomial calculus proofs whose lines contain only squarefree (multilinear) monomials.

## Main results

* `pc_refutableInDegree_of_restrict`:
  variable-restriction gluing lemma lifting degree-bounded refutations of `F|_{v = 0}` and
  `F|_{v = 1}` to a refutation of `F`.
* `pc_exp_le_of_multilinear_refutation`:
  exponential size lower bound from a polynomial calculus degree lower bound.
-/

public section

open MvPolynomial
open scoped Finset

namespace CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus

variable {σ K : Type*} [Field K]

private theorem totalDegree_X_le_one {σ' R : Type*} [CommSemiring R] (a : σ') :
    (X a : MvPolynomial σ' R).totalDegree ≤ 1 := by
  classical
  refine Finset.sup_le fun s hs => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hs
  split_ifs at hs with h
  · subst h; simp
  · exact (hs rfl).elim

/-- Substitute variable `v ↦ c` (`0` or `1`) in a multivariate polynomial `p`. -/
noncomputable def restrictPoly [DecidableEq σ] (v : σ) (b : Bool) (p : MvPolynomial σ K) :
    MvPolynomial σ K :=
  MvPolynomial.aeval (fun x => if x = v then (if b then 1 else 0) else X x) p

private theorem restrictPoly_monomial_one [DecidableEq σ] (v : σ) (b : Bool) (e : σ →₀ ℕ) :
    restrictPoly (K := K) v b (monomial e 1) =
      if (!b) && (v ∈ e.support) then 0 else monomial (e.erase v) 1 := by
  rw [MvPolynomial.monomial_eq, restrictPoly, map_mul, MvPolynomial.aeval_C, map_one, one_mul,
    Finsupp.prod, map_prod]
  cases b
  · simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hv
    · refine Finset.prod_eq_zero hv ?_
      rw [map_pow, MvPolynomial.aeval_X]
      simp [zero_pow (Finsupp.mem_support_iff.1 hv)]
    · have heq : e.erase v = e := by
        ext x; by_cases hx : x = v
        · subst hx; simp [Finsupp.notMem_support_iff.1 hv]
        · simp [hx]
      rw [heq, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne' : x ≠ v := fun h => hv (h ▸ hx)
      rw [map_pow, MvPolynomial.aeval_X]
      simp [hne']
  · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    have hsupp : (e.erase v).support = e.support.erase v := by
      ext x; simp [Finsupp.mem_support_iff]
    rw [hsupp]
    by_cases hv : v ∈ e.support
    · rw [← Finset.mul_prod_erase _ _ hv]
      have h1 : (MvPolynomial.aeval
          (fun x => if x = v then (1 : MvPolynomial σ K) else X x))
          (X v ^ e v : MvPolynomial σ K) = 1 := by
        rw [map_pow, MvPolynomial.aeval_X]
        simp
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne' : x ≠ v := (Finset.mem_erase.1 hx).1
      rw [map_pow, MvPolynomial.aeval_X]
      simp [hne']
    · rw [Finset.erase_eq_of_notMem hv]
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne' : x ≠ v := fun h => hv (h ▸ hx)
      rw [map_pow, MvPolynomial.aeval_X]
      simp [hne']

private theorem restrictPoly_monomial_zero [DecidableEq σ] (v : σ) (c : σ →₀ ℕ) (a : K) :
    restrictPoly v false (monomial c a) = if v ∈ c.support then 0 else monomial c a := by
  rw [show monomial c a = C a * monomial c 1 by rw [C_mul_monomial, mul_one],
    restrictPoly, map_mul, MvPolynomial.aeval_C]
  change C a * restrictPoly v false (monomial c 1) = _
  rw [restrictPoly_monomial_one]
  simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq]
  split_ifs with hv
  · simp
  · have heq : c.erase v = c := by
      ext x; by_cases hx : x = v
      · subst hx; simp [Finsupp.notMem_support_iff.1 hv]
      · simp [hx]
    rw [heq, C_mul_monomial, mul_one]

private theorem restrictPoly_support_card_large_zero [DecidableEq σ] (v : σ) (d : ℕ)
    (p : MvPolynomial σ K) :
    ((restrictPoly v false p).support.filter (fun c => d < c.degree)).card =
      (p.support.filter (fun c => d < c.degree ∧ v ∉ c.support)).card := by
  have hformula : restrictPoly v false p =
      ∑ c ∈ p.support, if v ∈ c.support then 0 else monomial c (p.coeff c) := by
    conv_lhs => rw [p.as_sum]
    rw [restrictPoly, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact restrictPoly_monomial_zero v c (p.coeff c)
  have hsupp : (restrictPoly v false p).support = p.support.filter (fun c => v ∉ c.support) := by
    ext c
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, hformula,
      MvPolynomial.coeff_sum]
    have hterm : ∀ e ∈ p.support,
        (if v ∈ e.support then (0 : MvPolynomial σ K) else monomial e (p.coeff e)).coeff c =
          if e = c ∧ v ∉ c.support then p.coeff c else 0 := fun e _ => by
      by_cases hv : v ∈ e.support <;> by_cases hec : e = c
      · subst hec; simp [hv]
      · simp [hv, hec]
      · subst hec; simp [hv]
      · simp [hv, hec, MvPolynomial.coeff_monomial]
    rw [Finset.sum_congr rfl hterm]
    by_cases hc : c ∈ p.support <;> by_cases hv : v ∈ c.support
    · simp [hv]
    · simp only [hv, not_false_eq_true, and_true, Finset.sum_ite_eq', hc, ↓reduceIte,
        MvPolynomial.mem_support_iff.1 hc, ne_eq, not_false_eq_true]
    · simp [hv]
    · have h0 : p.coeff c = 0 := MvPolynomial.notMem_support_iff.1 hc
      simp [hv, h0]
  rw [hsupp, Finset.filter_filter]
  congr 1; ext c; simp only [Finset.mem_filter]; tauto

private theorem restrictPoly_totalDegree_le [DecidableEq σ] (v : σ) (b : Bool)
    (p : MvPolynomial σ K) :
    (restrictPoly v b p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [restrictPoly, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun c hc => ?_)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ x ∈ c.support,
        (MvPolynomial.aeval (fun y => if y = v then (if b then (1 : MvPolynomial σ K) else 0)
          else X y) (X x ^ c x : MvPolynomial σ K)).totalDegree
      ≤ ∑ x ∈ c.support, c x := Finset.sum_le_sum fun x _ => by
        rw [map_pow, MvPolynomial.aeval_X]
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        split_ifs
        · simp
        · simp
        · exact (Nat.mul_le_mul_left _ (totalDegree_X_le_one _)).trans_eq (mul_one _)
    _ = c.degree := rfl
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hc

private theorem restrictPoly_support_card_large_le [DecidableEq σ] (v : σ) (b : Bool) (d : ℕ)
    (p : MvPolynomial σ K) :
    ((restrictPoly v b p).support.filter (fun c => d < c.degree)).card ≤
      (p.support.filter (fun c => d < c.degree)).card := by
  let proj : (σ →₀ ℕ) → (σ →₀ ℕ) := fun e => e.erase v
  have hsub : (restrictPoly v b p).support.filter (fun c => d < c.degree) ⊆
      (p.support.filter (fun e => d < e.degree)).image proj := by
    intro c hc
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hc
    obtain ⟨hcne, hcd⟩ := hc
    have hsum : restrictPoly v b p =
        ∑ e ∈ p.support, C (p.coeff e) * (restrictPoly v b (monomial e (1 : K))) := by
      conv_lhs => rw [p.as_sum]
      rw [restrictPoly, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [show monomial e (p.coeff e) = C (p.coeff e) * monomial e 1 by
        rw [C_mul_monomial, mul_one], map_mul, MvPolynomial.aeval_C]
      rfl
    rw [hsum, MvPolynomial.coeff_sum] at hcne
    obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcne
    rw [restrictPoly_monomial_one] at hne
    split_ifs at hne
    · simp at hne
    · rw [C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with hproj
      · subst hproj
        refine Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, ?_⟩, rfl⟩
        have hle : (e.erase v).degree ≤ e.degree := by
          rw [Finsupp.degree_apply, Finsupp.degree_apply]
          have : (e.erase v).support ⊆ e.support := fun x hx => by
            simp only [Finsupp.mem_support_iff, Finsupp.erase_apply] at hx ⊢
            split_ifs at hx <;> [exact (hx rfl).elim; exact hx]
          refine (Finset.sum_le_sum fun x _ => ?_).trans (Finset.sum_le_sum_of_subset this)
          simp only [Finsupp.erase_apply]
          split_ifs <;> omega
        omega
      · exact (hne rfl).elim
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem pc_isProof_restrict [DecidableEq σ] {F ls : List (MvPolynomial σ K)} (v : σ)
    (b : Bool) (h : Cslib.Logic.PL.PC.IsProof F ls) :
    Cslib.Logic.PL.PC.IsProof (F.map (restrictPoly v b)) (ls.map (restrictPoly v b)) := by
  induction h with
  | nil => exact .nil
  | mem _ hp ih => exact ih.mem (List.mem_map_of_mem hp)
  | linear a c _ hp hq ih =>
    simpa [restrictPoly, map_add, map_mul] using
      ih.linear a c (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
  | @mulVar _ p w _ hp ih =>
    by_cases hwv : w = v
    · subst hwv
      cases b
      · have h0 : restrictPoly w false (X w * p) = C 0 * restrictPoly w false p +
            C 0 * restrictPoly w false p := by
          simp [restrictPoly]
        rw [List.map_cons, h0]
        exact ih.linear 0 0 (List.mem_map_of_mem hp) (List.mem_map_of_mem hp)
      · have h1 : restrictPoly w true (X w * p) = C 1 * restrictPoly w true p +
            C 0 * restrictPoly w true p := by
          simp [restrictPoly]
        rw [List.map_cons, h1]
        exact ih.linear 1 0 (List.mem_map_of_mem hp) (List.mem_map_of_mem hp)
    · have hmul : restrictPoly v b (X w * p) = X w * restrictPoly v b p := by
        simp [restrictPoly, hwv]
      rw [List.map_cons, hmul]
      exact ih.mulVar w (List.mem_map_of_mem hp)

private theorem exists_mul_sub_restrictPoly [DecidableEq σ] (v : σ) (b : Bool)
    (p : MvPolynomial σ K) :
    ∃ q : MvPolynomial σ K,
      p - restrictPoly v b p = (if b then 1 - X v else X v) * q ∧
      (q ≠ 0 → q.totalDegree + 1 ≤ p.totalDegree) := by
  let termQ : (σ →₀ ℕ) → MvPolynomial σ K := fun c =>
    match c v with
    | 0 => 0
    | r + 1 =>
      if b then -(monomial (c.erase v) (p.coeff c) * ∑ j ∈ Finset.range (r + 1), X v ^ j)
      else monomial (c.erase v) (p.coeff c) * X v ^ r
  refine ⟨∑ c ∈ p.support, termQ c, ?_, ?_⟩
  · conv_lhs => rw [p.as_sum, restrictPoly, map_sum, ← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcsupp : c = c.erase v + Finsupp.single v (c v) := by
      ext x; by_cases hx : x = v <;> simp [hx]
    have hc : monomial c (p.coeff c) = monomial (c.erase v) (p.coeff c) * X v ^ (c v) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← hcsupp]
    have hrest : MvPolynomial.aeval (fun x => if x = v then (if b then 1 else 0) else X x)
        (monomial c (p.coeff c)) =
          monomial (c.erase v) (p.coeff c) * (if b then 1 else 0) ^ (c v) := by
      rw [hc, map_mul, map_pow, MvPolynomial.aeval_X]
      simp only [↓reduceIte]
      congr 1
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Finsupp.prod, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ v := fun h => by subst h; simp [Finsupp.mem_support_iff] at hx
      rw [map_pow, MvPolynomial.aeval_X]
      simp [hne]
    simp only [termQ]
    rw [hrest, hc]
    cases hr : c v with
    | zero => simp [hr]
    | succ r =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_pow (Nat.succ_ne_zero r), mul_zero,
          sub_zero, pow_succ]
        ring
      · simp only [↓reduceIte, one_pow, mul_one]
        have hgeom : (1 - X v : MvPolynomial σ K) * ∑ j ∈ Finset.range (r + 1), X v ^ j =
            1 - X v ^ (r + 1) := by
          simpa [mul_comm] using geom_sum_mul_neg (X v : MvPolynomial σ K) (r + 1)
        calc monomial (c.erase v) (p.coeff c) * X v ^ (r + 1) - monomial (c.erase v) (p.coeff c)
            = -(monomial (c.erase v) (p.coeff c) * (1 - X v ^ (r + 1))) := by ring
          _ = -(monomial (c.erase v) (p.coeff c) *
                ((1 - X v) * ∑ j ∈ Finset.range (r + 1), X v ^ j)) := by rw [hgeom]
          _ = (1 - X v) *
                -(monomial (c.erase v) (p.coeff c) * ∑ j ∈ Finset.range (r + 1), X v ^ j) := by
              ring
  · intro hne
    have hle : (∑ c ∈ p.support, termQ c).totalDegree ≤ p.totalDegree - 1 := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun c hc => ?_)
      simp only [termQ]
      cases hr : c v with
      | zero => simp
      | succ r =>
        have hdeg_c : (c.erase v).degree + (r + 1) = c.degree := by
          have hadd : c.erase v + Finsupp.single v (r + 1) = c := by
            ext x; by_cases hx : x = v <;> simp [hx, hr]
          conv_rhs => rw [← hadd]
          rw [map_add, Finsupp.degree_single]
        have hcle : c.degree ≤ p.totalDegree := MvPolynomial.le_totalDegree hc
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : (monomial (c.erase v) (p.coeff c) * X v ^ r).totalDegree ≤
              (c.erase v).degree + r := by
            refine (MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add (MvPolynomial.totalDegree_monomial_le _ _) ?_)
            exact (MvPolynomial.totalDegree_pow _ _).trans
              ((Nat.mul_le_mul_left _ (totalDegree_X_le_one _)).trans_eq (mul_one _))
          omega
        · simp only [↓reduceIte, MvPolynomial.totalDegree_neg]
          have h1 : (monomial (c.erase v) (p.coeff c) *
              ∑ j ∈ Finset.range (r + 1), X v ^ j).totalDegree ≤ (c.erase v).degree + r := by
            refine (MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add (MvPolynomial.totalDegree_monomial_le _ _) ?_)
            refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
            have hjr : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            exact (MvPolynomial.totalDegree_pow _ _).trans
              ((Nat.mul_le_mul_left _ (totalDegree_X_le_one _)).trans (by omega))
          omega
    have hppos : 1 ≤ p.totalDegree := by
      by_contra h0
      have hp0 : p.totalDegree = 0 := by omega
      apply hne
      refine Finset.sum_eq_zero fun c hc => ?_
      have hcd : c.degree = 0 := Nat.eq_zero_of_le_zero (hp0 ▸ MvPolynomial.le_totalDegree hc)
      have hc0 : c v = 0 := by
        have : c v ≤ c.degree := by
          by_cases hv : v ∈ c.support
          · exact Finset.single_le_sum (f := fun x => c x) (fun _ _ => Nat.zero_le _) hv
          · simp [Finsupp.notMem_support_iff.1 hv]
        omega
      simp [termQ, hc0]
    omega

private theorem exists_pc_mul_of_mem {F ls : List (MvPolynomial σ K)}
    (hls : Cslib.Logic.PL.PC.IsProof F ls) {g : MvPolynomial σ K} (hg : g ∈ ls)
    (q : MvPolynomial σ K) :
    ∃ ls', Cslib.Logic.PL.PC.IsProof F ls' ∧ q * g ∈ ls' ∧
      Cslib.Logic.PL.PC.degree ls' ≤ max (Cslib.Logic.PL.PC.degree ls)
        (q.totalDegree + g.totalDegree) := by
  classical
  have hmon : ∀ (c : σ →₀ ℕ),
      ∃ ls', Cslib.Logic.PL.PC.IsProof F ls' ∧ monomial c 1 * g ∈ ls' ∧
        Cslib.Logic.PL.PC.degree ls' ≤ max (Cslib.Logic.PL.PC.degree ls)
          (c.degree + g.totalDegree) := by
    intro c
    rw [← Finsupp.toMultiset_toFinsupp c]
    induction Finsupp.toMultiset c using Multiset.induction_on with
    | empty =>
      refine ⟨ls, hls, by simpa [Multiset.toFinsupp_zero] using hg, le_max_left _ _⟩
    | cons x s ih =>
      obtain ⟨ls₁, hls₁, hmem₁, hd₁⟩ := ih
      rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      have heq : monomial (Finsupp.single x 1 + s.toFinsupp) 1 * g =
          X x * (monomial s.toFinsupp 1 * g) := by
        rw [MvPolynomial.monomial_single_add, pow_one, mul_assoc]
      refine ⟨X x * (monomial s.toFinsupp 1 * g) :: ls₁, hls₁.mulVar x hmem₁,
        heq ▸ List.mem_cons_self, ?_⟩
      rw [Cslib.Logic.PL.PC.degree_cons, max_le_iff]
      refine ⟨?_, hd₁.trans (max_le_max_left _ (by
        rw [map_add, Finsupp.degree_single]; omega))⟩
      rw [← heq]
      refine ((MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add_right (MvPolynomial.totalDegree_monomial_le _ _) _)).trans
        (le_max_right _ _)
  by_cases hqg : q * g = 0
  · refine ⟨(C 0 * g + C 0 * g) :: ls, hls.linear 0 0 hg hg, by simp [hqg], ?_⟩
    simp [Cslib.Logic.PL.PC.degree_cons]
  · have hstep : ∀ s : Finset (σ →₀ ℕ), (∀ c ∈ s, c.degree ≤ q.totalDegree) →
        ∃ ls', Cslib.Logic.PL.PC.IsProof F ls' ∧
          (∑ c ∈ s, C (q.coeff c) * (monomial c 1 * g)) ∈ ls' ∧
          Cslib.Logic.PL.PC.degree ls' ≤ max (Cslib.Logic.PL.PC.degree ls)
            (q.totalDegree + g.totalDegree) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _
        refine ⟨(C 0 * g + C 0 * g) :: ls, hls.linear 0 0 hg hg, by simp, ?_⟩
        simp [Cslib.Logic.PL.PC.degree_cons]
      | @insert c s hcs ih =>
        intro hs
        obtain ⟨ls₁, hls₁, hmem₁, hd₁⟩ := ih fun d hd => hs d (Finset.mem_insert_of_mem hd)
        obtain ⟨ls₂, hls₂, hmem₂, hd₂⟩ := hmon c
        have hcdeg : c.degree ≤ q.totalDegree := hs c (Finset.mem_insert_self c s)
        have hd₂' : Cslib.Logic.PL.PC.degree ls₂ ≤
            max (Cslib.Logic.PL.PC.degree ls) (q.totalDegree + g.totalDegree) :=
          hd₂.trans (max_le_max_left _ (Nat.add_le_add_right hcdeg _))
        let sum' := C (q.coeff c) * (monomial c 1 * g) +
          ∑ d ∈ s, C (q.coeff d) * (monomial d 1 * g)
        have hpf_sum : Cslib.Logic.PL.PC.IsProof F (sum' :: (ls₂ ++ ls₁)) := by
          simpa [sum'] using (hls₂.append hls₁).linear (q.coeff c) 1
            (List.mem_append_left _ hmem₂) (List.mem_append_right _ hmem₁)
        refine ⟨sum' :: (ls₂ ++ ls₁), hpf_sum,
          by rw [Finset.sum_insert hcs]; exact List.mem_cons_self, ?_⟩
        rw [Cslib.Logic.PL.PC.degree_cons, max_le_iff]
        refine ⟨?_, ?_⟩
        · have h1 : (C (q.coeff c) * (monomial c 1 * g)).totalDegree ≤
              max (Cslib.Logic.PL.PC.degree ls) (q.totalDegree + g.totalDegree) :=
            (MvPolynomial.totalDegree_mul _ _).trans (by
              rw [MvPolynomial.totalDegree_C, zero_add]
              exact (Cslib.Logic.PL.PC.degree_le_iff.1 hd₂' _ hmem₂))
          have h2 : (∑ d ∈ s, C (q.coeff d) * (monomial d 1 * g)).totalDegree ≤
              max (Cslib.Logic.PL.PC.degree ls) (q.totalDegree + g.totalDegree) :=
            Cslib.Logic.PL.PC.degree_le_iff.1 hd₁ _ hmem₁
          exact (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)
        · exact Cslib.Logic.PL.PC.degree_le_iff.2 (List.forall_mem_append.2
            ⟨Cslib.Logic.PL.PC.degree_le_iff.1 hd₂', Cslib.Logic.PL.PC.degree_le_iff.1 hd₁⟩)
    obtain ⟨ls', hls', hmem', hd'⟩ := hstep q.support fun c hc => MvPolynomial.le_totalDegree hc
    have hsum_eq : ∑ c ∈ q.support, C (q.coeff c) * (monomial c 1 * g) = q * g := by
      conv_rhs => rw [q.as_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_assoc, C_mul_monomial, mul_one]
    exact ⟨ls', hls', hsum_eq ▸ hmem', hd'⟩

private theorem pc_degree_append (ls₁ ls₂ : List (MvPolynomial σ K)) :
    Cslib.Logic.PL.PC.degree (ls₁ ++ ls₂) =
      max (Cslib.Logic.PL.PC.degree ls₁) (Cslib.Logic.PL.PC.degree ls₂) := by
  induction ls₁ with
  | nil => simp
  | cons p ls₁ ih => simp [ih, max_assoc]

/-- Variable-restriction gluing lemma for polynomial calculus: if `F` contains `boolAxiom v`
and every input polynomial of `F` has degree at most `w` (with `1 ≤ w`), and if `F|_{v = false}`
is PC-refutable in degree `≤ w` while `F|_{v = true}` is PC-refutable in degree `≤ w + 1`, then
`F` is PC-refutable in degree `≤ w + 1`. -/
theorem pc_refutableInDegree_of_restrict [DecidableEq σ] {F : List (MvPolynomial σ K)}
    {v : σ} {w : ℕ}
    (hw1 : 1 ≤ w)
    (hbool : (Cslib.Logic.PL.Algebraic.boolAxiom v : MvPolynomial σ K) ∈ F)
    (hFdeg : ∀ f ∈ F, f.totalDegree ≤ w)
    (h0 : Cslib.Logic.PL.PC.RefutableInDegree (F.map (restrictPoly v false)) w)
    (h1 : Cslib.Logic.PL.PC.RefutableInDegree (F.map (restrictPoly v true)) (w + 1)) :
    Cslib.Logic.PL.PC.RefutableInDegree F (w + 1) := by
  have h1subX_deg : (1 - X v : MvPolynomial σ K).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le_one v))
  have hbool_deg : (Cslib.Logic.PL.Algebraic.boolAxiom v : MvPolynomial σ K).totalDegree ≤ 2 :=
    Cslib.Logic.PL.Algebraic.totalDegree_boolAxiom_le v
  obtain ⟨ls₀, hls₀, h1₀, hd₀⟩ := h0
  have hlift0 : ∀ p ∈ ls₀, ∃ ls', Cslib.Logic.PL.PC.IsProof F ls' ∧
      (1 - X v) * p ∈ ls' ∧ Cslib.Logic.PL.PC.degree ls' ≤ w + 1 := by
    have hdeg_all : ∀ p ∈ ls₀, p.totalDegree ≤ w := Cslib.Logic.PL.PC.degree_le_iff.1 hd₀
    clear h1₀ hd₀
    induction hls₀ with
    | nil => intro p hp; simp at hp
    | mem _ hf ih =>
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · obtain ⟨f, hfF, rfl⟩ := List.mem_map.1 hf
        obtain ⟨q, hqeq, hqdeg⟩ := exists_mul_sub_restrictPoly v false f
        simp only [Bool.false_eq_true, ↓reduceIte] at hqeq
        have hident : (1 - X v) * restrictPoly v false f =
            C 1 * ((1 - X v) * f) + C 1 * (q * Cslib.Logic.PL.Algebraic.boolAxiom v) := by
          have : restrictPoly v false f = f - X v * q := by linear_combination -hqeq
          rw [this, Cslib.Logic.PL.Algebraic.boolAxiom, map_one, one_mul, one_mul]
          ring
        have hfdeg : f.totalDegree ≤ w := hFdeg f hfF
        have hpf : Cslib.Logic.PL.PC.IsProof F [f] := Cslib.Logic.PL.PC.IsProof.nil.mem hfF
        obtain ⟨ls1, hls1, hmem1, hd1⟩ := exists_pc_mul_of_mem hpf List.mem_cons_self (1 - X v)
        have hd1' : Cslib.Logic.PL.PC.degree ls1 ≤ w + 1 := by
          refine hd1.trans (max_le ?_ ?_)
          · simp; omega
          · omega
        have hpbool : Cslib.Logic.PL.PC.IsProof F
            [Cslib.Logic.PL.Algebraic.boolAxiom v] := Cslib.Logic.PL.PC.IsProof.nil.mem hbool
        obtain ⟨ls2, hls2, hmem2, hd2⟩ := exists_pc_mul_of_mem hpbool List.mem_cons_self q
        have hd2' : Cslib.Logic.PL.PC.degree ls2 ≤ w + 1 := by
          refine hd2.trans (max_le ?_ ?_)
          · simp; omega
          · by_cases hq0 : q = 0
            · simp [hq0]; omega
            · have := hqdeg hq0; omega
        refine ⟨((1 - X v) * restrictPoly v false f) :: (ls1 ++ ls2),
          hident ▸ (hls1.append hls2).linear 1 1 (List.mem_append_left _ hmem1)
            (List.mem_append_right _ hmem2), List.mem_cons_self, ?_⟩
        rw [Cslib.Logic.PL.PC.degree_cons, pc_degree_append, max_le_iff, max_le_iff]
        refine ⟨?_, hd1', hd2'⟩
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          have := restrictPoly_totalDegree_le v false f; omega)
      · exact ih (fun x hx => hdeg_all x (List.mem_cons_of_mem _ hx)) p hp
    | @linear _ p q a b _ hp hq ih =>
      intro r hr
      have ih' := ih fun x hx => hdeg_all x (List.mem_cons_of_mem _ hx)
      rcases List.mem_cons.1 hr with rfl | hr
      · obtain ⟨ls1, hls1, hmem1, hd1⟩ := ih' p hp
        obtain ⟨ls2, hls2, hmem2, hd2⟩ := ih' q hq
        have heq : (1 - X v) * (C a * p + C b * q) =
            C a * ((1 - X v) * p) + C b * ((1 - X v) * q) := by ring
        refine ⟨((1 - X v) * (C a * p + C b * q)) :: (ls1 ++ ls2),
          heq ▸ (hls1.append hls2).linear a b (List.mem_append_left _ hmem1)
            (List.mem_append_right _ hmem2), List.mem_cons_self, ?_⟩
        rw [Cslib.Logic.PL.PC.degree_cons, pc_degree_append, max_le_iff, max_le_iff]
        refine ⟨?_, hd1, hd2⟩
        have hdeg_lin := hdeg_all _ List.mem_cons_self
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · exact ih' r hr
    | @mulVar _ p x _ hp ih =>
      intro r hr
      have ih' := ih fun y hy => hdeg_all y (List.mem_cons_of_mem _ hy)
      rcases List.mem_cons.1 hr with rfl | hr
      · obtain ⟨ls1, hls1, hmem1, hd1⟩ := ih' p hp
        have heq : (1 - X v) * (X x * p) = X x * ((1 - X v) * p) := by ring
        refine ⟨((1 - X v) * (X x * p)) :: ls1,
          heq ▸ hls1.mulVar x hmem1, List.mem_cons_self, ?_⟩
        rw [Cslib.Logic.PL.PC.degree_cons, max_le_iff]
        refine ⟨?_, hd1⟩
        have hdeg_mul := hdeg_all _ List.mem_cons_self
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · exact ih' r hr
  obtain ⟨ls_base, hls_base, hmem_base, hd_base⟩ := hlift0 1 h1₀
  rw [mul_one] at hmem_base
  obtain ⟨ls₁, hls₁, h1₁, hd₁⟩ := h1
  have hlift1 : ∀ p ∈ ls₁, ∃ ls', Cslib.Logic.PL.PC.IsProof F ls' ∧
      p ∈ ls' ∧ Cslib.Logic.PL.PC.degree ls' ≤ w + 1 := by
    have hdeg_all : ∀ p ∈ ls₁, p.totalDegree ≤ w + 1 := Cslib.Logic.PL.PC.degree_le_iff.1 hd₁
    clear h1₁ hd₁
    induction hls₁ with
    | nil => intro p hp; simp at hp
    | mem _ hf ih =>
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · obtain ⟨f, hfF, rfl⟩ := List.mem_map.1 hf
        obtain ⟨q, hqeq, hqdeg⟩ := exists_mul_sub_restrictPoly v true f
        simp only [↓reduceIte] at hqeq
        have hident : restrictPoly v true f = C 1 * f + C (-1) * (q * (1 - X v)) := by
          rw [map_one, one_mul, map_neg, map_one]
          linear_combination -hqeq
        obtain ⟨lsq, hlsq, hmemq, hdq⟩ := exists_pc_mul_of_mem hls_base hmem_base q
        have hfdeg : f.totalDegree ≤ w := hFdeg f hfF
        have hdq' : Cslib.Logic.PL.PC.degree lsq ≤ w + 1 := by
          refine hdq.trans (max_le hd_base ?_)
          by_cases hq0 : q = 0
          · simp [hq0]; omega
          · have := hqdeg hq0; omega
        let lsf := f :: lsq
        have hlsf : Cslib.Logic.PL.PC.IsProof F lsf := hlsq.mem hfF
        refine ⟨restrictPoly v true f :: lsf,
          hident ▸ hlsf.linear 1 (-1) List.mem_cons_self (List.mem_cons_of_mem _ hmemq),
          List.mem_cons_self, ?_⟩
        rw [Cslib.Logic.PL.PC.degree_cons, Cslib.Logic.PL.PC.degree_cons, max_le_iff, max_le_iff]
        refine ⟨(restrictPoly_totalDegree_le v true f).trans (by omega), by omega, hdq'⟩
      · exact ih (fun x hx => hdeg_all x (List.mem_cons_of_mem _ hx)) p hp
    | @linear _ p q a b _ hp hq ih =>
      intro r hr
      have ih' := ih fun x hx => hdeg_all x (List.mem_cons_of_mem _ hx)
      rcases List.mem_cons.1 hr with rfl | hr
      · obtain ⟨lsA, hlsA, hmemA, hdA⟩ := ih' p hp
        obtain ⟨lsB, hlsB, hmemB, hdB⟩ := ih' q hq
        refine ⟨(C a * p + C b * q) :: (lsA ++ lsB),
          (hlsA.append hlsB).linear a b (List.mem_append_left _ hmemA)
            (List.mem_append_right _ hmemB), List.mem_cons_self, ?_⟩
        rw [Cslib.Logic.PL.PC.degree_cons, pc_degree_append, max_le_iff, max_le_iff]
        exact ⟨hdeg_all _ List.mem_cons_self, hdA, hdB⟩
      · exact ih' r hr
    | @mulVar _ p x _ hp ih =>
      intro r hr
      have ih' := ih fun y hy => hdeg_all y (List.mem_cons_of_mem _ hy)
      rcases List.mem_cons.1 hr with rfl | hr
      · obtain ⟨lsA, hlsA, hmemA, hdA⟩ := ih' p hp
        refine ⟨(X x * p) :: lsA, hlsA.mulVar x hmemA, List.mem_cons_self, ?_⟩
        rw [Cslib.Logic.PL.PC.degree_cons, max_le_iff]
        exact ⟨hdeg_all _ List.mem_cons_self, hdA⟩
      · exact ih' r hr
  obtain ⟨ls', hls', h1', hd'⟩ := hlift1 1 h1₁
  exact ⟨ls', hls', h1', hd'⟩

private def countLargeMonomials (d : ℕ) (ls : List (MvPolynomial σ K)) : ℕ :=
  (ls.map fun p => (p.support.filter fun c => d < c.degree).card).sum

private theorem countLargeMonomials_le_size (d : ℕ) (ls : List (MvPolynomial σ K)) :
    countLargeMonomials d ls ≤ Cslib.Logic.PL.PC.size ls := by
  induction ls with
  | nil => simp [countLargeMonomials]
  | cons p ls ih =>
    simp only [countLargeMonomials, List.map_cons, List.sum_cons, Cslib.Logic.PL.PC.size_cons]
    exact Nat.add_le_add (Finset.card_filter_le _ _) ih

private theorem countLargeMonomials_eq_zero_imp_degree_le {d : ℕ} {ls : List (MvPolynomial σ K)}
    (h : countLargeMonomials d ls = 0) : Cslib.Logic.PL.PC.degree ls ≤ d := by
  rw [Cslib.Logic.PL.PC.degree_le_iff]
  intro p hp
  have h0 : (p.support.filter fun c => d < c.degree).card = 0 := by
    induction ls with
    | nil => simp at hp
    | cons q ls ih =>
      simp only [countLargeMonomials, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h.1
      · exact ih h.2 hp
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun c hc => ?_
  by_contra hgt
  push Not at hgt
  have hmem : c ∈ p.support.filter fun c => d < c.degree := Finset.mem_filter.2 ⟨hc, hgt⟩
  have hpos := Finset.card_pos.2 ⟨c, hmem⟩
  omega

private theorem multilinear_support_card_eq_degree {c : σ →₀ ℕ} (hml : ∀ x, c x ≤ 1) :
    c.support.card = c.degree := by
  calc c.support.card = ∑ _x ∈ c.support, 1 := by simp
    _ = ∑ x ∈ c.support, c x := Finset.sum_congr rfl fun x hx => by
        have hpos : 0 < c x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hx)
        have hle : c x ≤ 1 := hml x
        omega
    _ = c.degree := (Finsupp.degree_apply c).symm

/-- A multilinear (squarefree) polynomial calculus proof: a valid PC proof in which every monomial
appearing in every line has exponent at most `1` in each variable. -/
def IsMultilinearProof (F ls : List (MvPolynomial σ K)) : Prop :=
  Cslib.Logic.PL.PC.IsProof F ls ∧ ∀ p ∈ ls, ∀ c ∈ p.support, ∀ x, c x ≤ 1

private theorem exists_var_many_large_monomials [DecidableEq σ] (U : Finset σ) (d : ℕ)
    (ls : List (MvPolynomial σ K))
    (hU : ∀ p ∈ ls, ∀ c ∈ p.support, c.support ⊆ U)
    (hml : ∀ p ∈ ls, ∀ c ∈ p.support, ∀ x, c x ≤ 1)
    (hpos : 0 < countLargeMonomials d ls) :
    ∃ v ∈ U, d * countLargeMonomials d ls <
      ((ls.map fun p => (p.support.filter fun c => d < c.degree ∧ v ∈ c.support).card).sum) *
        U.card := by
  classical
  have hdouble : ∑ v ∈ U,
      (ls.map fun p => (p.support.filter fun c => d < c.degree ∧ v ∈ c.support).card).sum =
      (ls.map fun p => ∑ c ∈ p.support.filter (fun c => d < c.degree), c.degree).sum := by
    clear hpos
    induction ls with
    | nil => simp
    | cons p ls ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [ih (fun q hq => hU q (List.mem_cons_of_mem _ hq))
        (fun q hq => hml q (List.mem_cons_of_mem _ hq))]
      congr 1
      have hp : ∑ v ∈ U, (p.support.filter fun c => d < c.degree ∧ v ∈ c.support).card =
          ∑ c ∈ p.support.filter (fun c => d < c.degree),
            (U.filter fun v => v ∈ c.support).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hcd : d < c.degree <;> simp [hcd]
      rw [hp]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcsupp : c ∈ p.support := (Finset.mem_filter.1 hc).1
      have hsub : c.support ⊆ U := hU p List.mem_cons_self c hcsupp
      have hfilt : U.filter (fun v => v ∈ c.support) = c.support := by
        ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
      rw [hfilt, multilinear_support_card_eq_degree (hml p List.mem_cons_self c hcsupp)]
  have hge : (d + 1) * countLargeMonomials d ls ≤
      (ls.map fun p => ∑ c ∈ p.support.filter (fun c => d < c.degree), c.degree).sum := by
    clear hdouble hU hml hpos
    induction ls with
    | nil => simp [countLargeMonomials]
    | cons p ls ih =>
      simp only [countLargeMonomials, List.map_cons, List.sum_cons, mul_add]
      refine Nat.add_le_add ?_ ih
      calc (d + 1) * (p.support.filter fun c => d < c.degree).card
          = ∑ _c ∈ p.support.filter (fun c => d < c.degree), (d + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ p.support.filter (fun c => d < c.degree), c.degree :=
            Finset.sum_le_sum fun c hc => (Finset.mem_filter.1 hc).2
  by_contra! hle
  have hUpos : 0 < U.card := by
    by_contra hU0
    have hUe : U = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [hUe, Finset.sum_empty] at hdouble
    have := hge.trans_eq hdouble.symm
    nlinarith
  have hsum_le : ∑ v ∈ U,
      (ls.map fun p => (p.support.filter fun c => d < c.degree ∧ v ∈ c.support).card).sum * U.card ≤
      U.card * (d * countLargeMonomials d ls) := by
    calc _ ≤ ∑ _v ∈ U, d * countLargeMonomials d ls := Finset.sum_le_sum hle
      _ = U.card * (d * countLargeMonomials d ls) := by rw [Finset.sum_const, smul_eq_mul]
  rw [← Finset.sum_mul, hdouble] at hsum_le
  have h1 := (Nat.mul_le_mul_right U.card hge).trans hsum_le
  nlinarith

private theorem pc_refutableInDegree_of_countLarge (N d k : ℕ) (hk1 : 1 ≤ k) :
    ∀ (n : ℕ) (U : Finset σ) (F ls : List (MvPolynomial σ K)) (b : ℕ),
      U.card ≤ n → n ≤ N →
      (∀ v ∈ U, (Cslib.Logic.PL.Algebraic.boolAxiom v : MvPolynomial σ K) ∈ F) →
      (∀ f ∈ F, f.totalDegree ≤ k) →
      (∀ p ∈ ls, ∀ c ∈ p.support, c.support ⊆ U) →
      (∀ p ∈ ls, ∀ c ∈ p.support, ∀ x, c x ≤ 1) →
      Cslib.Logic.PL.PC.IsProof F ls → 1 ∈ ls →
      countLargeMonomials d ls * (N - d) ^ b < N ^ b →
      Cslib.Logic.PL.PC.RefutableInDegree F (max d k + b) := by
  classical
  intro n
  induction n with
  | zero =>
    intro U F ls b hU _ _ _ hsupp _ hls h1 _
    have hUe : U = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hU)
    refine ⟨ls, hls, h1, Cslib.Logic.PL.PC.degree_le_iff.2 fun p hp => ?_⟩
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun c hc => ?_
    have hc0 : c.support = ∅ := Finset.subset_empty.1 (hUe ▸ hsupp p hp c hc)
    rw [Finsupp.sum, hc0, Finset.sum_empty]
    exact Nat.zero_le _
  | succ n ih =>
    intro U F ls b hU hnN hbool hFdeg hsupp hml hls h1 hcnt
    rcases Nat.eq_zero_or_pos (countLargeMonomials d ls) with h0 | hpos
    · exact ⟨ls, hls, h1, (countLargeMonomials_eq_zero_imp_degree_le h0).trans (by omega)⟩
    · obtain ⟨v, hvU, hmany⟩ := exists_var_many_large_monomials U d ls hsupp hml hpos
      have hUleN : U.card ≤ N := hU.trans hnN
      have hdN : d < N := by
        have hlt : d * countLargeMonomials d ls < countLargeMonomials d ls * U.card := by
          refine lt_of_lt_of_le hmany (Nat.mul_le_mul_right _ ?_)
          clear hmany hcnt hbool hFdeg hsupp hml hls h1 hpos
          induction ls with
          | nil => simp [countLargeMonomials]
          | cons p ls ihls =>
            simp only [countLargeMonomials, List.map_cons, List.sum_cons]
            refine Nat.add_le_add ?_ ihls
            exact Finset.card_le_card fun c hc => Finset.mem_filter.2
              ⟨(Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2.1⟩
        nlinarith
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := b) fun hb => by
        simp only [hb, pow_zero, mul_one, Nat.lt_one_iff] at hcnt
        omega
      let U' : Finset σ := U.erase v
      have hU'card : U'.card ≤ n := by
        have hEq : U'.card = U.card - 1 := Finset.card_erase_of_mem hvU
        omega
      have hbool' : ∀ (bval : Bool), ∀ w ∈ U',
          (Cslib.Logic.PL.Algebraic.boolAxiom w : MvPolynomial σ K) ∈
            F.map (restrictPoly v bval) := fun bval w hw => by
        have hwv : w ≠ v := (Finset.mem_erase.1 hw).1
        have hwU : w ∈ U := (Finset.mem_erase.1 hw).2
        refine List.mem_map.2 ⟨Cslib.Logic.PL.Algebraic.boolAxiom w, hbool w hwU, ?_⟩
        simp [Cslib.Logic.PL.Algebraic.boolAxiom, restrictPoly, hwv]
      have hFdeg' : ∀ (bval : Bool), ∀ f ∈ F.map (restrictPoly v bval), f.totalDegree ≤ k := by
        intro bval f hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        exact (restrictPoly_totalDegree_le v bval g).trans (hFdeg g hg)
      have h1' : ∀ (bval : Bool), (1 : MvPolynomial σ K) ∈ ls.map (restrictPoly v bval) :=
        fun bval => List.mem_map.2 ⟨1, h1, by simp [restrictPoly]⟩
      have hsupp_ml' : ∀ (bval : Bool), ∀ p ∈ ls.map (restrictPoly v bval), ∀ c ∈ p.support,
          c.support ⊆ U' ∧ ∀ x, c x ≤ 1 := by
        intro bval p hp c hc
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have hcne := MvPolynomial.mem_support_iff.1 hc
        have hsum : restrictPoly v bval q =
            ∑ e ∈ q.support, C (q.coeff e) * restrictPoly v bval (monomial e (1 : K)) := by
          conv_lhs => rw [q.as_sum]
          rw [restrictPoly, map_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [show monomial e (q.coeff e) = C (q.coeff e) * monomial e 1 by
            rw [C_mul_monomial, mul_one], map_mul, MvPolynomial.aeval_C]
          rfl
        rw [hsum, MvPolynomial.coeff_sum] at hcne
        obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcne
        rw [restrictPoly_monomial_one] at hne
        split_ifs at hne
        · simp at hne
        · rw [C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne
          split_ifs at hne with hec
          · subst hec
            constructor
            · intro x hx
              simp only [Finsupp.mem_support_iff, Finsupp.erase_apply] at hx
              split_ifs at hx with hxv
              · exact (hx rfl).elim
              · exact Finset.mem_erase.2 ⟨hxv, hsupp q hq e he (Finsupp.mem_support_iff.2 hx)⟩
            · intro x
              simp only [Finsupp.erase_apply]
              split_ifs
              · exact Nat.zero_le 1
              · exact hml q hq e he x
          · exact (hne rfl).elim
      have hcnt0 : countLargeMonomials d (ls.map (restrictPoly v false)) * N <
          countLargeMonomials d ls * (N - d) := by
        have hsplit : countLargeMonomials d (ls.map (restrictPoly v false)) +
            (ls.map fun p => (p.support.filter fun c => d < c.degree ∧ v ∈ c.support).card).sum =
            countLargeMonomials d ls := by
          clear hmany hcnt hbool hFdeg hsupp hml hls h1 hbool' hFdeg' h1' hsupp_ml' hpos
          induction ls with
          | nil => simp [countLargeMonomials]
          | cons p ls ihls =>
            simp only [countLargeMonomials, List.map_cons, List.sum_cons]
            rw [restrictPoly_support_card_large_zero]
            have hpart : (p.support.filter fun c => d < c.degree ∧ v ∉ c.support).card +
                (p.support.filter fun c => d < c.degree ∧ v ∈ c.support).card =
                (p.support.filter fun c => d < c.degree).card := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext c; simp only [Finset.mem_union, Finset.mem_filter]; tauto
              · rw [Finset.disjoint_left]; intro c h1 h2
                exact (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2.2
            unfold countLargeMonomials at ihls
            omega
        have hmanyN : d * countLargeMonomials d ls <
            (ls.map fun p => (p.support.filter fun c => d < c.degree ∧ v ∈ c.support).card).sum *
              N := lt_of_lt_of_le hmany (Nat.mul_le_mul_left _ hUleN)
        rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
        nlinarith
      have hdeg0 : Cslib.Logic.PL.PC.RefutableInDegree (F.map (restrictPoly v false))
          (max d k + b) := by
        refine ih U' _ _ b hU'card (by omega) (hbool' false) (hFdeg' false)
          (fun p hp c hc => (hsupp_ml' false p hp c hc).1)
          (fun p hp c hc => (hsupp_ml' false p hp c hc).2)
          (pc_isProof_restrict v false hls) (h1' false) ?_
        refine Nat.lt_of_mul_lt_mul_right (a := N) ?_
        rw [pow_succ, pow_succ] at hcnt
        have h1 := Nat.mul_lt_mul_of_pos_right hcnt0 (Nat.pow_pos (n := b) (by omega : 0 < N - d))
        linarith
      have hcnt1 : countLargeMonomials d (ls.map (restrictPoly v true)) ≤
          countLargeMonomials d ls := by
        clear hmany hcnt hbool hFdeg hsupp hml hls h1 hbool' hFdeg' h1' hsupp_ml' hcnt0 hdeg0 hpos
        induction ls with
        | nil => simp [countLargeMonomials]
        | cons p ls ihls =>
          simp only [countLargeMonomials, List.map_cons, List.sum_cons]
          exact Nat.add_le_add (restrictPoly_support_card_large_le v true d p) ihls
      have hdeg1 : Cslib.Logic.PL.PC.RefutableInDegree (F.map (restrictPoly v true))
          (max d k + (b + 1)) :=
        ih U' _ _ (b + 1) hU'card (by omega) (hbool' true) (hFdeg' true)
          (fun p hp c hc => (hsupp_ml' true p hp c hc).1)
          (fun p hp c hc => (hsupp_ml' true p hp c hc).2)
          (pc_isProof_restrict v true hls) (h1' true)
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ hcnt1) hcnt)
      have hres := pc_refutableInDegree_of_restrict (w := max d k + b) (by omega)
        (hbool v hvU) (fun f hf => (hFdeg f hf).trans (by omega)) hdeg0
        (by simpa [Nat.add_assoc] using hdeg1)
      simpa [Nat.add_assoc] using hres

private theorem card_support_le_pc_size {p : MvPolynomial σ K} {ls : List (MvPolynomial σ K)}
    (hp : p ∈ ls) : p.support.card ≤ Cslib.Logic.PL.PC.size ls := by
  induction ls with
  | nil => simp at hp
  | cons q ls ih =>
    rw [Cslib.Logic.PL.PC.size_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Nat.le_add_right _ _
    · exact (ih hp).trans (Nat.le_add_left _ _)

private theorem card_support_add_le_pc_size {p q : MvPolynomial σ K}
    {ls : List (MvPolynomial σ K)} (hp : p ∈ ls) (hq : q ∈ ls) (hne : p ≠ q) :
    p.support.card + q.support.card ≤ Cslib.Logic.PL.PC.size ls := by
  induction ls with
  | nil => simp at hp
  | cons r ls ih =>
    rw [Cslib.Logic.PL.PC.size_cons]
    rcases List.mem_cons.1 hp with rfl | hp'
    · rcases List.mem_cons.1 hq with hEq | hq'
      · exact (hne hEq.symm).elim
      · exact Nat.add_le_add_left (card_support_le_pc_size hq') _
    · rcases List.mem_cons.1 hq with rfl | hq'
      · rw [add_comm]; exact Nat.add_le_add_left (card_support_le_pc_size hp') _
      · exact (ih hp' hq').trans (Nat.le_add_left _ _)

/-- Polynomial calculus size–degree tradeoff: if `F` over `N` variables contains all Boolean
axioms and has initial degree at most `k ≥ 1`, and every PC refutation of `F` requires degree at
least `W ≥ k + 2`, then every multilinear PC refutation of `F` has size at least
`exp ((W - k - 2)^2 / (4 * N))`. -/
theorem pc_exp_le_of_multilinear_refutation [Fintype σ] {k W : ℕ}
    {F ls : List (MvPolynomial σ K)} (hk1 : 1 ≤ k)
    (hbool : ∀ v : σ, (Cslib.Logic.PL.Algebraic.boolAxiom v : MvPolynomial σ K) ∈ F)
    (hFdeg : ∀ f ∈ F, f.totalDegree ≤ k)
    (hW : ∀ d, Cslib.Logic.PL.PC.RefutableInDegree F d → W ≤ d)
    (hkW : k + 2 ≤ W)
    (hls : IsMultilinearProof F ls) (h1 : 1 ∈ ls) :
    Real.exp (((W : ℝ) - k - 2) ^ 2 / (4 * (Fintype.card σ : ℝ))) ≤
      (Cslib.Logic.PL.PC.size ls : ℝ) := by
  classical
  set N := Fintype.card σ
  set s := Cslib.Logic.PL.PC.size ls
  have hs1 : (1 : ℝ) ≤ s := by
    have h1card : (1 : MvPolynomial σ K).support.card = 1 := by simp
    exact_mod_cast (h1card ▸ card_support_le_pc_size h1)
  have hex : ∃ w : ℕ, Cslib.Logic.PL.PC.RefutableInDegree F w ∧
      (w : ℝ) ≤ k + 2 * Real.sqrt ((N : ℝ) * Real.log s) + 2 := by
    have hL : 0 ≤ (N : ℝ) * Real.log s := by
      have := Real.log_nonneg hs1; positivity
    by_cases htriv : N = 0 ∨ s ≤ 1
    · refine ⟨max 0 k + 0, ?_, by
        simp only [Nat.zero_max, add_zero]
        linarith [Real.sqrt_nonneg ((N : ℝ) * Real.log s)]⟩
      rcases htriv with hN0 | hsle
      · have hUempty : (Finset.univ : Finset σ) = ∅ := Finset.card_eq_zero.1 hN0
        refine ⟨ls, hls.1, h1, Cslib.Logic.PL.PC.degree_le_iff.2 fun p hp => ?_⟩
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun c _ => ?_
        have : c.support = ∅ := Finset.subset_empty.1 (hUempty ▸ Finset.subset_univ _)
        rw [Finsupp.sum, this, Finset.sum_empty]; omega
      · refine ⟨ls, hls.1, h1, Cslib.Logic.PL.PC.degree_le_iff.2 fun p hp => ?_⟩
        by_cases hp1 : p = 1
        · simp [hp1]
        · have hsum_ge := card_support_add_le_pc_size hp h1 hp1
          have h1c : (1 : MvPolynomial σ K).support.card = 1 := by simp
          have hp0 : p = 0 := MvPolynomial.support_eq_empty.1 (Finset.card_eq_zero.1 (by omega))
          simp [hp0]
    push Not at htriv
    obtain ⟨hN0, hsgt1⟩ := htriv
    set L := (N : ℝ) * Real.log s
    have hLpos : 0 < L := by
      have : 0 < Real.log s := Real.log_pos (by exact_mod_cast hsgt1)
      positivity
    set d := ⌈Real.sqrt L⌉₊
    set b := ⌊L / d⌋₊ + 1
    have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
    have hdpos : (0 : ℝ) < d := hsqrt.trans_le (Nat.le_ceil _)
    have hLd : L / d ≤ Real.sqrt L := by
      rw [div_le_iff₀ hdpos]
      calc L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hLpos.le).symm
        _ ≤ Real.sqrt L * d := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hsqrt.le
    have hsdb : s * (N - d) ^ b < N ^ b := by
      rcases le_or_gt N d with hdN | hdN
      · rw [Nat.sub_eq_zero_of_le hdN, zero_pow (by omega), mul_zero]
        positivity
      have hN' : (0 : ℝ) < N := by positivity
      have hdb : L < d * b := by
        rw [← div_lt_iff₀' hdpos]
        exact_mod_cast Nat.lt_floor_add_one (L / d)
      have h1_eq : ((N - d : ℕ) : ℝ) = N * (1 - d / N) := by
        rw [Nat.cast_sub hdN.le]; field_simp
      have hx0 : 0 ≤ 1 - (d : ℝ) / N := by
        rw [sub_nonneg, div_le_one hN']; exact_mod_cast hdN.le
      have hx1 : 1 - (d : ℝ) / N ≤ Real.exp (-((d : ℝ) / N)) := by
        linarith [Real.add_one_le_exp (-((d : ℝ) / N))]
      have hexp : ((N - d : ℕ) : ℝ) ^ b ≤ (N : ℝ) ^ b * Real.exp (b * -((d : ℝ) / N)) := by
        rw [h1_eq, mul_pow, Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx1 b) (by positivity)
      have hlt : (s : ℝ) * Real.exp (b * -((d : ℝ) / N)) < 1 := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < s), ← Real.exp_add, Real.exp_lt_one_iff]
        have : Real.log s < d * b / N := by rw [lt_div_iff₀ hN']; linarith
        have h2 : (b : ℝ) * -((d : ℝ) / N) = -(d * b / N) := by ring
        linarith
      have : (s : ℝ) * ((N - d : ℕ) : ℝ) ^ b < (N : ℝ) ^ b := by
        calc (s : ℝ) * ((N - d : ℕ) : ℝ) ^ b
            ≤ s * ((N : ℝ) ^ b * Real.exp (b * -((d : ℝ) / N))) := by gcongr
          _ = (N : ℝ) ^ b * (s * Real.exp (b * -((d : ℝ) / N))) := by ring
          _ < (N : ℝ) ^ b * 1 := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = (N : ℝ) ^ b := mul_one _
      exact_mod_cast this
    have hcnt_lt : countLargeMonomials d ls * (N - d) ^ b < N ^ b :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (countLargeMonomials_le_size d ls)) hsdb
    refine ⟨max d k + b, pc_refutableInDegree_of_countLarge N d k hk1 N Finset.univ F ls b
      le_rfl le_rfl (fun v _ => hbool v) hFdeg (fun _ _ _ _ => Finset.subset_univ _)
      hls.2 hls.1 h1 hcnt_lt, ?_⟩
    have hd' : (d : ℝ) ≤ Real.sqrt L + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg L)).le
    have hb' : (b : ℝ) ≤ Real.sqrt L + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [(Nat.floor_le (div_nonneg hLpos.le hdpos.le)).trans hLd]
    have hmax : ((max d k + b : ℕ) : ℝ) ≤ d + k + b := by
      push_cast
      have := max_le_add_of_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) k)
      linarith
    linarith
  obtain ⟨w, hw, hwle⟩ := hex
  have he : (W : ℝ) ≤ w := by exact_mod_cast hW w hw
  have hkW' : (k : ℝ) + 2 ≤ W := by exact_mod_cast hkW
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · simp [hN0, hs1]
  rw [← Real.exp_log (by linarith : (0 : ℝ) < s), Real.exp_le_exp,
    div_le_iff₀ (by positivity)]
  have hx : (W : ℝ) - k - 2 ≤ 2 * Real.sqrt ((N : ℝ) * Real.log s) := by linarith
  have hsq := pow_le_pow_left₀ (by linarith) hx 2
  rw [mul_pow, Real.sq_sqrt (by have := Real.log_nonneg hs1; positivity)] at hsq
  nlinarith

end CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus

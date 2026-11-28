/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.SheraliAdams.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Pigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin
public import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.Data.Finset.SymmDiff
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Logics.Propositional.Resolution.Proof
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherali–Adams size–degree tradeoffs and lift-and-project rank lower bounds

This module establishes the **size–degree tradeoff** for static Sherali–Adams refutations of
propositional formulas in conjunctive normal form, together with concrete lift-and-project rank
lower bounds, a Sum-of-Squares versus Sherali–Adams degree separation, and an unconditional
exponential Sherali–Adams size lower bound.

## Size–degree tradeoff

For a CNF formula `φ` over at most `N` variables, fixing a single variable `v` lifts degree bounds
asynchronously (`RefutableInDegree.of_restrict`): if `φ.restrict v (!β)` has a degree-`w`
Sherali–Adams refutation and `φ.restrict v β` has a degree-`(w + 1)` Sherali–Adams refutation,
then `φ` itself has a degree-`(w + 1)` Sherali–Adams refutation. Unlike resolution, no upper bound
on clause width is needed because every clause inequality in `SOS.Psatz.cnfIneqs φ` is affine.

Combining this restriction lifting lemma with double counting over high-degree conical juntas
yields the **Sherali–Adams size–degree tradeoff**:
* If `φ` has at most `N` variables and a Sherali–Adams refutation with at most `s` conical-junta
  terms (`RefutableInSize`), then `φ` has a Sherali–Adams refutation of degree `w` with
  `w ≤ 2 √(2 N log s) + 3` (`exists_refutableInDegree_le_of_refutableInSize`).
* Equivalently, if every Sherali–Adams refutation of `φ` has degree at least `D ≥ 3` (with
  `N > 0`), then every Sherali–Adams refutation of `φ` has at least `exp ((D - 3)² / (8 N))`
  conical-junta terms (`exp_le_of_refutableInSize`).

## Concrete rank lower bounds, separation, and exponential size lower bounds

* **Pigeonhole principle**: uniform random partial matchings on at most `n` pigeons define an
  `n`-wise locally consistent distribution family `pigeonholeLocalDistFamily m n` over any strictly
  ordered field, producing a degree-`(n - 1)` Sherali–Adams pseudo-expectation for `PHP^m_n`
  (`pigeonholePseudoExpectation`). Thus every Sherali–Adams refutation of `PHP^m_n` requires
  degree at least `n` (`le_of_refutableInDegree_pigeonhole`), yielding an unbounded degree
  separation against degree-`2` Positivstellensatz / Sum-of-Squares refutations
  (`pigeonhole_sos_vs_sa_separation`).
* **Parity systems and Tseitin formulas**: Fourier inversion of bounded-width parity pseudo-moments
  builds a `d`-wise locally consistent distribution family `parityLocalDistFamily` supported on
  locally consistent parity assignments. On a connected multigraph of maximum degree `k`, every
  Sherali–Adams refutation of `CNF.tseitinFormula ends χ` has degree at least
  `minBalancedCut ends - k` (`minBalancedCut_sub_le_of_refutableInDegree_tseitin`). Applied to
  constant-degree expanders together with `exp_le_of_refutableInSize`, this yields an explicit
  family of unsatisfiable constant-width CNFs on `O(n)` variables whose Sherali–Adams refutations
  require `exp (Ω(n))` conical-junta terms (`exists_forall_sa_refutableInSize_exp_le`).

## Main definitions

* `Cslib.Logic.PL.SheraliAdams.pigeonholeLocalDistFamily`: `n`-local consistent partial-matching
  distributions for the pigeonhole principle `PHP^m_n`.
* `Cslib.Logic.PL.SheraliAdams.pigeonholePseudoExpectation`: degree-`(n - 1)` Sherali–Adams
  pseudo-expectation for `PHP^m_n`.
* `Cslib.Logic.PL.SheraliAdams.parityLocalDistFamily`: `d`-local consistent distribution family
  associated to a parity system that does not derive `0 = 1` in width `d`.
* `Cslib.Logic.PL.SheraliAdams.tseitinPseudoExpectation`: Sherali–Adams pseudo-expectation for
  Tseitin CNF formulas below `minBalancedCut - k`.

## Main results

* `Cslib.Logic.PL.SheraliAdams.RefutableInDegree.of_restrict`: single-variable restriction lifting.
* `Cslib.Logic.PL.SheraliAdams.RefutableInDegree.of_refutableInSize`,
  `Cslib.Logic.PL.SheraliAdams.exists_refutableInDegree_le_of_refutableInSize`,
  `Cslib.Logic.PL.SheraliAdams.exp_le_of_refutableInSize`: the Sherali–Adams size–degree tradeoff.
* `Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_pigeonhole`,
  `Cslib.Logic.PL.SheraliAdams.le_of_refutableInDegree_pigeonhole`,
  `Cslib.Logic.PL.SheraliAdams.pigeonhole_sos_vs_sa_separation`: Sherali–Adams rank lower bound
  for `PHP^m_n` and degree separation from Sum-of-Squares.
* `Cslib.Logic.PL.SheraliAdams.minBalancedCut_sub_le_of_refutableInDegree_tseitin`,
  `Cslib.Logic.PL.SheraliAdams.exists_forall_sa_refutableInSize_exp_le`: linear degree and
  exponential size lower bounds for Sherali–Adams refutations of Tseitin formulas on expanders.
-/

public section

namespace Cslib.Logic.PL.SheraliAdams

open MvPolynomial Finset Cslib.BitString

/-! ### Variable substitution and clause dichotomy -/

section Substitution

variable {V R : Type*} [DecidableEq V] [CommRing R]

/-- Substitute `X v := bitVal R γ` into a polynomial, leaving all other variables unchanged. -/
private noncomputable def substVar (v : V) (γ : Bool) : MvPolynomial V R →ₐ[R] MvPolynomial V R :=
  aeval fun u => if u = v then C (bitVal R γ) else X u

private theorem eval_bitPoint_substVar (v : V) (γ : Bool) (x : V → Bool) (p : MvPolynomial V R) :
    eval (bitPoint x) (substVar v γ p) = eval (bitPoint (Function.update x v γ)) p := by
  have hcomp : (aeval (bitPoint (R := R) x)).comp (substVar (R := R) v γ) =
      aeval (bitPoint (R := R) (Function.update x v γ)) := by
    apply MvPolynomial.algHom_ext
    intro u
    by_cases hu : u = v
    · subst hu
      simp [substVar, bitPoint]
    · simp [substVar, hu, bitPoint]
  exact AlgHom.congr_fun hcomp p

omit [DecidableEq V] in
private theorem eval_bitPoint_truthPoly (x : V → Bool) (v : V) (b : Bool) :
    eval (bitPoint x) (Literal.truthPoly R (v, b)) = if x v = b then 1 else 0 := by
  cases b <;> cases hx : x v <;> simp [Literal.truthPoly, bitPoint, hx]

omit [DecidableEq V] in
private theorem truthPoly_add_not (v : V) (b : Bool) :
    Literal.truthPoly R (v, b) + Literal.truthPoly R (v, !b) = 1 := by
  cases b <;> simp [Literal.truthPoly]

private theorem substVar_junta (v : V) (γ : Bool) (A B : Finset V) :
    substVar (R := R) v γ (junta A B) =
      if (γ = false ∧ v ∈ A) ∨ (γ = true ∧ v ∈ B) then 0
      else junta (A.erase v) (B.erase v) := by
  rw [junta, map_mul, map_prod, map_prod]
  split_ifs with h
  · rcases h with ⟨rfl, hvA⟩ | ⟨rfl, hvB⟩
    · rw [Finset.prod_eq_zero hvA (by simp [substVar]), zero_mul]
    · rw [Finset.prod_eq_zero hvB (by simp [substVar]), mul_zero]
  · rw [not_or, not_and_or, not_and_or] at h
    have hA : ∏ u ∈ A, substVar (R := R) v γ (X u) = ∏ u ∈ A.erase v, X u := by
      by_cases hvA : v ∈ A
      · have hγ : γ = true := by
          rcases h.1 with h1 | h1
          · cases γ <;> simp_all
          · exact absurd hvA h1
        rw [← Finset.mul_prod_erase A _ hvA]
        have hfirst : substVar (R := R) v γ (X v) = 1 := by simp [substVar, hγ]
        rw [hfirst, one_mul]
        exact Finset.prod_congr rfl fun u hu => by
          simp [substVar, Finset.ne_of_mem_erase hu]
      · rw [Finset.erase_eq_of_notMem hvA]
        exact Finset.prod_congr rfl fun u hu => by
          simp [substVar, ne_of_mem_of_not_mem hu hvA]
    have hB : ∏ u ∈ B, substVar (R := R) v γ (1 - X u) = ∏ u ∈ B.erase v, (1 - X u) := by
      by_cases hvB : v ∈ B
      · have hγ : γ = false := by
          rcases h.2 with h2 | h2
          · cases γ <;> simp_all
          · exact absurd hvB h2
        rw [← Finset.mul_prod_erase B _ hvB]
        have hfirst : substVar (R := R) v γ (1 - X v) = 1 := by simp [substVar, hγ]
        rw [hfirst, one_mul]
        exact Finset.prod_congr rfl fun u hu => by
          simp [substVar, Finset.ne_of_mem_erase hu]
      · rw [Finset.erase_eq_of_notMem hvB]
        exact Finset.prod_congr rfl fun u hu => by
          simp [substVar, ne_of_mem_of_not_mem hu hvB]
    rw [hA, hB, junta]

private theorem eval_bitPoint_toPoly_toIneq_eq_sum (x : V → Bool) (c : Clause V) :
    eval (bitPoint x) (c.toIneq.toPoly : MvPolynomial V R) =
      (∑ l ∈ c.toFinset, if x l.1 = l.2 then (1 : R) else 0) - 1 := by
  rw [Clause.toPoly_toIneq, map_sub, map_sum, map_one]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases l with ⟨u, _ | _⟩ <;> cases hx : x u <;> simp [bitPoint, hx]

/-- Every clause `c` is either empty, purely tautological (so `c.toIneq.toPoly = C m` for some
`m : ℕ`), or has affine total degree exactly `1`. -/
private theorem clause_toPoly_dichotomy [Nontrivial R] (c : Clause V) :
    c = [] ∨ (∃ m : ℕ, (c.toIneq.toPoly : MvPolynomial V R) = C (m : R)) ∨
      (c.toIneq.toPoly : MvPolynomial V R).totalDegree = 1 := by
  by_cases hnil : c = []
  · exact Or.inl hnil
  by_cases hnt : ∃ l ∈ c, l.negate ∉ c
  · right; right
    obtain ⟨l, hl, hneg⟩ := hnt
    refine le_antisymm (Ineq.totalDegree_toPoly_le _) ?_
    have hcoeff : ((c.toIneq.toPoly : MvPolynomial V R).coeff (Finsupp.single l.1 1)) ≠ 0 := by
      rw [Clause.toPoly_toIneq, coeff_sub, coeff_sum, coeff_one,
        ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, sub_zero]
      have honly : ∀ l' ∈ c.toFinset,
          ((bif l'.2 then X l'.1 else 1 - X l'.1 : MvPolynomial V R).coeff
            (Finsupp.single l.1 1)) =
            if l' = l then (if l.2 then 1 else -1) else 0 := fun l' hl' => by
        by_cases heq : l'.1 = l.1
        · have hl'eq : l' = l := by
            refine Prod.ext heq ?_
            have hl'c : (l.1, l'.2) ∈ c := by rw [← heq]; exact List.mem_toFinset.1 hl'
            cases hb : l.2 <;> cases hb' : l'.2
            · rfl
            · rw [hb'] at hl'c
              have : l.negate ∈ c := by
                rcases l with ⟨v, b⟩; dsimp only at hb; subst hb; simpa [Std.Sat.Literal.negate]
              exact absurd this hneg
            · rw [hb'] at hl'c
              have : l.negate ∈ c := by
                rcases l with ⟨v, b⟩; dsimp only at hb; subst hb; simpa [Std.Sat.Literal.negate]
              exact absurd this hneg
            · rfl
          rw [hl'eq, ite_eq_left rfl]
          cases l.2
          · simp [coeff_one, coeff_X,
              ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm]
          · simp [coeff_X]
        · rw [ite_eq_right (fun h => heq (congrArg Prod.fst h))]
          cases l'.2
          · simp [coeff_one, coeff_X, Finsupp.single_eq_single_iff,
              (Finsupp.single_ne_zero.2 one_ne_zero).symm, heq]
          · simp [coeff_X, Finsupp.single_eq_single_iff, heq]
      rw [Finset.sum_congr rfl honly, Finset.sum_ite_eq', ite_eq_left (List.mem_toFinset.2 hl)]
      cases l.2 <;> simp
    simpa using le_totalDegree (mem_support_iff.2 hcoeff)
  · right; left
    push Not at hnt
    let U : Finset V := c.toFinset.image Prod.fst
    have hU : U.Nonempty := by
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hnil
      exact ⟨l.1, Finset.mem_image_of_mem Prod.fst (List.mem_toFinset.2 hl)⟩
    have hprod : c.toFinset = U ×ˢ (Finset.univ : Finset Bool) := by
      ext ⟨u, b⟩
      simp only [List.mem_toFinset, Finset.mem_product, Finset.mem_univ, and_true, U,
        Finset.mem_image, Prod.exists]
      refine ⟨fun h => ⟨u, b, h, rfl⟩, ?_⟩
      rintro ⟨u, b', hb', rfl⟩
      cases b <;> cases b'
      · exact hb'
      · simpa [Std.Sat.Literal.negate] using hnt (u, true) hb'
      · simpa [Std.Sat.Literal.negate] using hnt (u, false) hb'
      · exact hb'
    refine ⟨#U - 1, ?_⟩
    rw [Clause.toPoly_toIneq, hprod, Finset.sum_product]
    have hpair (u : V) :
        ∑ b : Bool, (bif b then X u else 1 - X u : MvPolynomial V R) = 1 := by
      simp
    simp_rw [hpair]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← map_natCast C,
      Nat.cast_sub hU.card_pos, Nat.cast_one, map_sub, map_one]

/-- If `[] ∉ φ` and `[] ∈ φ.restrict v γ`, then `φ` contains a clause whose only distinct literal
is `(v, !γ)`, so its inequality polynomial is `-Literal.truthPoly R (v, γ)`. -/
private theorem exists_unitClause_of_nil_mem_restrict {φ : CNF V} {v : V} {γ : Bool}
    (h0 : [] ∉ φ) (h : [] ∈ φ.restrict v γ) :
    ∃ c ∈ φ, (c.toIneq.toPoly : MvPolynomial V R) = -Literal.truthPoly R (v, γ) := by
  obtain ⟨c, hc, hnot, hfil⟩ := CNF.mem_restrict.1 h
  have hcne : c ≠ [] := fun hnil => h0 (hnil ▸ hc)
  have hall : ∀ l ∈ c, l = (v, !γ) := fun l hl => by
    by_contra hne
    have : l ∈ c.filter (· ≠ (v, !γ)) := List.mem_filter.2 ⟨hl, by simp [hne]⟩
    rw [hfil] at this
    exact List.not_mem_nil this
  have hfin : c.toFinset = {(v, !γ)} := by
    ext l
    simp only [List.mem_toFinset, Finset.mem_singleton]
    refine ⟨hall l, ?_⟩
    rintro rfl
    obtain ⟨l', hl'⟩ := List.exists_mem_of_ne_nil c hcne
    exact hall l' hl' ▸ hl'
  refine ⟨c, hc, ?_⟩
  rw [Clause.toPoly_toIneq, hfin, Finset.sum_singleton]
  cases γ <;> simp [Literal.truthPoly]

/-- Eliminate variable `v` from any degree-`d` refutation of `φ.restrict v γ`, producing a term
list for `φ.restrict v γ` of degree at most `d` with `v ∉ t.pos ∪ t.neg` for every term `t`,
whose sum evaluates to `-1` at every point of `{0, 1}^V`. -/
private theorem exists_vfree_terms_of_restrict [LinearOrder R] [IsStrictOrderedRing R]
    {φ : CNF V} {v : V} {γ : Bool} {d : ℕ}
    (h : RefutableInDegree (SOS.Psatz.cnfIneqs (φ.restrict v γ))
      (SOS.Psatz.booleanAxioms V R) d) :
    ∃ L : List (Term V R),
      (∀ t ∈ L, v ∉ t.pos ∧ v ∉ t.neg) ∧
      (∀ t ∈ L, ∀ f, t.factor = some f → f ∈ SOS.Psatz.cnfIneqs (φ.restrict v γ)) ∧
      (∀ t ∈ L, 0 ≤ t.weight) ∧
      (∀ t ∈ L, t.degree ≤ d) ∧
      (∀ x : V → Bool, eval (bitPoint x) (L.map Term.toPoly).sum = -1) := by
  obtain ⟨r⟩ := refutableInDegree_iff.1 h
  have hterm : ∀ t ∈ r.terms, ∃ ts : List (Term V R),
      (∀ s ∈ ts, v ∉ s.pos ∧ v ∉ s.neg) ∧
      (∀ s ∈ ts, ∀ f, s.factor = some f → f ∈ SOS.Psatz.cnfIneqs (φ.restrict v γ)) ∧
      (∀ s ∈ ts, 0 ≤ s.weight) ∧
      (∀ s ∈ ts, s.degree ≤ d) ∧
      (∀ x : V → Bool, eval (bitPoint x) (ts.map Term.toPoly).sum =
        eval (bitPoint (Function.update x v γ)) t.toPoly) := by
    intro t ht
    by_cases hkill : (γ = false ∧ v ∈ t.pos) ∨ (γ = true ∧ v ∈ t.neg)
    · refine ⟨[], by simp, by simp, by simp, by simp, fun x => ?_⟩
      rw [List.map_nil, List.sum_nil, map_zero, ← eval_bitPoint_substVar]
      cases hf : t.factor with
      | none =>
        rw [Term.toPoly, hf]
        dsimp only
        rw [map_mul, substVar_junta, ite_eq_left hkill, mul_zero, map_zero]
      | some f =>
        rw [Term.toPoly, hf]
        dsimp only
        simp only [map_mul, substVar_junta, ite_eq_left hkill, mul_zero, zero_mul, map_zero]
    · have hdisj' : Disjoint (t.pos.erase v) (t.neg.erase v) :=
        t.disjoint.mono (Finset.erase_subset v _) (Finset.erase_subset v _)
      have hcard' : #(t.pos.erase v) + #(t.neg.erase v) ≤ #t.pos + #t.neg :=
        Nat.add_le_add (Finset.card_erase_le) (Finset.card_erase_le)
      have hj_eq (x : V → Bool) :
          eval (bitPoint (Function.update x v γ)) (junta t.pos t.neg : MvPolynomial V R) =
            eval (bitPoint x) (junta (t.pos.erase v) (t.neg.erase v)) := by
        rw [← eval_bitPoint_substVar, substVar_junta, ite_eq_right hkill]
      cases hf : t.factor with
      | none =>
        have htd : #t.pos + #t.neg ≤ d := by simpa [Term.degree, hf] using r.degree_le t ht
        refine ⟨[⟨t.pos.erase v, t.neg.erase v, hdisj', t.weight, none⟩], ?_, ?_, ?_, ?_,
          fun x => ?_⟩
        · simp
        · simp
        · simpa using r.weight_nonneg t ht
        · simp only [List.mem_singleton, forall_eq, Term.degree_none]
          omega
        · simp only [List.map_singleton, List.sum_singleton, Term.toPoly, hf,
            map_mul, eval_C, hj_eq]
      | some f =>
        have hfI : f ∈ SOS.Psatz.cnfIneqs (φ.restrict v γ) := r.factor_mem t ht f hf
        have htd : #t.pos + #t.neg + f.totalDegree ≤ d := by
          simpa [Term.degree, hf] using r.degree_le t ht
        have hf_cases : (∃ c ∈ φ.restrict v γ, f = c.toIneq.toPoly) ∨
            (∃ u : V, f = X u) ∨ (∃ u : V, f = 1 - X u) := by
          have hall := (SOS.Psatz.forall_mem_cnfIneqs_iff (R := R) (φ := φ.restrict v γ)
            (p := fun g => (∃ c ∈ φ.restrict v γ, g = c.toIneq.toPoly) ∨
              (∃ u : V, g = X u) ∨ (∃ u : V, g = 1 - X u))).2
            ⟨fun c hc => Or.inl ⟨c, hc, rfl⟩,
              fun u => Or.inr (Or.inl ⟨u, rfl⟩),
              fun u => Or.inr (Or.inr ⟨u, rfl⟩)⟩
          exact hall f hfI
        rcases hf_cases with ⟨c, hc, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
        · refine ⟨[⟨t.pos.erase v, t.neg.erase v, hdisj', t.weight, some c.toIneq.toPoly⟩],
            by simp, by simpa using hfI, by simpa using r.weight_nonneg t ht,
            by simp only [List.mem_singleton, forall_eq, Term.degree_some]; omega, fun x => ?_⟩
          have hc_eq :
              eval (bitPoint (Function.update x v γ)) (c.toIneq.toPoly : MvPolynomial V R) =
                eval (bitPoint x) c.toIneq.toPoly := by
            rw [eval_bitPoint_toPoly_toIneq_eq_sum, eval_bitPoint_toPoly_toIneq_eq_sum]
            congr 1
            refine Finset.sum_congr rfl fun l hl => ?_
            obtain ⟨d', -, hnot, rfl⟩ := CNF.mem_restrict.1 hc
            have hl' := List.mem_filter.1 (List.mem_toFinset.1 hl)
            have hne : l.1 ≠ v := by
              intro heq
              rcases l with ⟨w, b⟩
              dsimp only at heq
              subst heq
              by_cases hb : b = γ
              · subst hb; exact hnot hl'.1
              · have hb' : b = !γ := by cases b <;> cases γ <;> simp_all
                subst hb'
                simp at hl'
            simp [Function.update, hne]
          simp only [List.map_singleton, List.sum_singleton, Term.toPoly, hf,
            map_mul, eval_C, hj_eq, hc_eq]
        · by_cases huv : u = v
          · subst huv
            cases γ with
            | false =>
              refine ⟨[], by simp, by simp, by simp, by simp, fun x => ?_⟩
              simp [Term.toPoly, hf, bitPoint]
            | true =>
              refine ⟨[⟨t.pos.erase u, t.neg.erase u, hdisj', t.weight, none⟩],
                by simp, by simp, by simpa using r.weight_nonneg t ht,
                by simp only [List.mem_singleton, forall_eq, Term.degree_none]; omega, fun x => ?_⟩
              simp [Term.toPoly, hf, hj_eq, bitPoint]
          · refine ⟨[⟨t.pos.erase v, t.neg.erase v, hdisj', t.weight, some (X u)⟩],
              by simp, by simpa using hfI, by simpa using r.weight_nonneg t ht,
              by simp only [List.mem_singleton, forall_eq, Term.degree_some]; omega, fun x => ?_⟩
            simp [Term.toPoly, hf, hj_eq, bitPoint, huv]
        · by_cases huv : u = v
          · subst huv
            cases γ with
            | false =>
              refine ⟨[⟨t.pos.erase u, t.neg.erase u, hdisj', t.weight, none⟩],
                by simp, by simp, by simpa using r.weight_nonneg t ht,
                by simp only [List.mem_singleton, forall_eq, Term.degree_none]; omega, fun x => ?_⟩
              simp [Term.toPoly, hf, hj_eq, bitPoint]
            | true =>
              refine ⟨[], by simp, by simp, by simp, by simp, fun x => ?_⟩
              simp [Term.toPoly, hf, bitPoint]
          · refine ⟨[⟨t.pos.erase v, t.neg.erase v, hdisj', t.weight, some (1 - X u)⟩],
              by simp, by simpa using hfI, by simpa using r.weight_nonneg t ht,
              by simp only [List.mem_singleton, forall_eq, Term.degree_some]; omega, fun x => ?_⟩
            simp [Term.toPoly, hf, hj_eq, bitPoint, huv]
  choose g hgv hgf hgw hgd hge using hterm
  let L : List (Term V R) := r.terms.attach.flatMap fun t => g t.1 t.2
  refine ⟨L, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · intro s hs
    obtain ⟨t, -, hst⟩ := List.mem_flatMap.1 hs
    exact hgv t.1 t.2 s hst
  · intro s hs f hf
    obtain ⟨t, -, hst⟩ := List.mem_flatMap.1 hs
    exact hgf t.1 t.2 s hst f hf
  · intro s hs
    obtain ⟨t, -, hst⟩ := List.mem_flatMap.1 hs
    exact hgw t.1 t.2 s hst
  · intro s hs
    obtain ⟨t, -, hst⟩ := List.mem_flatMap.1 hs
    exact hgd t.1 t.2 s hst
  · have hsum_flat : (L.map Term.toPoly).sum =
        (r.terms.attach.map fun t => ((g t.1 t.2).map Term.toPoly).sum).sum := by
      have haux : ∀ (l : List {t // t ∈ r.terms}),
          ((l.flatMap fun t => g t.1 t.2).map Term.toPoly).sum =
            (l.map fun t => ((g t.1 t.2).map Term.toPoly).sum).sum := fun l => by
        induction l with
        | nil => simp
        | cons a as ih => simp [List.flatMap_cons, ih]
      exact haux r.terms.attach
    rw [hsum_flat, map_list_sum, List.map_map]
    have hcongr : (r.terms.attach.map (eval (bitPoint x) ∘
        fun t => ((g t.1 t.2).map Term.toPoly).sum)).sum =
        (r.terms.map fun t => eval (bitPoint (Function.update x v γ)) t.toPoly).sum := by
      rw [List.map_congr_left fun t _ => hge t.1 t.2 x]
      simp
    have hmap : (r.terms.map fun t => eval (bitPoint (Function.update x v γ)) t.toPoly) =
        (r.terms.map Term.toPoly).map (eval (bitPoint (Function.update x v γ))) := by
      rw [List.map_map]; rfl
    rw [hcongr, hmap, ← map_list_sum]
    have hreq := congrArg (eval (bitPoint (Function.update x v γ))) r.eq
    rw [map_add, map_list_sum, List.map_map, map_neg, map_one] at hreq
    have heq0 : (r.eqTerms.map (eval (bitPoint (Function.update x v γ)) ∘
        fun p => p.1 * p.2)).sum = 0 := by
      refine List.sum_eq_zero (List.forall_mem_map.2 fun p hp => ?_)
      obtain ⟨u, hu⟩ := SOS.Psatz.mem_booleanAxioms.1 (r.eqTerm_mem p hp)
      dsimp only [Function.comp_def]
      rw [map_mul, ← hu]
      have hbool := Algebraic.eval_boolAxiom (R := R) (Function.update x v γ) u
      rw [Algebraic.boolAxiom] at hbool
      rw [hbool, mul_zero]
    rw [heq0, zero_add] at hreq
    exact hreq

/-- Insert the literal `(v, b)` into a `v`-free pair `(A, B)` of disjoint sets. -/
private def insertLit (v : V) (b : Bool) (A B : Finset V) : Finset V × Finset V :=
  if b then (insert v A, B) else (A, insert v B)

private theorem disjoint_insertLit {v : V} {b : Bool} {A B : Finset V}
    (hAB : Disjoint A B) (hvA : v ∉ A) (hvB : v ∉ B) :
    Disjoint (insertLit v b A B).1 (insertLit v b A B).2 := by
  cases b
  · simp [insertLit, Finset.disjoint_insert_right, hAB, hvA]
  · simp [insertLit, Finset.disjoint_insert_left, hAB, hvB]

private theorem card_insertLit {v : V} {b : Bool} {A B : Finset V}
    (hvA : v ∉ A) (hvB : v ∉ B) :
    #(insertLit v b A B).1 + #(insertLit v b A B).2 = #A + #B + 1 := by
  cases b
  · simp [insertLit, Finset.card_insert_of_notMem hvB]; omega
  · simp [insertLit, Finset.card_insert_of_notMem hvA]; omega

private theorem junta_insertLit {v : V} {b : Bool} {A B : Finset V}
    (hvA : v ∉ A) (hvB : v ∉ B) :
    (junta (insertLit v b A B).1 (insertLit v b A B).2 : MvPolynomial V R) =
      junta A B * Literal.truthPoly R (v, b) := by
  cases b
  · simp only [insertLit, Bool.false_eq_true, ↓reduceIte, junta, Literal.truthPoly,
      Finset.prod_insert hvB]
    ring
  · simp only [insertLit, ↓reduceIte, junta, Literal.truthPoly, Finset.prod_insert hvA]
    ring

/-! ### Restriction lifting for Sherali–Adams refutations -/

/-- **Single-variable restriction lifting for Sherali–Adams**: if fixing `v` to `!β` admits a
degree-`w` Sherali–Adams refutation of `φ` and fixing `v` to `β` admits a degree-`(w + 1)`
Sherali–Adams refutation of `φ`, then `φ` admits a degree-`(w + 1)` Sherali–Adams refutation. -/
theorem RefutableInDegree.of_restrict [LinearOrder R] [IsStrictOrderedRing R]
    {φ : CNF V} {v : V} {β : Bool} {w : ℕ}
    (h₁ : RefutableInDegree (SOS.Psatz.cnfIneqs (φ.restrict v (!β)))
      (SOS.Psatz.booleanAxioms V R) w)
    (h₂ : RefutableInDegree (SOS.Psatz.cnfIneqs (φ.restrict v β))
      (SOS.Psatz.booleanAxioms V R) (w + 1)) :
    RefutableInDegree (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) (w + 1) := by
  -- If `[] ∈ φ`, we immediately refute `φ` in degree `0`.
  by_cases hnilφ : [] ∈ φ
  · refine RefutableInDegree.of_eval_bitPoint
      [⟨∅, ∅, disjoint_empty_left _, 1, some (Clause.toIneq ([] : Clause V)).toPoly⟩]
      (by rintro t ht f hf
          simp only [List.mem_singleton] at ht; subst ht
          simp only [Option.some.injEq] at hf; subst hf
          exact SOS.Psatz.toPoly_mem_cnfIneqs hnilφ)
      (by simp)
      (by simp)
      (fun x => by simp)
  -- Build the branch-1 gadget: for any `M ≥ 0`, terms for `φ` of degree `≤ w + 1`
  -- evaluating to `-M * eval (bitPoint x) (Literal.truthPoly R (v, !β))` on `{0, 1}^V`.
  have hpart3 : ∀ M : R, 0 ≤ M → ∃ L₃ : List (Term V R),
      (∀ t ∈ L₃, ∀ f, t.factor = some f → f ∈ SOS.Psatz.cnfIneqs φ) ∧
      (∀ t ∈ L₃, 0 ≤ t.weight) ∧
      (∀ t ∈ L₃, t.degree ≤ w + 1) ∧
      (∀ x : V → Bool, eval (bitPoint x) (L₃.map Term.toPoly).sum =
        -M * eval (bitPoint x) (Literal.truthPoly R (v, !β))) := by
    intro M hM
    by_cases hnil1 : [] ∈ φ.restrict v (!β)
    · obtain ⟨c, hc, hcpoly⟩ := exists_unitClause_of_nil_mem_restrict (R := R) hnilφ hnil1
      refine ⟨[⟨∅, ∅, disjoint_empty_left _, M, some c.toIneq.toPoly⟩], ?_, ?_, ?_, fun x => ?_⟩
      · rintro t ht f hf
        simp only [List.mem_singleton] at ht; subst ht
        simp only [Option.some.injEq] at hf; subst hf
        exact SOS.Psatz.toPoly_mem_cnfIneqs hc
      · simpa using hM
      · simp only [List.mem_singleton, forall_eq, Term.degree_some, Finset.card_empty, zero_add]
        exact (Ineq.totalDegree_toPoly_le _).trans (by omega)
      · simp only [List.map_singleton, List.sum_singleton, Term.toPoly_some, junta_empty_empty,
          mul_one, hcpoly, map_mul, eval_C, map_neg]
        ring
    · obtain ⟨L₀, hL₀v, hL₀f, hL₀w, hL₀d, hL₀e⟩ := exists_vfree_terms_of_restrict h₁
      have hstep : ∀ t ∈ L₀, ∃ t' : Term V R,
          (∀ f, t'.factor = some f → f ∈ SOS.Psatz.cnfIneqs φ) ∧
          0 ≤ t'.weight ∧ t'.degree ≤ w + 1 ∧
          (∀ x : V → Bool, eval (bitPoint x) t'.toPoly =
            M * eval (bitPoint x) (Literal.truthPoly R (v, !β)) * eval (bitPoint x) t.toPoly) := by
        intro t ht
        have hvA := (hL₀v t ht).1
        have hvB := (hL₀v t ht).2
        have hdisj' := disjoint_insertLit (b := !β) t.disjoint hvA hvB
        have hcard' := card_insertLit (v := v) (b := !β) hvA hvB
        have hj' := junta_insertLit (R := R) (v := v) (b := !β) hvA hvB
        cases hf : t.factor with
        | none =>
          have htd : #t.pos + #t.neg ≤ w := by simpa [Term.degree, hf] using hL₀d t ht
          refine ⟨⟨(insertLit v (!β) t.pos t.neg).1, (insertLit v (!β) t.pos t.neg).2,
            hdisj', M * t.weight, none⟩, by simp, mul_nonneg hM (hL₀w t ht),
            by simp only [Term.degree_none, hcard']; omega, fun x => ?_⟩
          simp only [Term.toPoly, hf, hj', map_mul, eval_C]
          ring
        | some f =>
          have hfI := hL₀f t ht f hf
          have htd : #t.pos + #t.neg + f.totalDegree ≤ w := by
            simpa [Term.degree, hf] using hL₀d t ht
          have hf_cases : (∃ c' ∈ φ.restrict v (!β), f = c'.toIneq.toPoly) ∨
              (∃ u : V, f = X u) ∨ (∃ u : V, f = 1 - X u) :=
            ((SOS.Psatz.forall_mem_cnfIneqs_iff (R := R) (φ := φ.restrict v (!β))
              (p := fun g => (∃ c' ∈ φ.restrict v (!β), g = c'.toIneq.toPoly) ∨
                (∃ u : V, g = X u) ∨ (∃ u : V, g = 1 - X u))).2
              ⟨fun c hc => Or.inl ⟨c, hc, rfl⟩,
                fun u => Or.inr (Or.inl ⟨u, rfl⟩),
                fun u => Or.inr (Or.inr ⟨u, rfl⟩)⟩) f hfI
          rcases hf_cases with ⟨c', hc', rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
          · rcases clause_toPoly_dichotomy (R := R) c' with rfl | ⟨m, hm⟩ | hdeg1
            · exact absurd hc' hnil1
            · refine ⟨⟨(insertLit v (!β) t.pos t.neg).1, (insertLit v (!β) t.pos t.neg).2,
                hdisj', M * t.weight * (m : R), none⟩, by simp,
                mul_nonneg (mul_nonneg hM (hL₀w t ht)) (Nat.cast_nonneg m),
                by simp only [Term.degree_none, hcard']; omega, fun x => ?_⟩
              simp only [Term.toPoly, hf, hj', hm, map_mul, eval_C]
              ring
            · obtain ⟨c, hcφ, hnot, hc'eq⟩ := CNF.mem_restrict.1 hc'
              refine ⟨⟨(insertLit v (!β) t.pos t.neg).1, (insertLit v (!β) t.pos t.neg).2,
                hdisj', M * t.weight, some c.toIneq.toPoly⟩,
                by rintro _ ⟨⟩; exact SOS.Psatz.toPoly_mem_cnfIneqs hcφ,
                mul_nonneg hM (hL₀w t ht), ?_, fun x => ?_⟩
              · simp only [Term.degree_some, hcard']
                have hcle := Ineq.totalDegree_toPoly_le (R := R) c.toIneq
                omega
              · simp only [Term.toPoly, hf, hj', map_mul, eval_C]
                -- When `x v = β`, `truthPoly (v, !β)` is `0`; when `x v = !β`, `c` and `c'` agree!
                rw [eval_bitPoint_truthPoly]
                by_cases hxv : x v = !β
                · rw [ite_eq_left hxv]
                  have hc_eq : eval (bitPoint x) (c.toIneq.toPoly : MvPolynomial V R) =
                      eval (bitPoint x) c'.toIneq.toPoly := by
                    rw [eval_bitPoint_toPoly_toIneq_eq_sum, eval_bitPoint_toPoly_toIneq_eq_sum,
                      ← hc'eq]
                    congr 1
                    have hsub : (c.filter (· ≠ (v, !!β))).toFinset =
                        c.toFinset.erase (v, β) := by
                      ext l
                      simp [Bool.not_not, and_comm]
                    rw [hsub]
                    by_cases hmem : (v, β) ∈ c.toFinset
                    · rw [← Finset.add_sum_erase _ _ hmem]
                      have hne : x v ≠ β := by rw [hxv]; cases β <;> simp
                      simp [hne]
                    · rw [Finset.erase_eq_of_notMem hmem]
                  rw [hc_eq]
                  ring
                · rw [ite_eq_right hxv]
                  ring
          · refine ⟨⟨(insertLit v (!β) t.pos t.neg).1, (insertLit v (!β) t.pos t.neg).2,
              hdisj', M * t.weight, some (X u)⟩,
              by rintro _ ⟨⟩; exact SOS.Psatz.X_mem_cnfIneqs φ u,
              mul_nonneg hM (hL₀w t ht),
              by simp only [Term.degree_some, hcard']; omega, fun x => ?_⟩
            simp only [Term.toPoly, hf, hj', map_mul, eval_C]
            ring
          · refine ⟨⟨(insertLit v (!β) t.pos t.neg).1, (insertLit v (!β) t.pos t.neg).2,
              hdisj', M * t.weight, some (1 - X u)⟩,
              by rintro _ ⟨⟩; exact SOS.Psatz.one_sub_X_mem_cnfIneqs φ u,
              mul_nonneg hM (hL₀w t ht),
              by simp only [Term.degree_some, hcard']; omega, fun x => ?_⟩
            simp only [Term.toPoly, hf, hj', map_mul, eval_C]
            ring
      choose g hgf hgw hgd hge using hstep
      refine ⟨L₀.attach.map fun t => g t.1 t.2, ?_, ?_, ?_, fun x => ?_⟩
      · intro s hs f hf
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
        exact hgf t.1 t.2 f hf
      · intro s hs
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
        exact hgw t.1 t.2
      · intro s hs
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
        exact hgd t.1 t.2
      · rw [List.map_map, map_list_sum, List.map_map]
        have hcongr : (L₀.attach.map (eval (bitPoint x) ∘
            (Term.toPoly ∘ fun t => g t.1 t.2))).sum =
            (L₀.map fun t => M * eval (bitPoint x) (Literal.truthPoly R (v, !β)) *
              eval (bitPoint x) t.toPoly).sum := by
          rw [List.map_congr_left fun t _ => hge t.1 t.2 x]
          simp
        rw [hcongr]
        have hmul : ∀ (l : List (Term V R)),
            (l.map fun t => M * eval (bitPoint x) (Literal.truthPoly R (v, !β)) *
              eval (bitPoint x) t.toPoly).sum =
            M * eval (bitPoint x) (Literal.truthPoly R (v, !β)) *
              (l.map fun t => eval (bitPoint x) t.toPoly).sum := fun l => by
          induction l with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
        have hmap : (L₀.map fun t => eval (bitPoint x) t.toPoly) =
            (L₀.map Term.toPoly).map (eval (bitPoint x)) := by
          rw [List.map_map]; rfl
        rw [hmul, hmap, ← map_list_sum, hL₀e x]
        ring
  -- Now handle Branch 2 (`φ.restrict v β`).
  by_cases hnil2 : [] ∈ φ.restrict v β
  · obtain ⟨c, hc, hcpoly⟩ := exists_unitClause_of_nil_mem_restrict (R := R) hnilφ hnil2
    obtain ⟨L₃, hL₃f, hL₃w, hL₃d, hL₃e⟩ := hpart3 1 zero_le_one
    refine RefutableInDegree.of_eval_bitPoint
      (⟨∅, ∅, disjoint_empty_left _, 1, some c.toIneq.toPoly⟩ :: L₃)
      (fun t ht f hf => by
        rcases List.mem_cons.1 ht with rfl | ht
        · simp only [Option.some.injEq] at hf; subst hf
          exact SOS.Psatz.toPoly_mem_cnfIneqs hc
        · exact hL₃f t ht f hf)
      (fun t ht => by
        rcases List.mem_cons.1 ht with rfl | ht
        · exact zero_le_one
        · exact hL₃w t ht)
      (fun t ht => by
        rcases List.mem_cons.1 ht with rfl | ht
        · simp only [Term.degree_some, Finset.card_empty, zero_add]
          exact (Ineq.totalDegree_toPoly_le _).trans (by omega)
        · exact hL₃d t ht)
      (fun x => by
        rw [List.map_cons, List.sum_cons, map_add, hL₃e x]
        simp only [Term.toPoly_some, junta_empty_empty, mul_one, C_1, one_mul, hcpoly, map_neg]
        have hsum1 := congrArg (eval (bitPoint x)) (truthPoly_add_not (R := R) v β)
        rw [map_add, map_one] at hsum1
        linarith)
  · obtain ⟨L₁, hL₁v, hL₁f, hL₁w, hL₁d, hL₁e⟩ := exists_vfree_terms_of_restrict h₂
    -- Lift each term `t ∈ L₁` to a list of terms for `φ` plus a nonnegative shift `s ≥ 0`.
    have hstep1 : ∀ t ∈ L₁, ∃ (ts : List (Term V R)) (m : R),
        0 ≤ m ∧
        (∀ s ∈ ts, ∀ f, s.factor = some f → f ∈ SOS.Psatz.cnfIneqs φ) ∧
        (∀ s ∈ ts, 0 ≤ s.weight) ∧
        (∀ s ∈ ts, s.degree ≤ w + 1) ∧
        (∀ x : V → Bool, eval (bitPoint x) (ts.map Term.toPoly).sum =
          eval (bitPoint x) t.toPoly + m * eval (bitPoint x) (Literal.truthPoly R (v, !β))) := by
      intro t ht
      have hvA := (hL₁v t ht).1
      have hvB := (hL₁v t ht).2
      cases hf : t.factor with
      | none =>
        exact ⟨[t], 0, le_rfl, by simp [hf], by simpa using hL₁w t ht,
          by simpa using hL₁d t ht, fun x => by simp⟩
      | some f =>
        have hfI := hL₁f t ht f hf
        have htd : #t.pos + #t.neg + f.totalDegree ≤ w + 1 := by
          simpa [Term.degree, hf] using hL₁d t ht
        have hf_cases : (∃ c'' ∈ φ.restrict v β, f = c''.toIneq.toPoly) ∨
            (∃ u : V, f = X u) ∨ (∃ u : V, f = 1 - X u) :=
          ((SOS.Psatz.forall_mem_cnfIneqs_iff (R := R) (φ := φ.restrict v β)
            (p := fun g => (∃ c'' ∈ φ.restrict v β, g = c''.toIneq.toPoly) ∨
              (∃ u : V, g = X u) ∨ (∃ u : V, g = 1 - X u))).2
            ⟨fun c hc => Or.inl ⟨c, hc, rfl⟩,
              fun u => Or.inr (Or.inl ⟨u, rfl⟩),
              fun u => Or.inr (Or.inr ⟨u, rfl⟩)⟩) f hfI
        rcases hf_cases with ⟨c'', hc'', rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
        · rcases clause_toPoly_dichotomy (R := R) c'' with rfl | ⟨m, hm⟩ | hdeg1
          · exact absurd hc'' hnil2
          · refine ⟨[⟨t.pos, t.neg, t.disjoint, t.weight * (m : R), none⟩], 0, le_rfl,
              by simp, by simpa using mul_nonneg (hL₁w t ht) (Nat.cast_nonneg m),
              by simp only [List.mem_singleton, forall_eq, Term.degree_none]; omega, fun x => ?_⟩
            simp only [List.map_singleton, List.sum_singleton, Term.toPoly, hf,
              hm, map_mul, eval_C, zero_mul, add_zero]
            ring
          · obtain ⟨c, hcφ, hnot, hc''eq⟩ := CNF.mem_restrict.1 hc''
            by_cases hneg_mem : (v, !β) ∈ c
            · -- `c.toIneq.toPoly = truthPoly (v, !β) + c''.toIneq.toPoly`.
              -- Add `t` with `c` plus complement juntas
              -- `(1 - junta t.pos t.neg) * truthPoly (v, !β)`.
              have hjdeg : #t.pos + #t.neg ≤ w := by omega
              let S : Finset V := t.pos ∪ t.neg
              let compAlphas : List (S → Bool) := (univ.erase (juntaAssign t.pos t.neg)).toList
              have hvS : v ∉ S := fun hv => by
                rcases Finset.mem_union.1 hv with h | h
                exacts [hvA h, hvB h]
              have hvpos (α : S → Bool) : v ∉ posSet S α := fun hv =>
                hvS (mem_posSet.1 hv).1
              have hvneg (α : S → Bool) : v ∉ negSet S α := fun hv =>
                hvS (mem_negSet.1 hv).1
              let compTerms : List (Term V R) := compAlphas.map fun α =>
                ⟨(insertLit v (!β) (posSet S α) (negSet S α)).1,
                 (insertLit v (!β) (posSet S α) (negSet S α)).2,
                 disjoint_insertLit (disjoint_posSet_negSet S α) (hvpos α) (hvneg α),
                 t.weight, none⟩
              let t_main : Term V R := ⟨t.pos, t.neg, t.disjoint, t.weight, some c.toIneq.toPoly⟩
              refine ⟨t_main :: compTerms, t.weight, hL₁w t ht, ?_, ?_, ?_, fun x => ?_⟩
              · intro s hs g hg
                rcases List.mem_cons.1 hs with rfl | hs
                · simp only [t_main, Option.some.injEq] at hg; subst hg
                  exact SOS.Psatz.toPoly_mem_cnfIneqs hcφ
                · obtain ⟨α, -, rfl⟩ := List.mem_map.1 hs
                  simp at hg
              · intro s hs
                rcases List.mem_cons.1 hs with rfl | hs
                · exact hL₁w t ht
                · obtain ⟨α, -, rfl⟩ := List.mem_map.1 hs
                  exact hL₁w t ht
              · intro s hs
                rcases List.mem_cons.1 hs with rfl | hs
                · simp only [t_main, Term.degree_some]
                  have hcle := Ineq.totalDegree_toPoly_le (R := R) c.toIneq
                  omega
                · obtain ⟨α, -, rfl⟩ := List.mem_map.1 hs
                  simp only [Term.degree_none, card_insertLit (hvpos α) (hvneg α),
                    card_posSet_add_card_negSet, S, Finset.card_union_of_disjoint t.disjoint]
                  omega
              · have hcdiff : (c.toIneq.toPoly : MvPolynomial V R) =
                    Literal.truthPoly R (v, !β) + c''.toIneq.toPoly := by
                  rw [Clause.toPoly_toIneq, Clause.toPoly_toIneq, ← hc''eq]
                  have hsub : (c.filter (· ≠ (v, !β))).toFinset = c.toFinset.erase (v, !β) := by
                    ext l; simp [and_comm]
                  rw [hsub, ← Finset.add_sum_erase _ _ (List.mem_toFinset.2 hneg_mem)]
                  cases β <;> simp [Literal.truthPoly] <;> ring
                have hcomp_sum : (compTerms.map Term.toPoly).sum =
                    C t.weight * (1 - junta t.pos t.neg) * Literal.truthPoly R (v, !β) := by
                  rw [List.map_map]
                  have hterm_eq : compAlphas.map (Term.toPoly ∘ fun α : S → Bool =>
                      ⟨(insertLit v (!β) (posSet S α) (negSet S α)).1,
                       (insertLit v (!β) (posSet S α) (negSet S α)).2,
                       disjoint_insertLit (disjoint_posSet_negSet S α) (hvpos α) (hvneg α),
                       t.weight, none⟩) =
                      compAlphas.map fun α : S → Bool =>
                        C t.weight * junta (posSet S α) (negSet S α) *
                          Literal.truthPoly R (v, !β) :=
                    List.map_congr_left fun α _ => by
                      simp only [Function.comp_apply, Term.toPoly_none,
                        junta_insertLit (hvpos α) (hvneg α)]
                      ring
                  rw [hterm_eq]
                  simp only [compAlphas, Finset.sum_map_toList, ← Finset.sum_mul,
                    ← Finset.mul_sum, S, ← one_sub_junta_eq_sum t.disjoint]
                rw [List.map_cons, List.sum_cons, hcomp_sum, map_add]
                simp only [t_main, Term.toPoly, hf, hcdiff, map_mul, map_add,
                  map_sub, map_one, eval_C]
                ring
            · have hc''_eq_c : c'' = c := by
                rw [← hc''eq]
                exact List.filter_eq_self.2 fun l hl => by
                  simp only [ne_eq, decide_eq_true_eq]
                  rintro rfl
                  exact hneg_mem hl
              refine ⟨[t], 0, le_rfl, ?_, by simpa using hL₁w t ht, by simpa using hL₁d t ht,
                fun x => by simp⟩
              rintro s hs g hg
              simp only [List.mem_singleton] at hs; subst hs
              rw [hf] at hg
              obtain rfl := Option.some.inj hg
              rw [hc''_eq_c]
              exact SOS.Psatz.toPoly_mem_cnfIneqs hcφ
        · refine ⟨[t], 0, le_rfl, ?_, by simpa using hL₁w t ht, by simpa using hL₁d t ht,
            fun x => by simp⟩
          rintro s hs g hg
          simp only [List.mem_singleton] at hs; subst hs
          rw [hf] at hg; obtain rfl := Option.some.inj hg
          exact SOS.Psatz.X_mem_cnfIneqs φ u
        · refine ⟨[t], 0, le_rfl, ?_, by simpa using hL₁w t ht, by simpa using hL₁d t ht,
            fun x => by simp⟩
          rintro s hs g hg
          simp only [List.mem_singleton] at hs; subst hs
          rw [hf] at hg; obtain rfl := Option.some.inj hg
          exact SOS.Psatz.one_sub_X_mem_cnfIneqs φ u
    choose g1 m1 hm1 hg1f hg1w hg1d hg1e using hstep1
    let M : R := (L₁.attach.map fun t => m1 t.1 t.2).sum
    have hM : 0 ≤ M := List.sum_nonneg (List.forall_mem_map.2 fun t _ => hm1 t.1 t.2)
    obtain ⟨L₃, hL₃f, hL₃w, hL₃d, hL₃e⟩ := hpart3 M hM
    let L₁₂ : List (Term V R) := L₁.attach.flatMap fun t => g1 t.1 t.2
    refine RefutableInDegree.of_eval_bitPoint (L₁₂ ++ L₃) ?_ ?_ ?_ fun x => ?_
    · intro s hs f hf
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨t, -, hst⟩ := List.mem_flatMap.1 hs
        exact hg1f t.1 t.2 s hst f hf
      · exact hL₃f s hs f hf
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨t, -, hst⟩ := List.mem_flatMap.1 hs
        exact hg1w t.1 t.2 s hst
      · exact hL₃w s hs
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨t, -, hst⟩ := List.mem_flatMap.1 hs
        exact hg1d t.1 t.2 s hst
      · exact hL₃d s hs
    · rw [List.map_append, List.sum_append, map_add, hL₃e x]
      have hflat : (L₁₂.map Term.toPoly).sum =
          (L₁.attach.map fun t => ((g1 t.1 t.2).map Term.toPoly).sum).sum := by
        have haux : ∀ (l : List {t // t ∈ L₁}),
            ((l.flatMap fun t => g1 t.1 t.2).map Term.toPoly).sum =
              (l.map fun t => ((g1 t.1 t.2).map Term.toPoly).sum).sum := fun l => by
          induction l with
          | nil => simp
          | cons a as ih => simp [List.flatMap_cons, ih]
        exact haux L₁.attach
      rw [hflat, map_list_sum, List.map_map]
      have hcongr : (L₁.attach.map (eval (bitPoint x) ∘
          fun t => ((g1 t.1 t.2).map Term.toPoly).sum)).sum =
          (L₁.attach.map fun t => eval (bitPoint x) t.1.toPoly +
            m1 t.1 t.2 * eval (bitPoint x) (Literal.truthPoly R (v, !β))).sum :=
        congrArg List.sum (List.map_congr_left fun t _ => hg1e t.1 t.2 x)
      rw [hcongr]
      have hsplit : ∀ (l : List {t // t ∈ L₁}),
          (l.map fun t => eval (bitPoint x) t.1.toPoly +
            m1 t.1 t.2 * eval (bitPoint x) (Literal.truthPoly R (v, !β))).sum =
          (l.map fun t => eval (bitPoint x) t.1.toPoly).sum +
            (l.map fun t => m1 t.1 t.2).sum *
              eval (bitPoint x) (Literal.truthPoly R (v, !β)) := fun l => by
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          ring
      rw [hsplit]
      have hL1sum : (L₁.attach.map fun t => eval (bitPoint x) t.1.toPoly).sum = -1 := by
        have h1 : (L₁.attach.map fun t => eval (bitPoint x) t.1.toPoly) =
            (L₁.map Term.toPoly).map (eval (bitPoint x)) := by
          simp
        rw [h1, ← map_list_sum]
        exact hL₁e x
      rw [hL1sum]
      change -1 + M * eval (bitPoint x) (Literal.truthPoly R (v, !β)) +
        -M * eval (bitPoint x) (Literal.truthPoly R (v, !β)) = -1
      ring

end Substitution

/-! ### Sherali–Adams size–degree tradeoff -/

section SizeDegree

variable {V R : Type*} [DecidableEq V] [CommRing R]

/-- Factor of a generalized Sherali–Adams term used inside the restriction induction: either a
nonnegative sum of box constraints plus a nonnegative integer constant, or a clause inequality. -/
private inductive GenFactor (V : Type*) where
  | boxSum (const : ℕ) (lits : List (Literal V))
  | clause (c : Clause V)

private noncomputable def GenFactor.toPoly (R : Type*) [CommRing R] :
    GenFactor V → MvPolynomial V R
  | .boxSum m ls => C (m : R) + (ls.map (Literal.truthPoly R)).sum
  | .clause c => c.toIneq.toPoly

private structure GenTerm (V R : Type*) [CommRing R] where
  pos : Finset V
  neg : Finset V
  disjoint : Disjoint pos neg
  weight : R
  factor : GenFactor V

private noncomputable def GenTerm.toPoly (t : GenTerm V R) : MvPolynomial V R :=
  C t.weight * junta t.pos t.neg * t.factor.toPoly R

private def GenTerm.juntaDegree (t : GenTerm V R) : ℕ :=
  #t.pos + #t.neg

/-- The distinct literals appearing in the conical junta of `t`. -/
private def GenTerm.lits (t : GenTerm V R) : Finset (Literal V) :=
  t.pos.image (·, true) ∪ t.neg.image (·, false)

private theorem GenTerm.card_lits (t : GenTerm V R) : #t.lits = t.juntaDegree := by
  have hdisj : Disjoint (t.pos.image (·, true)) (t.neg.image (·, false)) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨w, _, hw⟩ := Finset.mem_image.1 h2
    exact Bool.noConfusion (congrArg Prod.snd hw)
  rw [GenTerm.lits, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), GenTerm.juntaDegree]

private theorem GenTerm.mem_lits_iff (t : GenTerm V R) (v : V) (β : Bool) :
    (v, β) ∈ t.lits ↔ (β = true ∧ v ∈ t.pos) ∨ (β = false ∧ v ∈ t.neg) := by
  cases β <;> simp [GenTerm.lits]

private def GenTerm.Valid [LinearOrder R] (φ : CNF V) (t : GenTerm V R) : Prop :=
  0 ≤ t.weight ∧ ∀ c, t.factor = .clause c → c ∈ φ

private def GenRefutation [LinearOrder R] (φ : CNF V) (L : List (GenTerm V R)) : Prop :=
  (∀ t ∈ L, t.Valid φ) ∧
    (∀ x : V → Bool, eval (bitPoint x) (L.map GenTerm.toPoly).sum = -1)

/-- Convert any standard Sherali–Adams refutation of `φ` into a generalized refutation with the
exact same number of terms and the exact same conical juntas. -/
private theorem exists_genRefutation_of_refutation [LinearOrder R] [IsStrictOrderedRing R]
    {φ : CNF V} {d : ℕ} (r : Refutation (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) d) :
    ∃ L : List (GenTerm V R), GenRefutation φ L ∧ L.length = r.size := by
  have hconv : ∀ t ∈ r.terms, ∃ g : GenTerm V R, g.Valid φ ∧ g.toPoly = t.toPoly := by
    intro t ht
    cases hf : t.factor with
    | none =>
      refine ⟨⟨t.pos, t.neg, t.disjoint, t.weight, .boxSum 1 []⟩,
        ⟨r.weight_nonneg t ht, by simp⟩, ?_⟩
      simp [GenTerm.toPoly, GenFactor.toPoly, Term.toPoly, hf]
    | some f =>
      have hfI := r.factor_mem t ht f hf
      have hf_cases : (∃ c ∈ φ, f = c.toIneq.toPoly) ∨
          (∃ u : V, f = X u) ∨ (∃ u : V, f = 1 - X u) :=
        ((SOS.Psatz.forall_mem_cnfIneqs_iff (R := R) (φ := φ)
          (p := fun g => (∃ c ∈ φ, g = c.toIneq.toPoly) ∨
            (∃ u : V, g = X u) ∨ (∃ u : V, g = 1 - X u))).2
          ⟨fun c hc => Or.inl ⟨c, hc, rfl⟩,
            fun u => Or.inr (Or.inl ⟨u, rfl⟩),
            fun u => Or.inr (Or.inr ⟨u, rfl⟩)⟩) f hfI
      rcases hf_cases with ⟨c, hc, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
      · refine ⟨⟨t.pos, t.neg, t.disjoint, t.weight, .clause c⟩,
          ⟨r.weight_nonneg t ht, by rintro _ ⟨⟩; exact hc⟩, ?_⟩
        simp [GenTerm.toPoly, GenFactor.toPoly, Term.toPoly, hf]
      · refine ⟨⟨t.pos, t.neg, t.disjoint, t.weight, .boxSum 0 [(u, true)]⟩,
          ⟨r.weight_nonneg t ht, by simp⟩, ?_⟩
        simp [GenTerm.toPoly, GenFactor.toPoly, Literal.truthPoly, Term.toPoly, hf]
      · refine ⟨⟨t.pos, t.neg, t.disjoint, t.weight, .boxSum 0 [(u, false)]⟩,
          ⟨r.weight_nonneg t ht, by simp⟩, ?_⟩
        simp [GenTerm.toPoly, GenFactor.toPoly, Literal.truthPoly, Term.toPoly, hf]
  choose g hgV hgp using hconv
  refine ⟨r.terms.attach.map fun t => g t.1 t.2, ⟨?_, fun x => ?_⟩, by simp [Refutation.size]⟩
  · intro s hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
    exact hgV t.1 t.2
  · rw [List.map_map]
    have hcongr : (r.terms.attach.map (GenTerm.toPoly ∘ fun t => g t.1 t.2)).sum =
        (r.terms.map Term.toPoly).sum := by
      rw [List.map_congr_left fun t _ => hgp t.1 t.2, List.map_attach_eq_pmap, List.pmap_eq_map]
    rw [hcongr]
    have hreq := congrArg (eval (bitPoint x)) r.eq
    rw [map_add, map_list_sum, List.map_map, map_neg, map_one] at hreq
    have heq0 : (r.eqTerms.map (eval (bitPoint x) ∘ fun p => p.1 * p.2)).sum = 0 := by
      refine List.sum_eq_zero (List.forall_mem_map.2 fun p hp => ?_)
      obtain ⟨u, hu⟩ := SOS.Psatz.mem_booleanAxioms.1 (r.eqTerm_mem p hp)
      dsimp only [Function.comp_def]
      rw [map_mul, ← hu]
      have hbool := Algebraic.eval_boolAxiom (R := R) x u
      rw [Algebraic.boolAxiom] at hbool
      rw [hbool, mul_zero]
    rw [heq0, zero_add] at hreq
    exact hreq

/-- Project all variables outside `φ.vars.toFinset` to `false` in a generalized refutation. -/
private theorem genRefutation_project_vars [LinearOrder R] {φ : CNF V} {L : List (GenTerm V R)}
    (hL : GenRefutation φ L) (d : ℕ) :
    ∃ L' : List (GenTerm V R), GenRefutation φ L' ∧
      (∀ t ∈ L', ∀ l ∈ t.lits, l ∈ φ.vars.toFinset ×ˢ (Finset.univ : Finset Bool)) ∧
      L'.countP (fun t => d < t.juntaDegree) ≤ L.countP (fun t => d < t.juntaDegree) := by
  let U : Finset V := φ.vars.toFinset
  let proj (x : V → Bool) : V → Bool := fun v => if v ∈ U then x v else false
  let projFactor : GenFactor V → GenFactor V
    | .boxSum m ls =>
      .boxSum (m + ls.countP fun l => decide (l.1 ∉ U ∧ l.2 = false))
        (ls.filter fun l => decide (l.1 ∈ U))
    | .clause c => .clause c
  let projTerm (t : GenTerm V R) : Option (GenTerm V R) :=
    if ∃ v ∈ t.pos, v ∉ U then none
    else some ⟨t.pos ∩ U, t.neg ∩ U,
      t.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left,
      t.weight, projFactor t.factor⟩
  let L' : List (GenTerm V R) := L.filterMap projTerm
  have heval_factor (x : V → Bool) (f : GenFactor V)
      (hf : ∀ c, f = .clause c → c ∈ φ) :
      eval (bitPoint x) ((projFactor f).toPoly R) = eval (bitPoint (proj x)) (f.toPoly R) := by
    cases f with
    | boxSum m ls =>
      clear hf
      simp only [projFactor, GenFactor.toPoly, map_add, eval_C, map_list_sum, List.map_map,
        Nat.cast_add]
      rw [add_assoc]
      congr 1
      induction ls with
      | nil => simp
      | cons l ls ih =>
        simp only [List.countP_cons, List.filter_cons, List.map_cons, List.sum_cons,
          Function.comp_apply]
        by_cases hl : l.1 ∈ U
        · simp only [hl, not_true_eq_false, false_and, decide_false, Bool.false_eq_true,
            ↓reduceIte, add_zero, decide_true, List.map_cons, List.sum_cons, Function.comp_apply]
          have hlit : eval (bitPoint x) (Literal.truthPoly R l) =
              eval (bitPoint (proj x)) (Literal.truthPoly R l) := by
            rcases l with ⟨u, b⟩
            rw [eval_bitPoint_truthPoly, eval_bitPoint_truthPoly]
            simp [proj, hl]
          rw [hlit]
          linear_combination ih
        · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true,
            true_and]
          rcases l with ⟨u, _ | _⟩
          · simp only [decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            have hlit : eval (bitPoint (proj x)) (Literal.truthPoly R (u, false)) = 1 := by
              rw [eval_bitPoint_truthPoly]; simp [proj, hl]
            rw [hlit]
            linear_combination ih
          · simp only [Bool.true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
            have hlit : eval (bitPoint (proj x)) (Literal.truthPoly R (u, true)) = 0 := by
              rw [eval_bitPoint_truthPoly]; simp [proj, hl]
            rw [hlit, zero_add]
            exact ih
    | clause c =>
      have hcφ : c ∈ φ := hf c rfl
      simp only [projFactor, GenFactor.toPoly, eval_bitPoint_toPoly_toIneq_eq_sum]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlu : l.1 ∈ U :=
        List.mem_toFinset.2 (CNF.mem_vars.2 ⟨c, hcφ, l.2, List.mem_toFinset.1 hl⟩)
      simp [proj, hlu]
  have heval_term (x : V → Bool) (t : GenTerm V R) (ht : t.Valid φ) :
      ((projTerm t).map fun s => eval (bitPoint x) s.toPoly).getD 0 =
        eval (bitPoint (proj x)) t.toPoly := by
    dsimp only [projTerm]
    split_ifs with hkill
    · obtain ⟨v, hvpos, hvU⟩ := hkill
      simp only [Option.map_none, Option.getD_none, GenTerm.toPoly, map_mul, eval_bitPoint_junta]
      have hnot : ¬ ((∀ u ∈ t.pos, proj x u = true) ∧ ∀ u ∈ t.neg, proj x u = false) := fun h => by
        have := h.1 v hvpos
        simp [proj, hvU] at this
      simp [hnot]
    · push Not at hkill
      simp only [Option.map_some, Option.getD_some, GenTerm.toPoly, map_mul, eval_C,
        heval_factor x t.factor ht.2]
      congr 1
      congr 1
      rw [eval_bitPoint_junta, eval_bitPoint_junta]
      have hiff : ((∀ u ∈ t.pos ∩ U, x u = true) ∧ ∀ u ∈ t.neg ∩ U, x u = false) ↔
          ((∀ u ∈ t.pos, proj x u = true) ∧ ∀ u ∈ t.neg, proj x u = false) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun u hu => ?_, fun u hu => ?_⟩
          · have huU := hkill u hu
            simp [proj, huU, h1 u (Finset.mem_inter.2 ⟨hu, huU⟩)]
          · by_cases huU : u ∈ U
            · simp [proj, huU, h2 u (Finset.mem_inter.2 ⟨hu, huU⟩)]
            · simp [proj, huU]
        · rintro ⟨h1, h2⟩
          refine ⟨fun u hu => ?_, fun u hu => ?_⟩
          · have hu' := Finset.mem_inter.1 hu
            simpa [proj, hu'.2] using h1 u hu'.1
          · have hu' := Finset.mem_inter.1 hu
            simpa [proj, hu'.2] using h2 u hu'.1
      by_cases h1 : (∀ u ∈ t.pos ∩ U, x u = true) ∧ ∀ u ∈ t.neg ∩ U, x u = false
      · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.2 h))]
  refine ⟨L', ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, hst⟩ := List.mem_filterMap.1 hs
    dsimp only [projTerm] at hst
    by_cases hkill : ∃ v ∈ t.pos, v ∉ U
    · simp [hkill] at hst
    · simp only [hkill, ↓reduceIte, Option.some.injEq] at hst
      subst hst
      refine ⟨(hL.1 t ht).1, fun c hc => ?_⟩
      cases hf : t.factor with
      | boxSum _ _ => simp [projFactor, hf] at hc
      | clause c' =>
        simp only [projFactor, hf, GenFactor.clause.injEq] at hc
        subst hc
        exact (hL.1 t ht).2 c' hf
  · rw [map_list_sum, List.map_map]
    have haux : ∀ (l : List (GenTerm V R)), (∀ t ∈ l, t.Valid φ) →
        ((l.filterMap projTerm).map (eval (bitPoint x) ∘ GenTerm.toPoly)).sum =
          (l.map fun t => eval (bitPoint (proj x)) t.toPoly).sum := fun l hl => by
      induction l with
      | nil => simp
      | cons t ts ih =>
        have hts := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
        have ht := heval_term x t (hl t List.mem_cons_self)
        cases hpt : projTerm t with
        | none =>
          rw [hpt] at ht
          simp only [List.filterMap_cons, hpt, List.map_cons, List.sum_cons, hts]
          simp only [Option.map_none, Option.getD_none] at ht
          rw [← ht, zero_add]
        | some s =>
          rw [hpt] at ht
          simp only [List.filterMap_cons, hpt, List.map_cons, List.sum_cons,
            Function.comp_apply, hts]
          simp only [Option.map_some, Option.getD_some] at ht
          rw [ht]
    have hmap : (L.map fun t => eval (bitPoint (proj x)) t.toPoly) =
        (L.map GenTerm.toPoly).map (eval (bitPoint (proj x))) := by
      rw [List.map_map]; rfl
    rw [haux L hL.1, hmap, ← map_list_sum, hL.2 (proj x)]
  · intro s hs l hl
    obtain ⟨t, -, hst⟩ := List.mem_filterMap.1 hs
    dsimp only [projTerm] at hst
    by_cases hkill : ∃ v ∈ t.pos, v ∉ U
    · simp [hkill] at hst
    · simp only [hkill, ↓reduceIte, Option.some.injEq] at hst
      subst hst
      rcases l with ⟨v, β⟩
      rw [GenTerm.mem_lits_iff] at hl
      refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
      rcases hl with ⟨-, hv⟩ | ⟨-, hv⟩
      · exact (Finset.mem_inter.1 hv).2
      · exact (Finset.mem_inter.1 hv).2
  · have haux : ∀ (l : List (GenTerm V R)),
        (l.filterMap projTerm).countP (fun t => d < t.juntaDegree) ≤
          l.countP (fun t => d < t.juntaDegree) := fun l => by
      induction l with
      | nil => simp
      | cons t ts ih =>
        dsimp only [List.filterMap_cons, List.countP_cons]
        cases hpt : projTerm t with
        | none =>
          simp only [List.countP_cons] at ih ⊢
          omega
        | some s =>
          simp only [List.countP_cons]
          have hdeg : s.juntaDegree ≤ t.juntaDegree := by
            dsimp only [projTerm] at hpt
            by_cases hkill : ∃ v ∈ t.pos, v ∉ U
            · simp [hkill] at hpt
            · simp only [hkill, ↓reduceIte, Option.some.injEq] at hpt
              subst hpt
              exact Nat.add_le_add (Finset.card_le_card Finset.inter_subset_left)
                (Finset.card_le_card Finset.inter_subset_left)
          by_cases hs : d < s.juntaDegree
          · have ht : d < t.juntaDegree := lt_of_lt_of_le hs hdeg
            simp [hs, ht]
            omega
          · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte, add_zero]
            omega
    exact haux L

/-- Restrict a generalized refutation of `φ` by setting variable `v` to `γ`. Every term whose
conical junta contains `(v, !γ)` vanishes, and no surviving term increases its junta degree. -/
private theorem genRefutation_restrict [LinearOrder R] {φ : CNF V} {L : List (GenTerm V R)}
    (hL : GenRefutation φ L) (v : V) (γ : Bool) (d : ℕ) :
    ∃ L' : List (GenTerm V R), GenRefutation (φ.restrict v γ) L' ∧
      L'.countP (fun t => d < t.juntaDegree) ≤
        L.countP (fun t => (v, !γ) ∉ t.lits ∧ d < t.juntaDegree) := by
  let restFactor : GenFactor V → GenFactor V
    | .boxSum m ls =>
      .boxSum (m + ls.countP fun l => decide (l = (v, γ)))
        (ls.filter fun l => decide (l.1 ≠ v))
    | .clause c =>
      if (v, γ) ∈ c then
        .boxSum 0 (((c.toFinset.erase (v, γ)).filter fun l => l.1 ≠ v).toList)
      else
        .clause (c.filter (· ≠ (v, !γ)))
  let restTerm (t : GenTerm V R) : Option (GenTerm V R) :=
    if (v, !γ) ∈ t.lits then none
    else some ⟨t.pos.erase v, t.neg.erase v,
      t.disjoint.mono (Finset.erase_subset v _) (Finset.erase_subset v _),
      t.weight, restFactor t.factor⟩
  let L' : List (GenTerm V R) := L.filterMap restTerm
  have heval_factor (x : V → Bool) (f : GenFactor V) :
      eval (bitPoint x) ((restFactor f).toPoly R) =
        eval (bitPoint (Function.update x v γ)) (f.toPoly R) := by
    cases f with
    | boxSum m ls =>
      simp only [restFactor, GenFactor.toPoly, map_add, eval_C, map_list_sum, List.map_map,
        Nat.cast_add]
      rw [add_assoc]
      congr 1
      induction ls with
      | nil => simp
      | cons l ls ih =>
        simp only [List.countP_cons, List.filter_cons, List.map_cons, List.sum_cons,
          Function.comp_apply]
        by_cases hlv : l.1 = v
        · rcases l with ⟨u, b⟩
          dsimp only at hlv
          subst hlv
          by_cases hb : b = γ
          · subst hb
            simp only [decide_true, ↓reduceIte, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true, Nat.cast_add, Nat.cast_one]
            have hlit :
                eval (bitPoint (Function.update x u b)) (Literal.truthPoly R (u, b)) = 1 := by
              rw [eval_bitPoint_truthPoly]; simp
            rw [hlit]
            linear_combination ih
          · have hneq : (u, b) ≠ (u, γ) := fun h => hb (congrArg Prod.snd h)
            simp only [hneq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, ne_eq,
              not_true_eq_false]
            have hlit :
                eval (bitPoint (Function.update x u γ)) (Literal.truthPoly R (u, b)) = 0 := by
              rw [eval_bitPoint_truthPoly]
              simp [Ne.symm hb]
            rw [hlit, zero_add]
            exact ih
        · have hneq : l ≠ (v, γ) := fun h => hlv (congrArg Prod.fst h)
          have hdec : decide (l.1 ≠ v) = true := decide_eq_true hlv
          have hdec' : decide (l = (v, γ)) = false := decide_eq_false hneq
          simp only [hdec', Bool.false_eq_true, ↓reduceIte, add_zero, hdec, List.map_cons,
            List.sum_cons, Function.comp_apply]
          have hlit : eval (bitPoint x) (Literal.truthPoly R l) =
              eval (bitPoint (Function.update x v γ)) (Literal.truthPoly R l) := by
            rcases l with ⟨u, b⟩
            rw [eval_bitPoint_truthPoly, eval_bitPoint_truthPoly]
            simp [Function.update, hlv]
          rw [hlit]
          linear_combination ih
    | clause c =>
      dsimp only [restFactor]
      split_ifs with hsat
      · simp only [GenFactor.toPoly, Nat.cast_zero, C_0, zero_add,
          eval_bitPoint_toPoly_toIneq_eq_sum]
        rw [← Finset.add_sum_erase _ _ (List.mem_toFinset.2 hsat)]
        have h1 : (if Function.update x v γ v = γ then (1 : R) else 0) = 1 := by simp
        rw [h1, add_sub_cancel_left]
        rw [map_list_sum, List.map_map, Finset.sum_map_toList]
        have hsum_eq : ∑ l ∈ c.toFinset.erase (v, γ),
              (if Function.update x v γ l.1 = l.2 then (1 : R) else 0) =
            ∑ l ∈ (c.toFinset.erase (v, γ)).filter (fun l => l.1 ≠ v),
              (if Function.update x v γ l.1 = l.2 then (1 : R) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l hl => ?_
          by_cases hlv : l.1 = v
          · rw [ite_eq_right (not_not.2 hlv)]
            have hneγ : l.2 ≠ γ := by
              intro hb
              have : l = (v, γ) := Prod.ext hlv hb
              exact (Finset.mem_erase.1 hl).1 this
            rw [hlv, Function.update_self, ite_eq_right (Ne.symm hneγ)]
          · rw [ite_eq_left hlv]
        rw [hsum_eq]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlv : l.1 ≠ v := (Finset.mem_filter.1 hl).2
        rcases l with ⟨u, b⟩
        dsimp only at hlv
        simp only [Function.comp_apply, eval_bitPoint_truthPoly, Function.update_of_ne hlv]
      · simp only [GenFactor.toPoly, eval_bitPoint_toPoly_toIneq_eq_sum]
        congr 1
        have hsub : (c.filter (· ≠ (v, !γ))).toFinset = c.toFinset.erase (v, !γ) := by
          ext l; simp [and_comm]
        rw [hsub]
        have hupd : ∑ l ∈ c.toFinset.erase (v, !γ), (if x l.1 = l.2 then (1 : R) else 0) =
            ∑ l ∈ c.toFinset.erase (v, !γ),
              (if Function.update x v γ l.1 = l.2 then (1 : R) else 0) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hne : l.1 ≠ v := by
            intro hlv
            rcases l with ⟨u, b⟩
            dsimp only at hlv; subst hlv
            by_cases hb : b = γ
            · subst hb; exact hsat (List.mem_toFinset.1 (Finset.mem_erase.1 hl).2)
            · have hb' : b = !γ := by cases b <;> cases γ <;> simp_all
              subst hb'
              exact (Finset.mem_erase.1 hl).1 rfl
          simp [Function.update, hne]
        rw [hupd]
        by_cases hmem : (v, !γ) ∈ c.toFinset
        · rw [← Finset.add_sum_erase _ _ hmem]
          have hfalse : γ ≠ !γ := by cases γ <;> simp
          simp [hfalse]
        · rw [Finset.erase_eq_of_notMem hmem]
  have heval_term (x : V → Bool) (t : GenTerm V R) :
      ((restTerm t).map fun s => eval (bitPoint x) s.toPoly).getD 0 =
        eval (bitPoint (Function.update x v γ)) t.toPoly := by
    dsimp only [restTerm]
    have hkill_iff : (v, !γ) ∈ t.lits ↔ (γ = false ∧ v ∈ t.pos) ∨ (γ = true ∧ v ∈ t.neg) := by
      rw [GenTerm.mem_lits_iff]
      cases γ <;> simp
    split_ifs with hkill
    · simp only [Option.map_none, Option.getD_none, GenTerm.toPoly, ← eval_bitPoint_substVar,
        map_mul, substVar_junta, ite_eq_left (hkill_iff.1 hkill), mul_zero, zero_mul, map_zero]
    · simp only [Option.map_some, Option.getD_some, GenTerm.toPoly, map_mul, eval_C,
        heval_factor x t.factor]
      congr 1
      congr 1
      rw [← eval_bitPoint_substVar, substVar_junta, ite_eq_right (fun h => hkill (hkill_iff.2 h))]
  refine ⟨L', ⟨?_, fun x => ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨t, ht, hst⟩ := List.mem_filterMap.1 hs
    dsimp only [restTerm] at hst
    by_cases hkill : (v, !γ) ∈ t.lits
    · simp [hkill] at hst
    · simp only [hkill, ↓reduceIte, Option.some.injEq] at hst
      subst hst
      refine ⟨(hL.1 t ht).1, fun c hc => ?_⟩
      cases hf : t.factor with
      | boxSum _ _ => simp [restFactor, hf] at hc
      | clause c0 =>
        simp only [restFactor, hf] at hc
        by_cases hsat : (v, γ) ∈ c0
        · simp [hsat] at hc
        · simp only [hsat, ↓reduceIte, GenFactor.clause.injEq] at hc
          subst hc
          exact CNF.mem_restrict.2 ⟨c0, (hL.1 t ht).2 c0 hf, hsat, rfl⟩
  · rw [map_list_sum, List.map_map]
    have haux : ∀ (l : List (GenTerm V R)),
        ((l.filterMap restTerm).map (eval (bitPoint x) ∘ GenTerm.toPoly)).sum =
          (l.map fun t => eval (bitPoint (Function.update x v γ)) t.toPoly).sum := fun l => by
      induction l with
      | nil => simp
      | cons t ts ih =>
        have ht := heval_term x t
        cases hrt : restTerm t with
        | none =>
          rw [hrt] at ht
          simp only [List.filterMap_cons, hrt, List.map_cons, List.sum_cons, ih]
          simp only [Option.map_none, Option.getD_none] at ht
          rw [← ht, zero_add]
        | some s =>
          rw [hrt] at ht
          simp only [List.filterMap_cons, hrt, List.map_cons, List.sum_cons,
            Function.comp_apply, ih]
          simp only [Option.map_some, Option.getD_some] at ht
          rw [ht]
    have hmap : (L.map fun t => eval (bitPoint (Function.update x v γ)) t.toPoly) =
        (L.map GenTerm.toPoly).map (eval (bitPoint (Function.update x v γ))) := by
      rw [List.map_map]; rfl
    rw [haux L, hmap, ← map_list_sum, hL.2 (Function.update x v γ)]
  · have haux : ∀ (l : List (GenTerm V R)),
        (l.filterMap restTerm).countP (fun t => d < t.juntaDegree) ≤
          l.countP (fun t => (v, !γ) ∉ t.lits ∧ d < t.juntaDegree) := fun l => by
      induction l with
      | nil => simp
      | cons t ts ih =>
        dsimp only [List.filterMap_cons]
        by_cases hkill : (v, !γ) ∈ t.lits
        · have hrt : restTerm t = none := by simp [restTerm, hkill]
          rw [hrt, List.countP_cons]
          simp only [hkill, not_true_eq_false, false_and, decide_false, Bool.false_eq_true,
            ↓reduceIte, add_zero]
          exact ih
        · let s : GenTerm V R := ⟨t.pos.erase v, t.neg.erase v,
            t.disjoint.mono (Finset.erase_subset v _) (Finset.erase_subset v _),
            t.weight, restFactor t.factor⟩
          have hrt : restTerm t = some s := by simp [restTerm, hkill, s]
          rw [hrt, List.countP_cons, List.countP_cons]
          have hdeg : s.juntaDegree ≤ t.juntaDegree :=
            Nat.add_le_add Finset.card_erase_le Finset.card_erase_le
          by_cases hs : d < s.juntaDegree
          · have ht : d < t.juntaDegree := lt_of_lt_of_le hs hdeg
            simp [hs, hkill, ht]
            omega
          · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte, add_zero]
            omega
    exact haux L

/-- Base case: if every term of a generalized refutation of `φ` has junta degree at most `d`,
then `φ` has a standard Sherali–Adams refutation of degree at most `d + 1`. -/
private theorem refutableInDegree_of_genRefutation_narrow [LinearOrder R] [IsStrictOrderedRing R]
    {φ : CNF V} {L : List (GenTerm V R)} {d : ℕ} (hL : GenRefutation φ L)
    (hnarrow : ∀ t ∈ L, t.juntaDegree ≤ d) :
    RefutableInDegree (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) (d + 1) := by
  let expand (t : GenTerm V R) : List (Term V R) :=
    match t.factor with
    | .boxSum m ls =>
      ⟨t.pos, t.neg, t.disjoint, t.weight * (m : R), none⟩ ::
        ls.map fun l => ⟨t.pos, t.neg, t.disjoint, t.weight, some (l.truthPoly R)⟩
    | .clause c => [⟨t.pos, t.neg, t.disjoint, t.weight, some c.toIneq.toPoly⟩]
  have hexp_sum (t : GenTerm V R) : ((expand t).map Term.toPoly).sum = t.toPoly := by
    cases hf : t.factor with
    | boxSum m ls =>
      simp only [expand, hf, List.map_cons, List.sum_cons, List.map_map, Term.toPoly_none,
        GenTerm.toPoly, GenFactor.toPoly, map_mul, map_natCast, mul_add]
      congr 1
      · ring
      · clear hf
        induction ls with
        | nil => simp
        | cons l ls ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, Term.toPoly_some,
            mul_add] at ih ⊢
          rw [ih]
    | clause c =>
      simp [expand, hf, GenTerm.toPoly, GenFactor.toPoly]
  refine RefutableInDegree.of_eval_bitPoint (L.flatMap expand) ?_ ?_ ?_ fun x => ?_
  · intro s hs f hf
    obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hs
    cases htf : t.factor with
    | boxSum m ls =>
      simp only [expand, htf, List.mem_cons, List.mem_map] at hst
      rcases hst with rfl | ⟨l, -, rfl⟩
      · simp at hf
      · simp only [Option.some.injEq] at hf; subst hf
        rcases l with ⟨u, _ | _⟩
        · simpa [Literal.truthPoly] using SOS.Psatz.one_sub_X_mem_cnfIneqs (R := R) φ u
        · simpa [Literal.truthPoly] using SOS.Psatz.X_mem_cnfIneqs (R := R) φ u
    | clause c =>
      simp only [expand, htf, List.mem_singleton] at hst
      subst hst
      simp only [Option.some.injEq] at hf; subst hf
      exact SOS.Psatz.toPoly_mem_cnfIneqs ((hL.1 t ht).2 c htf)
  · intro s hs
    obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hs
    cases htf : t.factor with
    | boxSum m ls =>
      simp only [expand, htf, List.mem_cons, List.mem_map] at hst
      rcases hst with rfl | ⟨l, -, rfl⟩
      · exact mul_nonneg (hL.1 t ht).1 (Nat.cast_nonneg m)
      · exact (hL.1 t ht).1
    | clause c =>
      simp only [expand, htf, List.mem_singleton] at hst; subst hst
      exact (hL.1 t ht).1
  · intro s hs
    obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hs
    have hd := hnarrow t ht
    cases htf : t.factor with
    | boxSum m ls =>
      simp only [expand, htf, List.mem_cons, List.mem_map] at hst
      rcases hst with rfl | ⟨l, -, rfl⟩
      · simp only [Term.degree_none]
        exact hd.trans (Nat.le_succ d)
      · simp only [Term.degree_some]
        have hl := Literal.totalDegree_truthPoly_le (R := R) l
        simp only [GenTerm.juntaDegree] at hd
        omega
    | clause c =>
      simp only [expand, htf, List.mem_singleton] at hst; subst hst
      simp only [Term.degree_some]
      have hc := Ineq.totalDegree_toPoly_le (R := R) c.toIneq
      simp only [GenTerm.juntaDegree] at hd
      omega
  · have hflat : ((L.flatMap expand).map Term.toPoly).sum = (L.map GenTerm.toPoly).sum := by
      have haux : ∀ (l : List (GenTerm V R)),
          ((l.flatMap expand).map Term.toPoly).sum = (l.map GenTerm.toPoly).sum := fun l => by
        induction l with
        | nil => simp
        | cons t ts ih => simp [List.flatMap_cons, ih, hexp_sum t]
      exact haux L
    rw [hflat]
    exact hL.2 x

private theorem sum_countP_mem_lits_eq (U : Finset (Literal V)) :
    ∀ F : List (GenTerm V R), (∀ t ∈ F, ∀ l ∈ t.lits, l ∈ U) →
      ∑ l ∈ U, F.countP (fun t => l ∈ t.lits) = (F.map GenTerm.juntaDegree).sum
  | [], _ => by simp
  | t :: F, hF => by
    simp only [List.countP_cons, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [sum_countP_mem_lits_eq U F fun s hs => hF s (List.mem_cons_of_mem _ hs), add_comm]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id, ← t.card_lits]
    congr 1
    ext l
    simp only [decide_eq_true_eq, Finset.mem_filter, and_iff_right_iff_imp]
    exact hF t List.mem_cons_self l

private theorem exists_lt_countP_lits (U : Finset (Literal V)) (d : ℕ) (F : List (GenTerm V R))
    (hF : ∀ t ∈ F, ∀ l ∈ t.lits, l ∈ U) (hwide : ∀ t ∈ F, d < t.juntaDegree) (hne : F ≠ []) :
    ∃ l ∈ U, d * F.length < F.countP (fun t => l ∈ t.lits) * U.card := by
  by_contra! h
  have hsum := sum_countP_mem_lits_eq U F hF
  have hle : (F.map GenTerm.juntaDegree).sum * U.card ≤ U.card * (d * F.length) := by
    rw [← hsum, Finset.sum_mul]
    exact (Finset.sum_le_sum h).trans (by simp)
  have hge : F.length * (d + 1) ≤ (F.map GenTerm.juntaDegree).sum := by
    have := List.sum_le_sum (l := F) (f := fun _ => d + 1) (g := GenTerm.juntaDegree)
      fun t ht => hwide t ht
    simpa using this
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil F hne
  have hU : 0 < U.card := by
    have hcard : 0 < #t.lits := by rw [t.card_lits]; have := hwide t ht; omega
    obtain ⟨l, hl⟩ := Finset.card_pos.1 hcard
    exact Finset.card_pos.2 ⟨l, hF t ht l hl⟩
  have hlen : 0 < F.length := List.length_pos_iff.2 hne
  have key := (Nat.mul_le_mul_right U.card hge).trans hle
  have := Nat.mul_pos hlen hU
  nlinarith

/-- Induction behind `RefutableInDegree.of_refutableInSize`, tracking the number `n` of remaining
variables and the count of terms with junta degree greater than `d`. -/
private theorem refutableInDegree_of_wide_count [LinearOrder R] [IsStrictOrderedRing R]
    (N d : ℕ) :
    ∀ (n : ℕ) (φ : CNF V) (L : List (GenTerm V R)) (b : ℕ),
      φ.vars.toFinset.card ≤ n → n ≤ N → GenRefutation φ L →
      L.countP (fun t => d < t.juntaDegree) * (2 * N - d) ^ b < (2 * N) ^ b →
      RefutableInDegree (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) (d + 1 + b) := by
  intro n
  induction n with
  | zero =>
    intro φ L b hn _ hL _
    obtain ⟨L', hL', hU', _⟩ := genRefutation_project_vars hL d
    have hnarrow : ∀ t ∈ L', t.juntaDegree ≤ d := fun t ht => by
      have hcard : #t.lits ≤ #(φ.vars.toFinset ×ˢ (Finset.univ : Finset Bool)) :=
        Finset.card_le_card (hU' t ht)
      rw [t.card_lits, Finset.card_product, Finset.card_univ, Fintype.card_bool] at hcard
      omega
    exact (refutableInDegree_of_genRefutation_narrow hL' hnarrow).mono le_rfl le_rfl (by omega)
  | succ n ih =>
    intro φ L b hn hnN hL hcount
    obtain ⟨L, hL, hU, hcnt_le⟩ := genRefutation_project_vars hL d
    have hcount' : L.countP (fun t => d < t.juntaDegree) * (2 * N - d) ^ b < (2 * N) ^ b :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hcnt_le) hcount
    set f := L.countP (fun t => d < t.juntaDegree) with hf
    rcases Nat.eq_zero_or_pos f with hf0 | hfpos
    · have hnarrow : ∀ t ∈ L, t.juntaDegree ≤ d := fun t ht => by
        have := List.countP_eq_zero.1 hf0 t ht
        simp only [decide_eq_true_eq, not_lt] at this
        exact this
      exact (refutableInDegree_of_genRefutation_narrow hL hnarrow).mono le_rfl le_rfl (by omega)
    set F := L.filter (fun t => d < t.juntaDegree)
    have hFlen : F.length = f := by rw [hf, List.countP_eq_length_filter]
    have hFne : F ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨⟨v, β⟩, hvU, hmany⟩ := exists_lt_countP_lits _ d F
      (fun t ht => hU t (List.mem_filter.1 ht).1)
      (fun t ht => by simpa using (List.mem_filter.1 ht).2) hFne
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, hFlen] at hmany
    have hv : v ∈ φ.vars.toFinset := (Finset.mem_product.1 hvU).1
    have hdN : d < 2 * N := by
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil F hFne
      have ht' := List.mem_filter.1 ht
      have hcard : #t.lits ≤ #(φ.vars.toFinset ×ˢ (Finset.univ : Finset Bool)) :=
        Finset.card_le_card (hU t ht'.1)
      rw [t.card_lits, Finset.card_product, Finset.card_univ, Fintype.card_bool] at hcard
      simp only [decide_eq_true_eq] at ht'
      omega
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := b) fun hb => by
      simp only [hb, pow_zero, mul_one, Nat.lt_one_iff] at hcount'
      omega
    have hvars (γ : Bool) : (φ.restrict v γ).vars.toFinset.card ≤ n := by
      have := (Finset.card_le_card (CNF.vars_restrict_subset (b := γ))).trans_eq
        (Finset.card_erase_of_mem hv)
      omega
    -- Branch 1: setting `v := !β` kills every term whose junta contains `(v, β)`.
    obtain ⟨L₁, hL₁, hcnt₁⟩ := genRefutation_restrict hL v (!β) d
    rw [Bool.not_not] at hcnt₁
    have hsplit := List.countP_and_not_add_countP_and (fun t : GenTerm V R => d < t.juntaDegree)
      (fun t : GenTerm V R => (v, β) ∈ t.lits) L
    have hcntF : F.countP (fun t => (v, β) ∈ t.lits) =
        L.countP (fun t => d < t.juntaDegree ∧ (v, β) ∈ t.lits) := by
      rw [List.countP_filter]
      congr 1 with t : 1
      simp [Bool.and_comm]
    rw [hcntF] at hmany
    have hdeg₁ : RefutableInDegree (SOS.Psatz.cnfIneqs (φ.restrict v (!β)))
        (SOS.Psatz.booleanAxioms V R) (d + 1 + b) := by
      refine ih (φ.restrict v (!β)) L₁ b (hvars (!β)) (by omega) hL₁ ?_
      have hswap : L.countP (fun t => (v, β) ∉ t.lits ∧ d < t.juntaDegree) =
          L.countP (fun t => d < t.juntaDegree ∧ (v, β) ∉ t.lits) := by
        congr 1 with t : 1; simp [Bool.and_comm]
      rw [hswap] at hcnt₁
      have hf₁ : L₁.countP (fun t => d < t.juntaDegree) * (2 * N) < f * (2 * N - d) := by
        have h₂ : L₁.countP (fun t => d < t.juntaDegree) +
            L.countP (fun t => d < t.juntaDegree ∧ (v, β) ∈ t.lits) ≤ f := by
          simp only [hf]; omega
        have hNle : φ.vars.toFinset.card ≤ N := by omega
        rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
        nlinarith
      refine Nat.lt_of_mul_lt_mul_right (a := 2 * N) ?_
      rw [pow_succ, pow_succ] at hcount'
      linarith [Nat.mul_lt_mul_of_pos_right hf₁
        (Nat.pow_pos (n := b) (by omega : 0 < 2 * N - d))]
    -- Branch 2: setting `v := β` keeps at most `f` wide terms over fewer variables.
    obtain ⟨L₂, hL₂, hcnt₂⟩ := genRefutation_restrict hL v β d
    have hdeg₂ : RefutableInDegree (SOS.Psatz.cnfIneqs (φ.restrict v β))
        (SOS.Psatz.booleanAxioms V R) (d + 1 + (b + 1)) := by
      refine ih (φ.restrict v β) L₂ (b + 1) (hvars β) (by omega) hL₂ ?_
      refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) hcount'
      exact hcnt₂.trans (List.countP_mono_left fun t _ ht => by
        simp only [decide_eq_true_eq] at ht ⊢
        exact ht.2)
    exact RefutableInDegree.of_restrict (w := d + 1 + b) hdeg₁ hdeg₂

/-- **Refutations with few terms can be made low-degree**: if `φ` has at most `N` variables,
admits a Sherali–Adams refutation of size at most `s`, and `s * (2 * N - d) ^ b < (2 * N) ^ b`,
then `φ` has a Sherali–Adams refutation of degree at most `d + 1 + b`. -/
theorem RefutableInDegree.of_refutableInSize [LinearOrder R] [IsStrictOrderedRing R]
    {φ : CNF V} {s N d b : ℕ} (hN : φ.vars.toFinset.card ≤ N)
    (hs : RefutableInSize (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) s)
    (hsdb : s * (2 * N - d) ^ b < (2 * N) ^ b) :
    RefutableInDegree (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) (d + 1 + b) := by
  obtain ⟨_, r, hr⟩ := refutableInSize_iff.1 hs
  obtain ⟨L, hL, hlen⟩ := exists_genRefutation_of_refutation r
  refine refutableInDegree_of_wide_count N d N φ L b hN le_rfl hL ?_
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (List.countP_le_length.trans (hlen ▸ hr))) hsdb

/-- **The Sherali–Adams size–degree tradeoff**: a CNF formula on at most `N` variables with a
Sherali–Adams refutation of size `s` has a Sherali–Adams refutation of degree `w` with
`w ≤ 2 √(2 N log s) + 3`. -/
theorem exists_refutableInDegree_le_of_refutableInSize [LinearOrder R] [IsStrictOrderedRing R]
    {φ : CNF V} {s N : ℕ} (hN : φ.vars.toFinset.card ≤ N)
    (hs : RefutableInSize (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) s) :
    ∃ w : ℕ, RefutableInDegree (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) w ∧
      (w : ℝ) ≤ 2 * √(2 * N * Real.log s) + 3 := by
  obtain ⟨deg, r, hr⟩ := refutableInSize_iff.1 hs
  have hpos_s : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    have hnil : r.terms = [] := List.eq_nil_of_length_eq_zero (by
      have : r.terms.length ≤ 0 := hs0 ▸ hr
      omega)
    have hreq := congrArg (eval (bitPoint fun _ : V => false)) r.eq
    rw [hnil, List.map_nil, List.sum_nil, add_zero, map_list_sum, List.map_map, map_neg,
      map_one] at hreq
    have heq0 : (r.eqTerms.map (eval (bitPoint fun _ : V => false) ∘ fun p => p.1 * p.2)).sum = 0 :=
      List.sum_eq_zero (List.forall_mem_map.2 fun p hp => by
        obtain ⟨u, hu⟩ := SOS.Psatz.mem_booleanAxioms.1 (r.eqTerm_mem p hp)
        dsimp only [Function.comp_def]
        rw [map_mul, ← hu]
        have hbool := Algebraic.eval_boolAxiom (R := R) (fun _ : V => false) u
        rw [Algebraic.boolAxiom] at hbool
        rw [hbool, mul_zero])
    rw [heq0] at hreq
    linarith [zero_lt_one (α := R)]
  have hL_nonneg : 0 ≤ 2 * (N : ℝ) * Real.log s := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hpos_s
    have := Real.log_nonneg this
    positivity
  by_cases hN0 : N = 0
  · subst hN0
    obtain ⟨L, hL, _⟩ := exists_genRefutation_of_refutation r
    obtain ⟨L', hL', hU', _⟩ := genRefutation_project_vars hL 0
    have hnarrow : ∀ t ∈ L', t.juntaDegree ≤ 0 := fun t ht => by
      have hcard : #t.lits ≤ #(φ.vars.toFinset ×ˢ (Finset.univ : Finset Bool)) :=
        Finset.card_le_card (hU' t ht)
      rw [t.card_lits, Finset.card_product, Finset.card_univ, Fintype.card_bool] at hcard
      omega
    refine ⟨1, refutableInDegree_of_genRefutation_narrow hL' hnarrow, ?_⟩
    simp only [Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, zero_add]
    norm_num
  by_cases hs1 : s ≤ 1
  · have hs_eq : s = 1 := by omega
    have hsdb : s * (2 * N - 1) ^ 1 < (2 * N) ^ 1 := by
      rw [hs_eq, one_mul, pow_one, pow_one]
      omega
    refine ⟨1 + 1 + 1, RefutableInDegree.of_refutableInSize hN hs hsdb, ?_⟩
    rw [hs_eq]
    simp
  push Not at hs1
  set L := 2 * (N : ℝ) * Real.log s with hLdef
  have hLpos : 0 < L := by
    have : 0 < Real.log s := Real.log_pos (by exact_mod_cast hs1)
    have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    positivity
  set d := ⌈√L⌉₊ with hd
  set b := ⌊L / d⌋₊ + 1 with hb
  have hsqrt : 0 < √L := Real.sqrt_pos.2 hLpos
  have hdpos : (0 : ℝ) < d := hsqrt.trans_le (Nat.le_ceil _)
  have hLd : L / d ≤ √L := by
    rw [div_le_iff₀ hdpos]
    calc L = √L * √L := (Real.mul_self_sqrt hLpos.le).symm
      _ ≤ √L * d := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hsqrt.le
  have hsdb : s * (2 * N - d) ^ b < (2 * N) ^ b := by
    rcases le_or_gt (2 * N) d with hdN | hdN
    · rw [Nat.sub_eq_zero_of_le hdN, zero_pow (by omega), mul_zero]
      have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
      positivity
    have hN' : (0 : ℝ) < 2 * N := by
      have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
      positivity
    have hdb : L < d * b := by
      rw [← div_lt_iff₀' hdpos]
      exact_mod_cast Nat.lt_floor_add_one (L / d)
    have h1 : ((2 * N - d : ℕ) : ℝ) = 2 * N * (1 - d / (2 * N)) := by
      rw [Nat.cast_sub hdN.le]
      field_simp
      push_cast
      ring
    have hx0 : 0 ≤ 1 - (d : ℝ) / (2 * N) := by
      rw [sub_nonneg, div_le_one hN']
      exact_mod_cast hdN.le
    have hx1 : 1 - (d : ℝ) / (2 * N) ≤ Real.exp (-(d / (2 * N))) := by
      linarith [Real.add_one_le_exp (-((d : ℝ) / (2 * N)))]
    have hexp : ((2 * N - d : ℕ) : ℝ) ^ b ≤ (2 * N) ^ b * Real.exp (b * -(d / (2 * N))) := by
      rw [h1, mul_pow, Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx1 b) (by positivity)
    have hlt : (s : ℝ) * Real.exp (b * -(d / (2 * N))) < 1 := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < s), ← Real.exp_add, Real.exp_lt_one_iff]
      have : Real.log s < d * b / (2 * N) := by
        rw [lt_div_iff₀ hN']
        linarith
      have h2 : (b : ℝ) * -(d / (2 * N)) = -(d * b / (2 * N)) := by ring
      linarith
    have : (s : ℝ) * ((2 * N - d : ℕ) : ℝ) ^ b < (2 * N) ^ b := by
      calc (s : ℝ) * ((2 * N - d : ℕ) : ℝ) ^ b
          ≤ s * ((2 * N) ^ b * Real.exp (b * -(d / (2 * N)))) := by gcongr
        _ = (2 * N) ^ b * (s * Real.exp (b * -(d / (2 * N)))) := by ring
        _ < (2 * N) ^ b * 1 := mul_lt_mul_of_pos_left hlt (by positivity)
        _ = (2 * N) ^ b := mul_one _
    exact_mod_cast this
  refine ⟨d + 1 + b, RefutableInDegree.of_refutableInSize hN hs hsdb, ?_⟩
  have hd' : (d : ℝ) ≤ √L + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg L)).le
  have hb' : (b : ℝ) ≤ √L + 1 := by
    rw [hb, Nat.cast_add, Nat.cast_one]
    linarith [(Nat.floor_le (div_nonneg hLpos.le hdpos.le)).trans hLd]
  push_cast
  linarith

/-- **Degree lower bounds imply exponential Sherali–Adams size lower bounds**: if `φ` has at most
`N` variables and every Sherali–Adams refutation of `φ` has degree at least `D ≥ 3`, then every
Sherali–Adams refutation of `φ` has at least `exp ((D - 3)² / (8 N))` conical-junta terms. -/
theorem exp_le_of_refutableInSize [LinearOrder R] [IsStrictOrderedRing R]
    {φ : CNF V} {N D s : ℕ} (hN : φ.vars.toFinset.card ≤ N)
    (hD : ∀ w, RefutableInDegree (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) w → D ≤ w)
    (hD3 : 3 ≤ D)
    (hs : RefutableInSize (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) s) :
    Real.exp (((D : ℝ) - 3) ^ 2 / (8 * N)) ≤ s := by
  obtain ⟨w, hw, hwle⟩ := exists_refutableInDegree_le_of_refutableInSize hN hs
  have he : (D : ℝ) ≤ w := by exact_mod_cast hD w hw
  have hs1 : (1 : ℝ) ≤ s := by
    obtain ⟨_, r, hr⟩ := refutableInSize_iff.1 hs
    by_contra hlt
    have hs0 : s = 0 := by
      have : (s : ℝ) < 1 := not_le.1 hlt
      exact_mod_cast (show (s : ℕ) < 1 by exact_mod_cast this) |> Nat.lt_one_iff.1
    have hnil : r.terms = [] := List.eq_nil_of_length_eq_zero (by
      have : r.terms.length ≤ 0 := hs0 ▸ hr; omega)
    have hreq := congrArg (eval (bitPoint fun _ : V => false)) r.eq
    rw [hnil, List.map_nil, List.sum_nil, add_zero, map_list_sum, List.map_map, map_neg,
      map_one] at hreq
    have heq0 : (r.eqTerms.map (eval (bitPoint fun _ : V => false) ∘ fun p => p.1 * p.2)).sum = 0 :=
      List.sum_eq_zero (List.forall_mem_map.2 fun p hp => by
        obtain ⟨u, hu⟩ := SOS.Psatz.mem_booleanAxioms.1 (r.eqTerm_mem p hp)
        dsimp only [Function.comp_def]
        rw [map_mul, ← hu]
        have hbool := Algebraic.eval_boolAxiom (R := R) (fun _ : V => false) u
        rw [Algebraic.boolAxiom] at hbool
        rw [hbool, mul_zero])
    rw [heq0] at hreq
    linarith [zero_lt_one (α := R)]
  have hlog := Real.log_nonneg hs1
  have hD3' : (3 : ℝ) ≤ D := by exact_mod_cast hD3
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simpa using hs1
  rw [← Real.exp_log (by linarith : (0 : ℝ) < s), Real.exp_le_exp,
    div_le_iff₀ (by positivity)]
  have hx : (D : ℝ) - 3 ≤ 2 * √(2 * N * Real.log s) := by linarith
  have hsq := pow_le_pow_left₀ (by linarith) hx 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  nlinarith

end SizeDegree

/-! ### Pigeonhole principle rank lower bound and Sum-of-Squares separation -/

section Pigeonhole

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private def matchToLocal {m n : ℕ} {S : Finset (Fin m × Fin n)} {P : Finset (Fin m)}
    (hSP : S.image Prod.fst ⊆ P) (f : P ↪ Fin n) : S → Bool :=
  fun e => decide (f ⟨e.1.1, hSP (Finset.mem_image_of_mem Prod.fst e.2)⟩ = e.1.2)

private def matchToTotal {m n : ℕ} {P : Finset (Fin m)} (f : P ↪ Fin n) :
    Fin m × Fin n → Bool :=
  fun e => if h : e.1 ∈ P then decide (f ⟨e.1, h⟩ = e.2) else false

private theorem card_embedding_fin_pos {m n : ℕ} (P : Finset (Fin m)) (hP : #P ≤ n) :
    0 < Fintype.card (P ↪ Fin n) := by
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  exact Nat.descFactorial_pos.2 hP

/-- Every injection `g : P' ↪ Fin n` extends to exactly `(n - #P').descFactorial (#P - #P')`
injections `f : P ↪ Fin n` when `P' ⊆ P`. -/
private theorem card_embedding_extensions {m n : ℕ} {P' P : Finset (Fin m)} (hPP' : P' ⊆ P)
    (g : P' ↪ Fin n) :
    #{f : P ↪ Fin n | ∀ x : P', f ⟨x.1, hPP' x.2⟩ = g x} =
      (n - #P').descFactorial (#P - #P') := by
  let D : Finset (Fin m) := P \ P'
  let Rng : Finset (Fin n) := Finset.univ.image g
  let Rem : Finset (Fin n) := Finset.univ \ Rng
  let e : {f : P ↪ Fin n // ∀ x : P', f ⟨x.1, hPP' x.2⟩ = g x} ≃ (D ↪ Rem) :=
    { toFun := fun f =>
        ⟨fun d =>
          ⟨f.1 ⟨d.1, (Finset.mem_sdiff.1 d.2).1⟩, by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
            obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hmem
            have hfx : f.1 ⟨x.1, hPP' x.2⟩ = f.1 ⟨d.1, (Finset.mem_sdiff.1 d.2).1⟩ := by
              rw [f.2 x, hx]
            have := congrArg Subtype.val (f.1.injective hfx)
            exact (Finset.mem_sdiff.1 d.2).2 (this ▸ x.2)⟩,
          fun d1 d2 h => by
            have := congrArg Subtype.val (f.1.injective (congrArg Subtype.val h))
            exact Subtype.ext this⟩
      invFun := fun h =>
        ⟨⟨fun x =>
            if hx : x.1 ∈ P' then g ⟨x.1, hx⟩
            else (h ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩).1,
          fun x1 x2 heq => by
            dsimp only at heq
            by_cases h1 : x1.1 ∈ P' <;> by_cases h2 : x2.1 ∈ P'
            · simp only [h1, h2, ↓reduceDIte] at heq
              exact Subtype.ext (Subtype.mk.inj (g.injective heq))
            · simp only [h1, h2, ↓reduceDIte] at heq
              have hmem : (h ⟨x2.1, Finset.mem_sdiff.2 ⟨x2.2, h2⟩⟩).1 ∈ Rem :=
                (h ⟨x2.1, Finset.mem_sdiff.2 ⟨x2.2, h2⟩⟩).2
              rw [← heq] at hmem
              exact absurd (Finset.mem_image_of_mem g (Finset.mem_univ ⟨x1.1, h1⟩))
                (Finset.mem_sdiff.1 hmem).2
            · simp only [h1, h2, ↓reduceDIte] at heq
              have hmem : (h ⟨x1.1, Finset.mem_sdiff.2 ⟨x1.2, h1⟩⟩).1 ∈ Rem :=
                (h ⟨x1.1, Finset.mem_sdiff.2 ⟨x1.2, h1⟩⟩).2
              rw [heq] at hmem
              exact absurd (Finset.mem_image_of_mem g (Finset.mem_univ ⟨x2.1, h2⟩))
                (Finset.mem_sdiff.1 hmem).2
            · simp only [h1, h2, ↓reduceDIte] at heq
              have := h.injective (Subtype.ext heq)
              exact Subtype.ext (Subtype.mk.inj this)⟩,
          fun x => by
            change (if hx : x.1 ∈ P' then g ⟨x.1, hx⟩
              else (h ⟨x.1, Finset.mem_sdiff.2 ⟨hPP' x.2, hx⟩⟩).1) = g x
            simp only [x.2, ↓reduceDIte]⟩
      left_inv := fun f => by
        refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
        change (if hx : x.1 ∈ P' then g ⟨x.1, hx⟩
          else f.1 ⟨x.1, (Finset.mem_sdiff.1 (Finset.mem_sdiff.2 ⟨x.2, hx⟩)).1⟩) = f.1 x
        split_ifs with hx
        · exact (f.2 ⟨x.1, hx⟩).symm
        · rfl
      right_inv := fun h => by
        refine DFunLike.ext _ _ fun d => Subtype.ext ?_
        change (if hx : d.1 ∈ P' then g ⟨d.1, hx⟩
          else (h ⟨d.1, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 d.2).1, hx⟩⟩).1) = (h d).1
        simp only [(Finset.mem_sdiff.1 d.2).2, ↓reduceDIte] }
  have hcard : #{f : P ↪ Fin n | ∀ x : P', f ⟨x.1, hPP' x.2⟩ = g x} =
      Fintype.card {f : P ↪ Fin n // ∀ x : P', f ⟨x.1, hPP' x.2⟩ = g x} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
  have hD : #D = #P - #P' := Finset.card_sdiff_of_subset hPP'
  have hRem : #Rem = n - #P' := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_coe]
  rw [hD, hRem]

/-- Uniform average of a function over injections `P ↪ Fin n` is preserved under restricting to any
subset `P' ⊆ P` when the function depends only on `P'`. -/
private theorem sum_embedding_restrict_eq {m n : ℕ} {P' P : Finset (Fin m)} (hPP' : P' ⊆ P)
    (hP : #P ≤ n) (φ : (P' ↪ Fin n) → R) :
    (∑ f : P ↪ Fin n, φ (Function.Embedding.trans ⟨fun x => ⟨x.1, hPP' x.2⟩,
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩ f)) /
        (Fintype.card (P ↪ Fin n) : R) =
      (∑ g : P' ↪ Fin n, φ g) / (Fintype.card (P' ↪ Fin n) : R) := by
  let rest (f : P ↪ Fin n) : P' ↪ Fin n :=
    Function.Embedding.trans ⟨fun x => ⟨x.1, hPP' x.2⟩,
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩ f
  have hfib : ∑ f : P ↪ Fin n, φ (rest f) =
      ((n - #P').descFactorial (#P - #P') : R) * ∑ g : P' ↪ Fin n, φ g := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := rest) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hcongr : ∑ f ∈ Finset.univ with rest f = g, φ (rest f) =
        ∑ _f ∈ Finset.univ with rest _f = g, φ g :=
      Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.1 hf).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.univ.filter fun f : P ↪ Fin n => rest f = g) =
        Finset.univ.filter (fun f : P ↪ Fin n => ∀ x : P', f ⟨x.1, hPP' x.2⟩ = g x) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, DFunLike.ext_iff, rest,
        Function.Embedding.trans_apply]
      rfl
    rw [hfilt]
    exact_mod_cast card_embedding_extensions hPP' g
  have hfact : Fintype.card (P ↪ Fin n) =
      Fintype.card (P' ↪ Fin n) * (n - #P').descFactorial (#P - #P') := by
    rw [Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_fin]
    have hdesc : ∀ a b : ℕ, n.descFactorial (a + b) =
        n.descFactorial a * (n - a).descFactorial b := fun a b => by
      induction b with
      | zero => simp
      | succ b ih =>
        rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_sub]
        ring
    have hadd : #P' + (#P - #P') = #P := Nat.add_sub_of_le (Finset.card_le_card hPP')
    conv_lhs => rw [← hadd, hdesc]
  have hP'_pos : (0 : R) < Fintype.card (P' ↪ Fin n) := by
    exact_mod_cast card_embedding_fin_pos P' ((Finset.card_le_card hPP').trans hP)
  have hP_pos : (0 : R) < Fintype.card (P ↪ Fin n) := by
    exact_mod_cast card_embedding_fin_pos P hP
  have hcast : (Fintype.card (P ↪ Fin n) : R) =
      (Fintype.card (P' ↪ Fin n) : R) * ((n - #P').descFactorial (#P - #P') : R) := by
    exact_mod_cast hfact
  have hrem_ne : ((n - #P').descFactorial (#P - #P') : R) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcast
    linarith
  rw [hfib, hcast, mul_comm ((n - #P').descFactorial (#P - #P') : R),
    mul_div_mul_right _ _ hrem_ne]

/-- **Partial-matching local distribution family for `PHP^m_n`**: for every variable set `S` of
size at most `n`, draw a uniformly random injective assignment of the pigeons appearing in `S`
into `Fin n` and read off the induced Boolean assignment on `S`. -/
noncomputable def pigeonholeLocalDistFamily (m n : ℕ) :
    LocalDistFamily (Fin m × Fin n) R n where
  prob S _ α :=
    (#{f : S.image Prod.fst ↪ Fin n | matchToLocal subset_rfl f = α} : R) /
      (Fintype.card (S.image Prod.fst ↪ Fin n) : R)
  nonneg S _ α := by positivity
  sum_eq_one S hS := by
    rw [← Finset.sum_div]
    have hP : #(S.image Prod.fst) ≤ n := Finset.card_image_le.trans hS
    have hpos : (0 : R) < Fintype.card (S.image Prod.fst ↪ Fin n) := by
      exact_mod_cast card_embedding_fin_pos _ hP
    have hsum : ∑ α : S → Bool,
        (#{f : S.image Prod.fst ↪ Fin n | matchToLocal subset_rfl f = α} : R) =
        (Fintype.card (S.image Prod.fst ↪ Fin n) : R) := by
      have hnat : ∑ α : S → Bool,
          #{f : S.image Prod.fst ↪ Fin n | matchToLocal subset_rfl f = α} =
          Fintype.card (S.image Prod.fst ↪ Fin n) := by
        rw [← Finset.card_univ]
        exact (Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
          (t := Finset.univ) (g := matchToLocal (S := S) subset_rfl)).trans (by simp)
      exact_mod_cast hnat
    rw [hsum, div_self hpos.ne']
  consistent {T S} hTS hS β := by
    rw [← Finset.sum_div]
    have hP : #(S.image Prod.fst) ≤ n := Finset.card_image_le.trans hS
    have hPT : T.image Prod.fst ⊆ S.image Prod.fst := Finset.image_subset_image hTS
    have hsum : ∑ α : S → Bool with restrictLocal hTS α = β,
        (#{f : S.image Prod.fst ↪ Fin n | matchToLocal subset_rfl f = α} : R) =
        ∑ f : S.image Prod.fst ↪ Fin n,
          if matchToLocal hPT f = β then (1 : R) else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := matchToLocal (S := S) subset_rfl)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hfilter : ∑ α : S → Bool with restrictLocal hTS α = β,
            (#{f : S.image Prod.fst ↪ Fin n | matchToLocal subset_rfl f = α} : R) =
          ∑ α : S → Bool, if restrictLocal hTS α = β then
            (#{f : S.image Prod.fst ↪ Fin n | matchToLocal subset_rfl f = α} : R) else 0 :=
        Finset.sum_filter _ _
      rw [hfilter]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases hα : restrictLocal hTS α = β
      · rw [ite_eq_left hα]
        have hcongr : ∑ f ∈ Finset.univ with matchToLocal subset_rfl f = α,
            (if matchToLocal hPT f = β then (1 : R) else 0) =
            ∑ _f ∈ Finset.univ with matchToLocal subset_rfl _f = α, (1 : R) := by
          refine Finset.sum_congr rfl fun f hf => ?_
          have hfeq : matchToLocal hPT f = restrictLocal hTS (matchToLocal subset_rfl f) := by
            funext e; rfl
          rw [hfeq, (Finset.mem_filter.1 hf).2, ite_eq_left hα]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
      · rw [ite_eq_right hα]
        symm
        refine Finset.sum_eq_zero fun f hf => ?_
        have hfeq : matchToLocal hPT f = restrictLocal hTS (matchToLocal subset_rfl f) := by
          funext e; rfl
        rw [hfeq, (Finset.mem_filter.1 hf).2, ite_eq_right hα]
    rw [hsum]
    have hrest := sum_embedding_restrict_eq (R := R) hPT hP
      (fun g => if matchToLocal (S := T) subset_rfl g = β then (1 : R) else 0)
    have hmatch : ∀ f : S.image Prod.fst ↪ Fin n,
        matchToLocal (S := T) subset_rfl
          (Function.Embedding.trans ⟨fun x => ⟨x.1, hPT x.2⟩,
            fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩ f) = matchToLocal hPT f := fun _ =>
      rfl
    simp_rw [hmatch] at hrest
    rw [hrest]
    congr 1
    rw [Finset.sum_boole]

/-- Expectation of any polynomial supported on `S` (`#S ≤ n`, `S.image Prod.fst ⊆ P`, `#P ≤ n`)
under `pigeonholeLocalDistFamily m n` equals the uniform average over injections `f : P ↪ Fin n`. -/
private theorem pigeonholeLocalDistFamily_toLinearMap_eq_avg {m n : ℕ}
    {S : Finset (Fin m × Fin n)} {P : Finset (Fin m)} (hS : #S ≤ n) (hSP : S.image Prod.fst ⊆ P)
    (hP : #P ≤ n) {p : MvPolynomial (Fin m × Fin n) R} (hp : p.vars ⊆ S) :
    (pigeonholeLocalDistFamily (R := R) m n).toLinearMap p =
      (∑ f : P ↪ Fin n, eval (bitPoint (matchToTotal f)) p) / (Fintype.card (P ↪ Fin n) : R) := by
  rw [(pigeonholeLocalDistFamily (R := R) m n).toLinearMap_eq_expect hS hp]
  have h1 : ∑ α : S → Bool,
        (pigeonholeLocalDistFamily (R := R) m n).prob S hS α *
          eval (bitPoint (extendLocal α)) p =
      (∑ f : S.image Prod.fst ↪ Fin n, eval (bitPoint (matchToTotal f)) p) /
        (Fintype.card (S.image Prod.fst ↪ Fin n) : R) := by
    simp only [pigeonholeLocalDistFamily, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := matchToLocal (S := S) subset_rfl)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hcongr : ∑ f ∈ Finset.univ with matchToLocal subset_rfl f = α,
          eval (bitPoint (matchToTotal f)) p =
        ∑ _f ∈ Finset.univ with matchToLocal subset_rfl _f = α,
          eval (bitPoint (extendLocal α)) p := by
      refine Finset.sum_congr rfl fun f hf => ?_
      refine eval_bitPoint_extendLocal_congr α (matchToTotal f) (fun e => ?_) hp
      have hfe := congrFun (Finset.mem_filter.1 hf).2 e
      simp only [matchToTotal, matchToLocal, Finset.mem_image_of_mem Prod.fst e.2, ↓reduceDIte]
        at hfe ⊢
      exact hfe
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  have hrest := sum_embedding_restrict_eq (R := R) hSP hP
    (fun g => eval (bitPoint (matchToTotal g)) p)
  rw [← hrest]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  change eval₂Hom (RingHom.id R) _ p = eval₂Hom (RingHom.id R) _ p
  refine eval₂Hom_congr' rfl (fun e he _ => ?_) rfl
  have heS : e ∈ S := hp he
  have heP' : e.1 ∈ S.image Prod.fst := Finset.mem_image_of_mem Prod.fst heS
  have heP : e.1 ∈ P := hSP heP'
  simp only [bitPoint, matchToTotal, heP', heP, ↓reduceDIte, Function.Embedding.trans_apply]
  rfl

/-- **Degree-`(n - 1)` Sherali–Adams pseudo-expectation for `PHP^m_n`**: over any strictly ordered
field `R`, for `n > 0` the partial-matching local distribution family
`pigeonholeLocalDistFamily m n` defines a valid Sherali–Adams pseudo-expectation of degree `n - 1`
for the pigeonhole principle `PHP^m_n`, even though `PHP^m_n` is unsatisfiable for `m > n` and has
degree-`2` Sum-of-Squares refutations. -/
noncomputable def pigeonholePseudoExpectation (m n : ℕ) (hn : 0 < n) :
    PseudoExpectation (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n))
      (SOS.Psatz.booleanAxioms (Fin m × Fin n) R) (n - 1) where
  toLinearMap := (pigeonholeLocalDistFamily m n).toLinearMap
  map_one := (pigeonholeLocalDistFamily m n).toLinearMap_one
  map_junta_nonneg A B hAB hd :=
    (pigeonholeLocalDistFamily m n).toLinearMap_junta_nonneg hAB (hd.trans (Nat.sub_le n 1))
  map_junta_mul_nonneg A B f hAB hf hd := by
    let μ := pigeonholeLocalDistFamily (R := R) m n
    have hf_cases : (∃ c ∈ CNF.pigeonhole m n, f = c.toIneq.toPoly) ∨
        (∃ v : Fin m × Fin n, f = X v) ∨ (∃ v : Fin m × Fin n, f = 1 - X v) :=
      ((SOS.Psatz.forall_mem_cnfIneqs_iff (R := R) (φ := CNF.pigeonhole m n)
        (p := fun g => (∃ c ∈ CNF.pigeonhole m n, g = c.toIneq.toPoly) ∨
          (∃ v : Fin m × Fin n, g = X v) ∨ (∃ v : Fin m × Fin n, g = 1 - X v))).2
        ⟨fun c hc => Or.inl ⟨c, hc, rfl⟩,
          fun v => Or.inr (Or.inl ⟨v, rfl⟩),
          fun v => Or.inr (Or.inr ⟨v, rfl⟩)⟩) f hf
    rcases hf_cases with ⟨c, hc, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
      · -- Pigeon clause `∑ j, X (i, j) - 1`.
        rw [SOS.Psatz.toPoly_toIneq_pigeonClause]
        have hABn : #A + #B + 1 ≤ n := by
          rw [SOS.Psatz.toPoly_toIneq_pigeonClause] at hd
          have hdeg1 : (∑ j : Fin n, (X (i, j) : MvPolynomial (Fin m × Fin n) R) - 1).totalDegree
              = 1 := by
            refine le_antisymm ?_ ?_
            · rw [← SOS.Psatz.toPoly_toIneq_pigeonClause]
              exact Ineq.totalDegree_toPoly_le _
            · let j0 : Fin n := ⟨0, hn⟩
              have hcoeff : ((∑ j : Fin n, (X (i, j) : MvPolynomial (Fin m × Fin n) R) - 1).coeff
                  (Finsupp.single (i, j0) 1)) ≠ 0 := by
                rw [coeff_sub, coeff_sum, coeff_one,
                  ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, sub_zero]
                have hterm (j : Fin n) :
                    (X (i, j) : MvPolynomial (Fin m × Fin n) R).coeff
                      (Finsupp.single (i, j0) 1) = if j = j0 then 1 else 0 := by
                  rw [coeff_X]
                  by_cases hj : j = j0
                  · subst hj; simp
                  · have hne : Finsupp.single (i, j) (1 : ℕ) ≠ Finsupp.single (i, j0) 1 := by
                      intro h
                      rw [Finsupp.single_eq_single_iff] at h
                      rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
                      · exact hj (congrArg Prod.snd h1)
                      · exact one_ne_zero h2
                    simp [hj, hne]
                simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                exact one_ne_zero
              simpa using le_totalDegree (mem_support_iff.2 hcoeff)
          omega
        let P : Finset (Fin m) := insert i ((A ∪ B).image Prod.fst)
        have hP : #P ≤ n := by
          calc #P ≤ #((A ∪ B).image Prod.fst) + 1 := Finset.card_insert_le _ _
            _ ≤ #(A ∪ B) + 1 := Nat.add_le_add_right Finset.card_image_le 1
            _ = #A + #B + 1 := by rw [Finset.card_union_of_disjoint hAB]
            _ ≤ n := hABn
        rw [mul_sub, mul_one, map_sub, Finset.mul_sum, map_sum]
        have hterm (j : Fin n) :
            μ.toLinearMap (junta A B * X (i, j)) =
              (∑ f : P ↪ Fin n, eval (bitPoint (matchToTotal f)) (junta A B * X (i, j))) /
                (Fintype.card (P ↪ Fin n) : R) := by
          let S : Finset (Fin m × Fin n) := insert (i, j) (A ∪ B)
          have hS : #S ≤ n := by
            calc #S ≤ #(A ∪ B) + 1 := Finset.card_insert_le _ _
              _ = #A + #B + 1 := by rw [Finset.card_union_of_disjoint hAB]
              _ ≤ n := hABn
          have hSP : S.image Prod.fst ⊆ P := by
            intro u hu
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hu
            rcases Finset.mem_insert.1 he with rfl | heAB
            · exact Finset.mem_insert_self i _
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst heAB)
          have hvars : (junta A B * X (i, j) : MvPolynomial (Fin m × Fin n) R).vars ⊆ S := by
            refine (vars_mul _ _).trans (union_subset ?_ ?_)
            · exact (vars_junta_subset A B).trans (Finset.subset_insert _ _)
            · exact (vars_X (R := R)).le.trans (Finset.singleton_subset_iff.2
                (Finset.mem_insert_self _ _))
          exact pigeonholeLocalDistFamily_toLinearMap_eq_avg hS hSP hP hvars
        have hbase : μ.toLinearMap (junta A B) =
            (∑ f : P ↪ Fin n, eval (bitPoint (matchToTotal f)) (junta A B)) /
              (Fintype.card (P ↪ Fin n) : R) := by
          have hS : #(A ∪ B) ≤ n := by rw [Finset.card_union_of_disjoint hAB]; omega
          have hSP : (A ∪ B).image Prod.fst ⊆ P := Finset.subset_insert i _
          exact pigeonholeLocalDistFamily_toLinearMap_eq_avg hS hSP hP (vars_junta_subset A B)
        change 0 ≤ ∑ j : Fin n, μ.toLinearMap (junta A B * X (i, j)) - μ.toLinearMap (junta A B)
        simp_rw [hterm]
        rw [hbase, ← Finset.sum_div, ← sub_div, Finset.sum_comm]
        have hzero : ∑ f : P ↪ Fin n, ∑ j : Fin n,
              eval (bitPoint (R := R) (matchToTotal f)) (junta A B * X (i, j)) -
            ∑ f : P ↪ Fin n, eval (bitPoint (R := R) (matchToTotal f)) (junta A B) = (0 : R) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun f _ => ?_
          have hhi : i ∈ P := Finset.mem_insert_self i _
          have hsum1 : ∑ j : Fin n,
                eval (bitPoint (R := R) (matchToTotal f)) (junta A B * X (i, j)) =
              eval (bitPoint (R := R) (matchToTotal f)) (junta A B) := by
            simp_rw [map_mul, eval_X, ← Finset.mul_sum]
            have h1 : ∑ j : Fin n, bitPoint (R := R) (matchToTotal f) (i, j) = 1 := by
              have hterm' (j : Fin n) : bitPoint (R := R) (matchToTotal f) (i, j) =
                  if j = f ⟨i, hhi⟩ then 1 else 0 := by
                simp only [bitPoint, matchToTotal, hhi, ↓reduceDIte]
                by_cases hj : j = f ⟨i, hhi⟩
                · subst hj; simp
                · simp [hj, Ne.symm hj]
              simp_rw [hterm', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rw [h1, mul_one]
          rw [hsum1, sub_self]
        rw [hzero, zero_div]
      · -- Hole clause `1 - X (i, j) - X (i', j)` with `i < i'`.
        rw [SOS.Psatz.toPoly_toIneq_holeClause hii'.ne] at hd ⊢
        have hdeg1 :
            (1 - X (i, j) - X (i', j) : MvPolynomial (Fin m × Fin n) R).totalDegree = 1 := by
          refine le_antisymm ?_ ?_
          · rw [← SOS.Psatz.toPoly_toIneq_holeClause hii'.ne]
            exact Ineq.totalDegree_toPoly_le _
          · have hcoeff : ((1 - X (i, j) - X (i', j) : MvPolynomial (Fin m × Fin n) R).coeff
                (Finsupp.single (i, j) 1)) ≠ 0 := by
              have hne : Finsupp.single (i', j) (1 : ℕ) ≠ Finsupp.single (i, j) 1 := by
                intro h
                rw [Finsupp.single_eq_single_iff] at h
                rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact hii'.ne (congrArg Prod.fst h1).symm
                · exact one_ne_zero h2
              rw [coeff_sub, coeff_sub, coeff_one,
                ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm,
                coeff_X, ite_eq_left rfl, coeff_X, ite_eq_right hne]
              simp
            simpa using le_totalDegree (mem_support_iff.2 hcoeff)
        have hABn : #A + #B + 2 ≤ n := by omega
        let P : Finset (Fin m) := insert i (insert i' ((A ∪ B).image Prod.fst))
        have hP : #P ≤ n := by
          calc #P ≤ #(insert i' ((A ∪ B).image Prod.fst)) + 1 := Finset.card_insert_le _ _
            _ ≤ #((A ∪ B).image Prod.fst) + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ #(A ∪ B) + 2 := by have := Finset.card_image_le (s := A ∪ B) (f := Prod.fst); omega
            _ = #A + #B + 2 := by rw [Finset.card_union_of_disjoint hAB]
            _ ≤ n := hABn
        let S : Finset (Fin m × Fin n) := insert (i, j) (insert (i', j) (A ∪ B))
        have hS : #S ≤ n := by
          calc #S ≤ #(insert (i', j) (A ∪ B)) + 1 := Finset.card_insert_le _ _
            _ ≤ #(A ∪ B) + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = #A + #B + 2 := by rw [Finset.card_union_of_disjoint hAB]
            _ ≤ n := hABn
        have hSP : S.image Prod.fst ⊆ P := by
          intro u hu
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hu
          rcases Finset.mem_insert.1 he with rfl | he1
          · exact Finset.mem_insert_self i _
          · rcases Finset.mem_insert.1 he1 with rfl | heAB
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self i' _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem Prod.fst heAB))
        have hvars : (junta A B * (1 - X (i, j) - X (i', j)) :
            MvPolynomial (Fin m × Fin n) R).vars ⊆ S := by
          refine (vars_mul _ _).trans (union_subset ?_ ?_)
          · exact (vars_junta_subset A B).trans
              ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
          · refine (vars_sub_subset _).trans (union_subset ?_ ?_)
            · refine (vars_sub_subset _).trans (union_subset (by simp) ?_)
              exact (vars_X (R := R)).le.trans (Finset.singleton_subset_iff.2
                (Finset.mem_insert_self _ _))
            · exact (vars_X (R := R)).le.trans (Finset.singleton_subset_iff.2
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        rw [pigeonholeLocalDistFamily_toLinearMap_eq_avg hS hSP hP hvars]
        refine div_nonneg (Finset.sum_nonneg fun f _ => ?_) (Nat.cast_nonneg _)
        rw [map_mul]
        refine mul_nonneg ?_ ?_
        · rw [eval_bitPoint_junta]; split_ifs <;> simp
        · have hiP : i ∈ P := Finset.mem_insert_self i _
          have hi'P : i' ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self i' _)
          simp only [map_sub, map_one, eval_X, bitPoint, matchToTotal, hiP, hi'P, ↓reduceDIte]
          by_cases h1 : f ⟨i, hiP⟩ = j
          · have h2 : f ⟨i', hi'P⟩ ≠ j := by
              intro heq
              have := Subtype.mk.inj (f.injective (h1.trans heq.symm))
              exact hii'.ne this
            simp [h1, h2]
          · by_cases h2 : f ⟨i', hi'P⟩ = j
            · simp [h1, h2]
            · simp [h1, h2]
    · -- Box constraint `X v`.
      let S : Finset (Fin m × Fin n) := insert v (A ∪ B)
      have hS : #S ≤ n := by
        rw [totalDegree_X] at hd
        calc #S ≤ #(A ∪ B) + 1 := Finset.card_insert_le _ _
          _ = #A + #B + 1 := by rw [Finset.card_union_of_disjoint hAB]
          _ ≤ n := by omega
      have hvars : (junta A B * X v : MvPolynomial (Fin m × Fin n) R).vars ⊆ S :=
        (vars_mul _ _).trans
          (union_subset ((vars_junta_subset A B).trans (Finset.subset_insert _ _))
            ((vars_X (R := R)).le.trans (Finset.singleton_subset_iff.2
              (Finset.mem_insert_self _ _))))
      change 0 ≤ μ.toLinearMap (junta A B * X v)
      rw [μ.toLinearMap_eq_expect hS hvars]
      refine Finset.sum_nonneg fun α _ => mul_nonneg (μ.nonneg S hS α) ?_
      rw [map_mul, eval_bitPoint_junta, eval_X]
      refine mul_nonneg (by split_ifs <;> simp) ?_
      cases h : extendLocal α v <;> simp [bitPoint, h]
    · -- Box constraint `1 - X v`.
      let S : Finset (Fin m × Fin n) := insert v (A ∪ B)
      have hdeg1 : (1 - X v : MvPolynomial (Fin m × Fin n) R).totalDegree = 1 := by
        refine le_antisymm ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) ?_
        have hne : ((1 - X v : MvPolynomial (Fin m × Fin n) R).coeff (Finsupp.single v 1)) ≠ 0 := by
          rw [coeff_sub, coeff_one, ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm,
            coeff_X, ite_eq_left rfl, zero_sub]
          exact neg_ne_zero.2 one_ne_zero
        simpa using le_totalDegree (mem_support_iff.2 hne)
      have hS : #S ≤ n := by
        rw [hdeg1] at hd
        calc #S ≤ #(A ∪ B) + 1 := Finset.card_insert_le _ _
          _ = #A + #B + 1 := by rw [Finset.card_union_of_disjoint hAB]
          _ ≤ n := by omega
      have hvars : (junta A B * (1 - X v) : MvPolynomial (Fin m × Fin n) R).vars ⊆ S :=
        (vars_mul _ _).trans
          (union_subset ((vars_junta_subset A B).trans (Finset.subset_insert _ _))
            ((vars_sub_subset _).trans (union_subset (by simp)
              ((vars_X (R := R)).le.trans (Finset.singleton_subset_iff.2
                (Finset.mem_insert_self _ _))))))
      change 0 ≤ μ.toLinearMap (junta A B * (1 - X v))
      rw [μ.toLinearMap_eq_expect hS hvars]
      refine Finset.sum_nonneg fun α _ => mul_nonneg (μ.nonneg S hS α) ?_
      rw [map_mul, eval_bitPoint_junta, map_sub, map_one, eval_X]
      refine mul_nonneg (by split_ifs <;> simp) ?_
      cases h : extendLocal α v <;> simp [bitPoint, h]
  map_mul_eq_zero g hg q _ := by
    obtain ⟨v, rfl⟩ := SOS.Psatz.mem_booleanAxioms.1 hg
    exact (pigeonholeLocalDistFamily m n).toLinearMap_mul_boolAxiom v q

/-- **Sherali–Adams degree lower bound for `PHP^m_n`**: over any strictly ordered field `R`,
for `n > 0`, `PHP^m_n` has no Sherali–Adams refutation of degree at most `n - 1`. -/
theorem not_refutableInDegree_pigeonhole (m n : ℕ) (hn : 0 < n) :
    ¬ RefutableInDegree (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n))
      (SOS.Psatz.booleanAxioms (Fin m × Fin n) R) (n - 1) :=
  (pigeonholePseudoExpectation (R := R) m n hn).not_refutableInDegree

/-- **Sherali–Adams rank lower bound for `PHP^m_n`**: every Sherali–Adams refutation of `PHP^m_n`
over a strictly ordered field has degree at least `n`. -/
theorem le_of_refutableInDegree_pigeonhole {m n d : ℕ}
    (h : RefutableInDegree (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n))
      (SOS.Psatz.booleanAxioms (Fin m × Fin n) R) d) :
    n ≤ d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le d
  · by_contra hlt
    exact not_refutableInDegree_pigeonhole (R := R) m n hn (h.mono le_rfl le_rfl (by omega))

/-- **Unbounded degree separation between Sum-of-Squares and Sherali–Adams**: for every `m > n`,
`PHP^m_n` admits a degree-`2` Positivstellensatz / Sum-of-Squares refutation, while every
Sherali–Adams refutation over any strictly ordered field requires degree at least `n`. -/
theorem pigeonhole_sos_vs_sa_separation {m n : ℕ} (hnm : n < m) :
    SOS.Psatz.RefutableInDegree (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n))
      (SOS.Psatz.booleanAxioms (Fin m × Fin n) R) 2 ∧
    ∀ d, RefutableInDegree (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n))
      (SOS.Psatz.booleanAxioms (Fin m × Fin n) R) d → n ≤ d :=
  ⟨SOS.Psatz.refutableInDegree_two_pigeonhole hnm, fun _ h => le_of_refutableInDegree_pigeonhole h⟩

end Pigeonhole

/-! ### Parity local distributions and exponential Sherali–Adams size lower bounds -/

section Tseitin

open scoped symmDiff

variable {σ R : Type*} [DecidableEq σ] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem two_ne_zero_of_strictOrdered : (2 : R) ≠ 0 := by
  linarith [zero_lt_one (α := R)]

private theorem paritySum_eq_zero_of_ne {P : ParitySystem σ} {d : ℕ}
    (hP : ¬ P.Derives d ∅ true) {S : Finset σ} (hS : #S ≤ d) (α : S → Bool)
    {T₀ : Finset σ} {c₀ : Bool} (hT₀S : T₀ ⊆ S) (hc₀ : P.Derives d T₀ c₀)
    (hne : parityOn T₀ (extendLocal α) ≠ c₀) :
    ∑ T ∈ S.powerset, (-1 : R) ^ (parityOn T (extendLocal α)).toNat *
      ParitySystem.parityValue P d T = 0 := by
  classical
  let H : Finset (Finset σ) := S.powerset.filter fun T => ∃ c, P.Derives d T c
  have hrestrict : ∑ T ∈ S.powerset, (-1 : R) ^ (parityOn T (extendLocal α)).toNat *
        ParitySystem.parityValue P d T =
      ∑ T ∈ H, (-1 : R) ^ (parityOn T (extendLocal α)).toNat *
        ParitySystem.parityValue P d T := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : ∃ c, P.Derives d T c
    · rw [ite_eq_left hT]
    · push Not at hT
      rw [ite_eq_right (by push Not; exact hT), ParitySystem.parityValue_eq_zero hT, mul_zero]
  rw [hrestrict]
  have hinv : ∀ T ∈ H, T ∆ T₀ ∈ H := fun T hT => by
    have hTS : T ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1
    obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hT).2
    have hsub : T ∆ T₀ ⊆ S := Finset.symmDiff_subset_union.trans (Finset.union_subset hTS hT₀S)
    have hcard : #(T ∆ T₀) ≤ d := (Finset.card_le_card hsub).trans hS
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, c ^^ c₀, hc.symmDiff hc₀ hcard⟩
  have hneg_term (T : Finset σ) (hT : T ∈ H) :
      (-1 : R) ^ (parityOn (T ∆ T₀) (extendLocal α)).toNat *
          ParitySystem.parityValue P d (T ∆ T₀) =
        -((-1 : R) ^ (parityOn T (extendLocal α)).toNat *
          ParitySystem.parityValue P d T) := by
    obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hT).2
    have hTS : T ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1
    have hcard : #(T ∆ T₀) ≤ d :=
      (Finset.card_le_card (Finset.symmDiff_subset_union.trans
        (Finset.union_subset hTS hT₀S))).trans hS
    rw [parityOn_symmDiff, BitString.neg_one_pow_toNat_xor,
      ParitySystem.parityValue_eq_of_derives hP (hc.symmDiff hc₀ hcard),
      ParitySystem.parityValue_eq_of_derives hP hc, BitString.neg_one_pow_toNat_xor]
    have hsign : (-1 : R) ^ (parityOn T₀ (extendLocal α)).toNat * (-1 : R) ^ c₀.toNat = -1 := by
      cases hb1 : parityOn T₀ (extendLocal α) <;> cases hb2 : c₀
      · exact absurd (hb1.trans hb2.symm) hne
      · norm_num
      · norm_num
      · exact absurd (hb1.trans hb2.symm) hne
    calc ((-1 : R) ^ (parityOn T (extendLocal α)).toNat *
            (-1 : R) ^ (parityOn T₀ (extendLocal α)).toNat) *
          ((-1 : R) ^ c.toNat * (-1 : R) ^ c₀.toNat)
        = ((-1 : R) ^ (parityOn T (extendLocal α)).toNat * (-1 : R) ^ c.toNat) *
          ((-1 : R) ^ (parityOn T₀ (extendLocal α)).toNat * (-1 : R) ^ c₀.toNat) := by ring
      _ = -((-1 : R) ^ (parityOn T (extendLocal α)).toNat * (-1 : R) ^ c.toNat) := by
          rw [hsign]; ring
  have hself : ∑ T ∈ H, (-1 : R) ^ (parityOn T (extendLocal α)).toNat *
        ParitySystem.parityValue P d T =
      -(∑ T ∈ H, (-1 : R) ^ (parityOn T (extendLocal α)).toNat *
        ParitySystem.parityValue P d T) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun T _ => T ∆ T₀) hinv
      (fun T₁ _ T₂ _ h => by simpa using congrArg (· ∆ T₀) h)
      (fun T hT => ⟨T ∆ T₀, hinv T hT, by simp⟩)
      (fun T hT => by rw [hneg_term T hT, neg_neg])
  linarith

/-- **Fourier-inverted local distributions of a parity system**: when width-`d` derivations from
`P` do not reach `0 = 1`, defining
`prob S hS α = (∑ T ⊆ S, (-1) ^ parityOn T α * parityValue P d T) / 2 ^ #S`
produces a `d`-wise locally consistent distribution family over `{0, 1}^σ`. -/
noncomputable def parityLocalDistFamily (P : ParitySystem σ) (d : ℕ)
    (hP : ¬ P.Derives d ∅ true) : LocalDistFamily σ R d where
  prob S _ α :=
    (∑ T ∈ S.powerset, (-1 : R) ^ (parityOn T (extendLocal α)).toNat *
      ParitySystem.parityValue P d T) / (2 : R) ^ #S
  nonneg S hS α := by
    classical
    refine div_nonneg ?_ (by positivity)
    let H : Finset (Finset σ) := S.powerset.filter fun T => ∃ c, P.Derives d T c
    have hrestrict : ∑ T ∈ S.powerset, (-1 : R) ^ (parityOn T (extendLocal α)).toNat *
          ParitySystem.parityValue P d T =
        ∑ T ∈ H, (-1 : R) ^ (parityOn T (extendLocal α)).toNat *
          ParitySystem.parityValue P d T := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : ∃ c, P.Derives d T c
      · rw [ite_eq_left hT]
      · push Not at hT
        rw [ite_eq_right (by push Not; exact hT), ParitySystem.parityValue_eq_zero hT, mul_zero]
    by_cases hsat : ∀ T ∈ H, ∀ c, P.Derives d T c → parityOn T (extendLocal α) = c
    · rw [hrestrict]
      refine Finset.sum_nonneg fun T hT => ?_
      obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hT).2
      rw [hsat T hT c hc, ParitySystem.parityValue_eq_of_derives hP hc, ← sq]
      exact sq_nonneg _
    · push Not at hsat
      obtain ⟨T₀, hT₀, c₀, hc₀, hne⟩ := hsat
      rw [paritySum_eq_zero_of_ne hP hS α (Finset.mem_powerset.1 (Finset.mem_filter.1 hT₀).1)
        hc₀ hne]
  sum_eq_one S hS := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner (T : Finset σ) (hT : T ∈ S.powerset) :
        ∑ α : S → Bool, (-1 : R) ^ (parityOn T (extendLocal α)).toNat *
            ParitySystem.parityValue P d T =
          if T = ∅ then (2 : R) ^ #S else 0 := by
      rw [← Finset.sum_mul]
      by_cases hT0 : T = ∅
      · subst hT0
        simp [ParitySystem.parityValue_empty, Fintype.card_bool]
      · rw [ite_eq_right hT0]
        obtain ⟨e, heT⟩ := Finset.nonempty_iff_ne_empty.2 hT0
        have heS : e ∈ S := Finset.mem_powerset.1 hT heT
        let flip (α : S → Bool) : S → Bool := Function.update α ⟨e, heS⟩ (!α ⟨e, heS⟩)
        have hflip_inv (α : S → Bool) : flip (flip α) = α := by
          funext s
          by_cases hs : s = ⟨e, heS⟩
          · subst hs; simp [flip]
          · simp [flip, hs]
        have hflip_ext (α : S → Bool) :
            extendLocal (flip α) = Function.update (extendLocal α) e (!extendLocal α e) := by
          funext u
          by_cases hu : u = e
          · subst hu; simp [extendLocal, heS, flip]
          · by_cases huS : u ∈ S
            · have hne : (⟨u, huS⟩ : S) ≠ ⟨e, heS⟩ := fun h => hu (congrArg Subtype.val h)
              simp [extendLocal, huS, flip, hu, hne]
            · simp [extendLocal, huS, hu]
        have hsum0 : ∑ α : S → Bool, (-1 : R) ^ (parityOn T (extendLocal α)).toNat = 0 := by
          have hself : ∑ α : S → Bool, (-1 : R) ^ (parityOn T (extendLocal α)).toNat =
              -(∑ α : S → Bool, (-1 : R) ^ (parityOn T (extendLocal α)).toNat) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun α _ => flip α) (fun _ _ => Finset.mem_univ _)
              (fun α₁ _ α₂ _ h => by simpa [hflip_inv] using congrArg flip h)
              (fun α _ => ⟨flip α, Finset.mem_univ _, hflip_inv α⟩) (fun α _ => ?_)
            rw [hflip_ext, parityOn_update_not heT]
            cases parityOn T (extendLocal α) <;> norm_num
          linarith
        rw [hsum0, zero_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_powerset.2 (Finset.empty_subset S))]
    exact div_self (pow_ne_zero #S two_ne_zero_of_strictOrdered)
  consistent {U S} hUS hS β := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner (T : Finset σ) (hT : T ∈ S.powerset) :
        ∑ α : S → Bool with restrictLocal hUS α = β,
            (-1 : R) ^ (parityOn T (extendLocal α)).toNat * ParitySystem.parityValue P d T =
          if T ⊆ U then
            (2 : R) ^ (#S - #U) *
              ((-1 : R) ^ (parityOn T (extendLocal β)).toNat * ParitySystem.parityValue P d T)
          else 0 := by
      rw [← Finset.sum_mul]
      by_cases hTU : T ⊆ U
      · rw [ite_eq_left hTU]
        have hconst : ∀ α ∈ Finset.univ.filter (fun α : S → Bool => restrictLocal hUS α = β),
            (-1 : R) ^ (parityOn T (extendLocal α)).toNat =
              (-1 : R) ^ (parityOn T (extendLocal β)).toNat := fun α hα => by
          have hpar : parityOn T (extendLocal α) = parityOn T (extendLocal β) := by
            refine parityOn_congr fun u hu => ?_
            have huU : u ∈ U := hTU hu
            have hαβ := congrFun (Finset.mem_filter.1 hα).2 ⟨u, huU⟩
            simpa only [extendLocal, huU, hUS huU, ↓reduceDIte, restrictLocal] using hαβ
          rw [hpar]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcard_ext : #(Finset.univ.filter fun α : S → Bool => restrictLocal hUS α = β) =
            2 ^ (#S - #U) := by
          let D : Finset σ := S \ U
          let e : (D → Bool) ≃ {α : S → Bool // restrictLocal hUS α = β} :=
            { toFun := fun γ =>
                ⟨fun s => if h : s.1 ∈ U then β ⟨s.1, h⟩
                  else γ ⟨s.1, Finset.mem_sdiff.2 ⟨s.2, h⟩⟩, by
                  funext u; simp [restrictLocal, u.2]⟩
              invFun := fun α d => α.1 ⟨d.1, (Finset.mem_sdiff.1 d.2).1⟩
              left_inv := fun γ => by funext d; simp [(Finset.mem_sdiff.1 d.2).2]
              right_inv := fun α => by
                ext s
                by_cases h : s.1 ∈ U
                · have := congrFun α.2 ⟨s.1, h⟩
                  simpa [restrictLocal, h] using this.symm
                · simp [h] }
          rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe, Finset.card_sdiff_of_subset hUS]
        rw [hcard_ext]
        push_cast
        ring
      · rw [ite_eq_right hTU]
        rw [Finset.not_subset] at hTU
        obtain ⟨e, heT, heU⟩ := hTU
        have heS : e ∈ S := Finset.mem_powerset.1 hT heT
        let flip (α : S → Bool) : S → Bool := Function.update α ⟨e, heS⟩ (!α ⟨e, heS⟩)
        have hflip_inv (α : S → Bool) : flip (flip α) = α := by
          funext s
          by_cases hs : s = ⟨e, heS⟩
          · subst hs; simp [flip]
          · simp [flip, hs]
        have hflip_rest (α : S → Bool) : restrictLocal hUS (flip α) = restrictLocal hUS α := by
          funext u
          have hne : (⟨u.1, hUS u.2⟩ : S) ≠ ⟨e, heS⟩ := fun h => by
            have hv : u.1 = e := Subtype.mk.inj h
            exact heU (hv ▸ u.2)
          simp [restrictLocal, flip, hne]
        have hflip_ext (α : S → Bool) :
            extendLocal (flip α) = Function.update (extendLocal α) e (!extendLocal α e) := by
          funext u
          by_cases hu : u = e
          · subst hu; simp [extendLocal, heS, flip]
          · by_cases huS : u ∈ S
            · have hne : (⟨u, huS⟩ : S) ≠ ⟨e, heS⟩ := fun h => hu (congrArg Subtype.val h)
              simp [extendLocal, huS, flip, hu, hne]
            · simp [extendLocal, huS, hu]
        have hsum0 : ∑ α : S → Bool with restrictLocal hUS α = β,
            (-1 : R) ^ (parityOn T (extendLocal α)).toNat = 0 := by
          have hself : ∑ α : S → Bool with restrictLocal hUS α = β,
                (-1 : R) ^ (parityOn T (extendLocal α)).toNat =
              -(∑ α : S → Bool with restrictLocal hUS α = β,
                (-1 : R) ^ (parityOn T (extendLocal α)).toNat) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun α _ => flip α)
              (fun α hα => Finset.mem_filter.2 ⟨Finset.mem_univ _,
                (hflip_rest α).trans (Finset.mem_filter.1 hα).2⟩)
              (fun α₁ _ α₂ _ h => by simpa [hflip_inv] using congrArg flip h)
              (fun α hα => ⟨flip α, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                (hflip_rest α).trans (Finset.mem_filter.1 hα).2⟩, hflip_inv α⟩)
              (fun α _ => ?_)
            rw [hflip_ext, parityOn_update_not heT]
            cases parityOn T (extendLocal α) <;> norm_num
          linarith
        rw [hsum0, zero_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt : S.powerset.filter (fun T => T ⊆ U) = U.powerset := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hUS, h⟩⟩
    rw [hfilt, ← Finset.mul_sum]
    have hpow : (2 : R) ^ #S = (2 : R) ^ #U * (2 : R) ^ (#S - #U) := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_card hUS)]
    rw [hpow, mul_comm ((2 : R) ^ (#S - #U)),
      mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero_of_strictOrdered)]

/-- Every local assignment in the support of `parityLocalDistFamily P d hP` satisfies every
derivable parity equation contained in its domain `S`. -/
theorem parityLocalDistFamily_parityOn_eq {P : ParitySystem σ} {d : ℕ}
    (hP : ¬ P.Derives d ∅ true) {S : Finset σ} (hS : #S ≤ d) {α : S → Bool}
    (hpos : 0 < (parityLocalDistFamily (R := R) P d hP).prob S hS α)
    {T₀ : Finset σ} {c₀ : Bool} (hT₀S : T₀ ⊆ S) (hc₀ : P.Derives d T₀ c₀) :
    parityOn T₀ (extendLocal α) = c₀ := by
  by_contra hne
  have hzero : (parityLocalDistFamily (R := R) P d hP).prob S hS α = 0 := by
    simp only [parityLocalDistFamily, paritySum_eq_zero_of_ne hP hS α hT₀S hc₀ hne, zero_div]
  linarith

/-- **Sherali–Adams pseudo-expectation for Tseitin CNF formulas**: on a connected multigraph whose
vertices have at most `k` incident non-loop edges, `CNF.tseitinFormula ends χ` admits a
Sherali–Adams pseudo-expectation of every degree `d` with `d + k < Multigraph.minBalancedCut ends`.
-/
noncomputable def tseitinPseudoExpectation {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (χ : V → Bool) {k d : ℕ} (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k)
    (hd : d + k < Multigraph.minBalancedCut ends) :
    PseudoExpectation (SOS.Psatz.cnfIneqs (CNF.tseitinFormula ends χ))
      (SOS.Psatz.booleanAxioms E R) d := by
  have hP := ParitySystem.not_derives_tseitin_empty_true (χ := χ) hG hd
  let μ := parityLocalDistFamily (R := R) (ParitySystem.tseitin ends χ) (d + k) hP
  refine μ.toSAPseudoExpectation_cnf (fun _ hc => CNF.length_le_of_mem_tseitinFormula hk hc) ?_
  intro S hS α hpos c hc hall
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc
  obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
  have hsub : Multigraph.incidence ends v ⊆ S := fun e he => by
    exact hall (e, !y e) (Clause.mem_exclude.2 ⟨he, rfl⟩)
  have hder : (ParitySystem.tseitin ends χ).Derives (d + k) (Multigraph.incidence ends v) (χ v) :=
    ParitySystem.Derives.mem (ParitySystem.mem_tseitin.2 ⟨v, rfl⟩)
      ((Finset.card_le_card hsub).trans hS)
  have hpar := parityLocalDistFamily_parityOn_eq hP hS hpos hsub hder
  have heval_all := (CNF.eval_parityOnEq_eq_true_iff (Multigraph.incidence ends v) (χ v)
    (extendLocal α)).2 hpar
  exact (CNF.eval_eq_true_iff _ _).1 heval_all _ hv

/-- **Sherali–Adams degree lower bound for Tseitin formulas**: on a connected multigraph whose
vertices have at most `k` incident non-loop edges, every Sherali–Adams refutation of
`CNF.tseitinFormula ends χ` over a strictly ordered field has degree at least
`Multigraph.minBalancedCut ends - k`. -/
theorem minBalancedCut_sub_le_of_refutableInDegree_tseitin {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    {χ : V → Bool} {k d : ℕ} (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k)
    (h : RefutableInDegree (SOS.Psatz.cnfIneqs (CNF.tseitinFormula ends χ))
      (SOS.Psatz.booleanAxioms E R) d) :
    Multigraph.minBalancedCut ends - k ≤ d := by
  by_contra hlt
  exact (tseitinPseudoExpectation (R := R) hG χ hk (by omega)).not_refutableInDegree h

end Tseitin

/-! ### Unconditional exponential Sherali–Adams size lower bound -/

section ExponentialLowerBound

universe u

/-- **Unsatisfiable constant-width CNFs on `O(n)` variables require exponential Sherali–Adams
size**: for every `n ≥ 4428000`, there exists an unsatisfiable CNF formula on at most `120 * n`
variables with at most `2 ^ 120 * n` clauses of width at most `120` such that over every strictly
ordered field `R`, every Sherali–Adams refutation has at least `exp (n / (960 * 36000²))`
conical-junta terms. -/
theorem exists_forall_sa_refutableInSize_exp_le :
    ∀ n ≥ 4428000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (s : ℕ),
        RefutableInSize (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms (Fin m) R) s →
          Real.exp ((n : ℝ) / (960 * 36000 ^ 2)) ≤ s := by
  intro n hn
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, -, hw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  refine ⟨m, hm, CNF.tseitinFormula ends χ, hlen, hw, hunsat, fun R _ _ _ s hs => ?_⟩
  have hn' : (4428000 : ℝ) ≤ n := by exact_mod_cast hn
  have hcut123 : 123 ≤ Multigraph.minBalancedCut ends := by
    exact_mod_cast (by linarith : (123 : ℝ) ≤ Multigraph.minBalancedCut ends)
  have hD3 : 3 ≤ Multigraph.minBalancedCut ends - 120 := by omega
  have hN : (CNF.tseitinFormula ends χ).vars.toFinset.card ≤ 120 * n :=
    (CNF.card_toFinset_vars_tseitinFormula_le).trans (by simpa using hm)
  have hsize := exp_le_of_refutableInSize (R := R) hN
    (fun w hw' => minBalancedCut_sub_le_of_refutableInDegree_tseitin hG hdeg hw') hD3 hs
  refine le_trans (Real.exp_le_exp.2 ?_) hsize
  have hcast : ((Multigraph.minBalancedCut ends - 120 : ℕ) : ℝ) =
      (Multigraph.minBalancedCut ends : ℝ) - 120 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hcast]
  have hx : (n : ℝ) / 36000 ≤ (Multigraph.minBalancedCut ends : ℝ) - 120 - 3 := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) hx 2
  have hnpos : (0 : ℝ) < n := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

end ExponentialLowerBound

end Cslib.Logic.PL.SheraliAdams

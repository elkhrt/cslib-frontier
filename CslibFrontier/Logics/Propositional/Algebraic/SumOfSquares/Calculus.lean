module

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Positivstellensatz
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-of-Squares Proof Calculus, Inequalities, Reweighing, and Product Pseudoexpectations

This module develops a formal sum-of-squares (SoS) derivation calculus over `MvPolynomial σ ℝ` on
top of `Cslib.Logic.PL.SOS.Psatz` (`Summand` and `PseudoExpectation`), providing:

* Degree-bounded Positivstellensatz certificates (`SosCert`, `SosProof`, `SosLe`, `SosEq`) with
  soundness against pseudoexpectations and feasible real evaluations.
* Closure under addition, nonnegative scaling, multiplication (absorbing repeated inequality
  factors into squared bases), finite sums, finite products, and polynomial substitution.
* Classical low-degree SoS inequalities: Cauchy–Schwarz (both syntactic degree-2 and dual
  pseudoexpectation form), degree-4 Hölder, and a product-variance inequality for `[0, 1]`-bounded
  polynomials.
* Operations on pseudoexpectations: reweighing/conditioning by an SoS-nonnegative polynomial and
  tensor products of independent pseudoexpectations via Kronecker products of PSD moment matrices.

## Main definitions

* `CslibFrontier.SumOfSquares.SosCert`,
  `CslibFrontier.SumOfSquares.SosProof`,
  `CslibFrontier.SumOfSquares.SosLe`,
  `CslibFrontier.SumOfSquares.SosEq`: degree-bounded SoS
  certificates and relations.
* `CslibFrontier.SumOfSquares.reweighPseudoExpectation`:
  conditioning a degree-`D` pseudoexpectation by a degree-`d` SoS-nonnegative polynomial.
* `CslibFrontier.SumOfSquares.prodPseudoExpectation`: product
  pseudoexpectation `P₁ × P₂` on disjoint variable blocks `σ₁ ⊕ σ₂`.

## Main results

* `CslibFrontier.SumOfSquares.SosProof.eval_nonneg_of_pseudoExpectation`
  and `SosLe.eval_le_of_pseudoExpectation`: soundness of SoS derivations under pseudoexpectations.
* `CslibFrontier.SumOfSquares.SosProof.mul`,
  `CslibFrontier.SumOfSquares.SosProof.aeval_comp`: closure under
  multiplication and polynomial substitution.
* `CslibFrontier.SumOfSquares.sos_cauchy_schwarz_mul`,
  `CslibFrontier.SumOfSquares.pseudoExpectation_mul_sq_le`,
  `CslibFrontier.SumOfSquares.sos_holder_four`,
  `CslibFrontier.SumOfSquares.sos_prod_sub_sq_le_sum`: low-degree
  SoS inequalities.
* `CslibFrontier.SumOfSquares.prodPseudoExpectation_rename_mul`:
  factorization of product pseudoexpectations across disjoint variable blocks.
-/

public section

namespace CslibFrontier.SumOfSquares

open MvPolynomial Cslib.Logic.PL.SOS.Psatz
open scoped BigOperators Matrix

section SosCalculus

variable {σ : Type*}

private theorem totalDegree_listSum_le {l : List (MvPolynomial σ ℝ)} {d : ℕ}
    (h : ∀ p ∈ l, p.totalDegree ≤ d) : l.sum.totalDegree ≤ d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons]
    exact (totalDegree_add _ _).trans
      (max_le (h a List.mem_cons_self) (ih fun p hp ↦ h p (List.mem_cons_of_mem _ hp)))

private theorem list_sum_mul (l : List (MvPolynomial σ ℝ)) (a : MvPolynomial σ ℝ) :
    l.sum * a = (l.map (· * a)).sum := by
  induction l with
  | nil => simp
  | cons x t ih => simp [add_mul, ih]

private theorem list_mul_sum (a : MvPolynomial σ ℝ) (l : List (MvPolynomial σ ℝ)) :
    a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => simp
  | cons x t ih => simp [mul_add, ih]

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List (MvPolynomial σ ℝ)) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- A degree-`d` sum-of-squares certificate proving `f ≥ 0` modulo inequality axioms `I`
(`g ≥ 0` for `g ∈ I`) and equality axioms `E` (`q = 0` for `q ∈ E`). -/
structure SosCert (I E : Set (MvPolynomial σ ℝ)) (d : ℕ) (f : MvPolynomial σ ℝ) where
  /-- Equation multiples `(h, q)` representing `h * q` with `q ∈ E`. -/
  eqTerms : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ)
  /-- Nonnegative Positivstellensatz summands `c * s ^ 2 * ∏ g ∈ S, g`. -/
  summands : List (Summand σ ℝ)
  /-- Algebraic identity certifying `f = ∑ h * q + ∑ c * s^2 * ∏ g`. -/
  eq : (eqTerms.map fun p ↦ p.1 * p.2).sum + (summands.map Summand.toPoly).sum = f
  /-- Every equation term uses an axiom from `E`. -/
  eqTerm_mem : ∀ p ∈ eqTerms, p.2 ∈ E
  /-- Every equation term has total degree at most `d`. -/
  totalDegree_eqTerm_le : ∀ p ∈ eqTerms, (p.1 * p.2).totalDegree ≤ d
  /-- Every summand multiplies inequality axioms from `I`. -/
  factors_subset : ∀ t ∈ summands, (t.factors : Set (MvPolynomial σ ℝ)) ⊆ I
  /-- Every summand has a nonnegative real weight. -/
  weight_nonneg : ∀ t ∈ summands, 0 ≤ t.weight
  /-- Every summand has formal degree at most `d`. -/
  degree_le : ∀ t ∈ summands, t.degree ≤ d

/-- Existence of a degree-`d` SoS proof of `f ≥ 0` modulo `(I, E)`. -/
def SosProof (I E : Set (MvPolynomial σ ℝ)) (d : ℕ) (f : MvPolynomial σ ℝ) : Prop :=
  Nonempty (SosCert I E d f)

/-- Existence of a degree-`d` SoS proof of `h ≤ f` (i.e., `f - h ≥ 0`) modulo `(I, E)`. -/
@[expose] def SosLe (I E : Set (MvPolynomial σ ℝ)) (d : ℕ) (h f : MvPolynomial σ ℝ) : Prop :=
  SosProof I E d (f - h)

/-- Existence of a degree-`d` SoS proof of `f = h` (i.e., both `h ≤ f` and `f ≤ h`). -/
@[expose] def SosEq (I E : Set (MvPolynomial σ ℝ)) (d : ℕ) (f h : MvPolynomial σ ℝ) : Prop :=
  SosLe I E d h f ∧ SosLe I E d f h

/-- Unfolding characterization of `SosProof`. -/
theorem sosProof_iff {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {f : MvPolynomial σ ℝ} :
    SosProof I E d f ↔ Nonempty (SosCert I E d f) :=
  Iff.rfl

/-- Unfolding characterization of `SosLe`. -/
theorem sosLe_iff {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {h f : MvPolynomial σ ℝ} :
    SosLe I E d h f ↔ SosProof I E d (f - h) :=
  Iff.rfl

/-- Soundness of degree-`d` SoS certificates under any degree-`D` pseudoexpectation (`d ≤ D`). -/
theorem SosProof.eval_nonneg_of_pseudoExpectation {I E : Set (MvPolynomial σ ℝ)} {d D : ℕ}
    {f : MvPolynomial σ ℝ} (hf : SosProof I E d f) (hd : d ≤ D)
    (P : PseudoExpectation I E D) : 0 ≤ P.toLinearMap f := by
  obtain ⟨c⟩ := hf
  have h := congrArg P.toLinearMap c.eq
  rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map] at h
  dsimp only [Function.comp_def] at h
  rw [List.sum_eq_zero (List.forall_mem_map.2 fun p hp ↦
      P.map_mul_eq_zero _ (c.eqTerm_mem p hp) _ ((c.totalDegree_eqTerm_le p hp).trans hd)),
    zero_add] at h
  rw [← h]
  refine List.sum_nonneg (List.forall_mem_map.2 fun t ht ↦ ?_)
  rw [Summand.toPoly_def, mul_assoc, C_mul', map_smul, smul_eq_mul]
  refine mul_nonneg (c.weight_nonneg t ht)
    (P.map_sq_mul_prod_nonneg t.factors t.base (c.factors_subset t ht) ?_)
  rw [← Summand.degree_def]
  exact (c.degree_le t ht).trans hd

/-- Soundness of degree-`d` SoS inequalities under any degree-`D` pseudoexpectation (`d ≤ D`). -/
theorem SosLe.eval_le_of_pseudoExpectation {I E : Set (MvPolynomial σ ℝ)} {d D : ℕ}
    {h f : MvPolynomial σ ℝ} (hle : SosLe I E d h f) (hd : d ≤ D)
    (P : PseudoExpectation I E D) : P.toLinearMap h ≤ P.toLinearMap f := by
  have h0 := hle.eval_nonneg_of_pseudoExpectation hd P
  rw [map_sub] at h0
  linarith

/-- Soundness of degree-`d` SoS equalities under any degree-`D` pseudoexpectation (`d ≤ D`). -/
theorem SosEq.eval_eq_of_pseudoExpectation {I E : Set (MvPolynomial σ ℝ)} {d D : ℕ}
    {f h : MvPolynomial σ ℝ} (heq : SosEq I E d f h) (hd : d ≤ D)
    (P : PseudoExpectation I E D) : P.toLinearMap f = P.toLinearMap h :=
  le_antisymm (heq.2.eval_le_of_pseudoExpectation hd P) (heq.1.eval_le_of_pseudoExpectation hd P)

/-- Pointwise soundness of an SoS proof at any feasible assignment. -/
theorem SosProof.eval_nonneg {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf : SosProof I E d f) (x : σ → ℝ) (hI : ∀ g ∈ I, 0 ≤ eval x g)
    (hE : ∀ q ∈ E, eval x q = 0) : 0 ≤ eval x f := by
  let P := PseudoExpectation.ofEval (d := d) x hI fun q hq p _ ↦ by
    rw [map_mul, hE q hq, mul_zero]
  simpa [P] using hf.eval_nonneg_of_pseudoExpectation le_rfl P

/-- Monotonicity of SoS proofs in degree and axiom sets. -/
theorem SosProof.mono {I I' E E' : Set (MvPolynomial σ ℝ)} {d d' : ℕ} {f : MvPolynomial σ ℝ}
    (hf : SosProof I E d f) (hI : I ⊆ I') (hE : E ⊆ E') (hd : d ≤ d') :
    SosProof I' E' d' f := by
  obtain ⟨c⟩ := hf
  exact ⟨{ c with
    eqTerm_mem := fun p hp ↦ hE (c.eqTerm_mem p hp)
    totalDegree_eqTerm_le := fun p hp ↦ (c.totalDegree_eqTerm_le p hp).trans hd
    factors_subset := fun t ht ↦ (c.factors_subset t ht).trans hI
    degree_le := fun t ht ↦ (c.degree_le t ht).trans hd }⟩

/-- Monotonicity of SoS inequalities in degree and axiom sets. -/
theorem SosLe.mono {I I' E E' : Set (MvPolynomial σ ℝ)} {d d' : ℕ} {h f : MvPolynomial σ ℝ}
    (hle : SosLe I E d h f) (hI : I ⊆ I') (hE : E ⊆ E') (hd : d ≤ d') :
    SosLe I' E' d' h f :=
  SosProof.mono hle hI hE hd

/-- `0 ≥ 0` in degree `d`. -/
theorem SosProof.zero (I E : Set (MvPolynomial σ ℝ)) (d : ℕ) : SosProof I E d 0 :=
  ⟨⟨[], [], by simp, by simp, by simp, by simp, by simp, by simp⟩⟩

/-- Nonnegative constants are degree-`d` SoS. -/
theorem SosProof.const_nonneg (I E : Set (MvPolynomial σ ℝ)) (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    SosProof I E d (C c) :=
  ⟨⟨[], [⟨∅, c, 1⟩], by simp [Summand.toPoly_def], by simp, by simp, by simp,
    by simpa using hc, by simp [Summand.degree_def]⟩⟩

/-- Every square `s ^ 2` is SoS in degree `2 * s.totalDegree`. -/
theorem SosProof.sq (I E : Set (MvPolynomial σ ℝ)) (s : MvPolynomial σ ℝ) :
    SosProof I E (2 * s.totalDegree) (s ^ 2) :=
  ⟨⟨[], [⟨∅, 1, s⟩], by simp [Summand.toPoly_def], by simp, by simp, by simp,
    by simp, by simp [Summand.degree_def]⟩⟩

/-- Weighted square `C c * s ^ 2` for `c ≥ 0` is SoS in degree `2 * s.totalDegree`. -/
theorem SosProof.const_mul_sq (I E : Set (MvPolynomial σ ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (s : MvPolynomial σ ℝ) : SosProof I E (2 * s.totalDegree) (C c * s ^ 2) :=
  ⟨⟨[], [⟨∅, c, s⟩], by simp [Summand.toPoly_def], by simp, by simp, by simp,
    by simpa using hc, by simp [Summand.degree_def]⟩⟩

/-- Every inequality axiom `g ∈ I` is SoS in degree `g.totalDegree`. -/
theorem SosProof.of_mem_ineq {I E : Set (MvPolynomial σ ℝ)} {g : MvPolynomial σ ℝ} (hg : g ∈ I) :
    SosProof I E g.totalDegree g :=
  ⟨⟨[], [⟨{g}, 1, 1⟩], by simp [Summand.toPoly_def], by simp, by simp,
    by simp [hg], by simp, by simp [Summand.degree_def]⟩⟩

/-- Every multiple `h * q` of an equality axiom `q ∈ E` has an SoS proof of `h * q ≥ 0`. -/
theorem SosProof.of_mul_eq {I E : Set (MvPolynomial σ ℝ)} {q : MvPolynomial σ ℝ} (hq : q ∈ E)
    (h : MvPolynomial σ ℝ) : SosProof I E (h * q).totalDegree (h * q) :=
  ⟨⟨[(h, q)], [], by simp, by simp [hq], by simp, by simp, by simp, by simp⟩⟩

/-- An equality axiom `q ∈ E` gives `SosEq I E (h * q).totalDegree (h * q) 0`. -/
theorem SosEq.of_mul_eq {I E : Set (MvPolynomial σ ℝ)} {q : MvPolynomial σ ℝ} (hq : q ∈ E)
    (h : MvPolynomial σ ℝ) : SosEq I E (h * q).totalDegree (h * q) 0 := by
  refine ⟨?_, ?_⟩
  · simpa [SosLe] using SosProof.of_mul_eq (I := I) hq h
  · have hdeg : (-h * q).totalDegree ≤ (h * q).totalDegree := by
      rw [neg_mul, totalDegree_neg]
    simpa [SosLe, neg_mul] using
      (SosProof.of_mul_eq (I := I) hq (-h)).mono Set.Subset.rfl Set.Subset.rfl hdeg

/-- Addition of SoS proofs preserves the degree bound. -/
theorem SosProof.add {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {f₁ f₂ : MvPolynomial σ ℝ}
    (h₁ : SosProof I E d f₁) (h₂ : SosProof I E d f₂) : SosProof I E d (f₁ + f₂) := by
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  have hc₁ := c₁.eq
  have hc₂ := c₂.eq
  refine ⟨⟨c₁.eqTerms ++ c₂.eqTerms, c₁.summands ++ c₂.summands, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
    conv_rhs => rw [← hc₁, ← hc₂]
    ring
  · intro p hp; rcases List.mem_append.1 hp with hp | hp
    · exact c₁.eqTerm_mem p hp
    · exact c₂.eqTerm_mem p hp
  · intro p hp; rcases List.mem_append.1 hp with hp | hp
    · exact c₁.totalDegree_eqTerm_le p hp
    · exact c₂.totalDegree_eqTerm_le p hp
  · intro t ht; rcases List.mem_append.1 ht with ht | ht
    · exact c₁.factors_subset t ht
    · exact c₂.factors_subset t ht
  · intro t ht; rcases List.mem_append.1 ht with ht | ht
    · exact c₁.weight_nonneg t ht
    · exact c₂.weight_nonneg t ht
  · intro t ht; rcases List.mem_append.1 ht with ht | ht
    · exact c₁.degree_le t ht
    · exact c₂.degree_le t ht

/-- Nonnegative scalar multiplication of an SoS proof preserves degree. -/
theorem SosProof.smul_nonneg {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {f : MvPolynomial σ ℝ} (hf : SosProof I E d f) : SosProof I E d (C a * f) := by
  obtain ⟨c⟩ := hf
  have hc := c.eq
  refine ⟨⟨c.eqTerms.map fun p ↦ (C a * p.1, p.2),
    c.summands.map fun t ↦ ⟨t.factors, a * t.weight, t.base⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · conv_rhs => rw [← hc]
    rw [mul_add, list_mul_sum, list_mul_sum, List.map_map, List.map_map, List.map_map,
      List.map_map]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
      simp only [Function.comp_apply, mul_assoc]
    · refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
      simp only [Function.comp_apply, Summand.toPoly_def, map_mul]
      ring
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact c.eqTerm_mem q hq
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    calc (C a * q.1 * q.2).totalDegree
        = (C a * (q.1 * q.2)).totalDegree := by rw [mul_assoc]
      _ ≤ (C a).totalDegree + (q.1 * q.2).totalDegree := totalDegree_mul _ _
      _ ≤ d := by rw [totalDegree_C, zero_add]; exact c.totalDegree_eqTerm_le q hq
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact c.factors_subset s hs
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact mul_nonneg ha (c.weight_nonneg s hs)
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    simpa [Summand.degree_def] using c.degree_le s hs

/-- Finite sums of degree-`d` SoS proofs are degree-`d` SoS proofs. -/
theorem SosProof.finset_sum {ι : Type*} {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial σ ℝ) (hf : ∀ i ∈ s, SosProof I E d (f i)) :
    SosProof I E d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SosProof.zero I E d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Product of two `Summand`s as a single `Summand`, moving repeated factors into the squared
base. -/
private noncomputable def mulSummand [DecidableEq (MvPolynomial σ ℝ)]
    (t₁ t₂ : Summand σ ℝ) : Summand σ ℝ where
  factors := symmDiff t₁.factors t₂.factors
  weight := t₁.weight * t₂.weight
  base := t₁.base * t₂.base * ∏ f ∈ t₁.factors ∩ t₂.factors, f

private theorem mulSummand_toPoly [DecidableEq (MvPolynomial σ ℝ)]
    (t₁ t₂ : Summand σ ℝ) : (mulSummand t₁ t₂).toPoly = t₁.toPoly * t₂.toPoly := by
  simp only [mulSummand, Summand.toPoly_def, map_mul]
  have h1 : ∏ f ∈ t₁.factors, f =
      (∏ f ∈ t₁.factors \ t₂.factors, f) * ∏ f ∈ t₁.factors ∩ t₂.factors, f := by
    rw [← Finset.sdiff_inter_self_left t₁.factors t₂.factors]
    exact (Finset.prod_sdiff Finset.inter_subset_left).symm
  have h2 : ∏ f ∈ t₂.factors, f =
      (∏ f ∈ t₂.factors \ t₁.factors, f) * ∏ f ∈ t₂.factors ∩ t₁.factors, f := by
    rw [← Finset.sdiff_inter_self_left t₂.factors t₁.factors]
    exact (Finset.prod_sdiff Finset.inter_subset_left).symm
  have hsym : ∏ f ∈ symmDiff t₁.factors t₂.factors, f =
      (∏ f ∈ t₁.factors \ t₂.factors, f) * ∏ f ∈ t₂.factors \ t₁.factors, f := by
    rw [Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  rw [hsym, h1, h2, Finset.inter_comm t₂.factors t₁.factors]
  ring

private theorem mulSummand_factors_subset [DecidableEq (MvPolynomial σ ℝ)]
    {I : Set (MvPolynomial σ ℝ)} {t₁ t₂ : Summand σ ℝ}
    (h₁ : (t₁.factors : Set (MvPolynomial σ ℝ)) ⊆ I)
    (h₂ : (t₂.factors : Set (MvPolynomial σ ℝ)) ⊆ I) :
    ((mulSummand t₁ t₂).factors : Set (MvPolynomial σ ℝ)) ⊆ I := by
  intro f hf
  simp only [mulSummand, Finset.mem_coe, Finset.mem_symmDiff] at hf
  rcases hf with ⟨h, _⟩ | ⟨h, _⟩
  · exact h₁ h
  · exact h₂ h

private theorem mulSummand_degree_le [DecidableEq (MvPolynomial σ ℝ)]
    (t₁ t₂ : Summand σ ℝ) : (mulSummand t₁ t₂).degree ≤ t₁.degree + t₂.degree := by
  simp only [mulSummand, Summand.degree_def]
  have hb : (t₁.base * t₂.base * ∏ f ∈ t₁.factors ∩ t₂.factors, f).totalDegree ≤
      t₁.base.totalDegree + t₂.base.totalDegree +
        ∑ f ∈ t₁.factors ∩ t₂.factors, f.totalDegree := by
    refine (totalDegree_mul _ _).trans (add_le_add (totalDegree_mul _ _) ?_)
    exact totalDegree_finsetProd _ _
  have hsum : ∑ f ∈ symmDiff t₁.factors t₂.factors, f.totalDegree +
      2 * ∑ f ∈ t₁.factors ∩ t₂.factors, f.totalDegree =
      ∑ f ∈ t₁.factors, f.totalDegree + ∑ f ∈ t₂.factors, f.totalDegree := by
    rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
    have h1 : ∑ f ∈ t₁.factors \ t₂.factors, f.totalDegree +
        ∑ f ∈ t₁.factors ∩ t₂.factors, f.totalDegree = ∑ f ∈ t₁.factors, f.totalDegree := by
      rw [← Finset.sdiff_inter_self_left t₁.factors t₂.factors]
      exact Finset.sum_sdiff Finset.inter_subset_left
    have h2 : ∑ f ∈ t₂.factors \ t₁.factors, f.totalDegree +
        ∑ f ∈ t₂.factors ∩ t₁.factors, f.totalDegree = ∑ f ∈ t₂.factors, f.totalDegree := by
      rw [← Finset.sdiff_inter_self_left t₂.factors t₁.factors]
      exact Finset.sum_sdiff Finset.inter_subset_left
    rw [Finset.inter_comm t₂.factors t₁.factors] at h2
    omega
  omega

/-- Multiplying two SoS proofs adds their degrees. -/
theorem SosProof.mul {I E : Set (MvPolynomial σ ℝ)} {d₁ d₂ : ℕ} {f₁ f₂ : MvPolynomial σ ℝ}
    (h₁ : SosProof I E d₁ f₁) (h₂ : SosProof I E d₂ f₂) :
    SosProof I E (d₁ + d₂) (f₁ * f₂) := by
  classical
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  have hc₁ := c₁.eq
  have hc₂ := c₂.eq
  let eq1 : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ) :=
    c₁.eqTerms.map fun p ↦ (p.1 * f₂, p.2)
  let s1Poly : MvPolynomial σ ℝ := (c₁.summands.map Summand.toPoly).sum
  let eq2 : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ) :=
    c₂.eqTerms.map fun p ↦ (s1Poly * p.1, p.2)
  let sums : List (Summand σ ℝ) :=
    c₁.summands.flatMap fun t₁ ↦ c₂.summands.map fun t₂ ↦ mulSummand t₁ t₂
  have hf₂_deg : f₂.totalDegree ≤ d₂ := by
    rw [← hc₂]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact totalDegree_listSum_le fun p hp ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact c₂.totalDegree_eqTerm_le q hq
    · exact totalDegree_listSum_le fun p hp ↦ by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
        exact (Summand.totalDegree_toPoly_le t).trans (c₂.degree_le t ht)
  have hs1_deg : s1Poly.totalDegree ≤ d₁ := by
    exact totalDegree_listSum_le fun p hp ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      exact (Summand.totalDegree_toPoly_le t).trans (c₁.degree_le t ht)
  refine ⟨⟨eq1 ++ eq2, sums, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have heq1 : (eq1.map fun p ↦ p.1 * p.2).sum =
        (c₁.eqTerms.map fun p ↦ p.1 * p.2).sum * f₂ := by
      rw [list_sum_mul, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
      simp only [Function.comp_apply]; ring
    have heq2 : (eq2.map fun p ↦ p.1 * p.2).sum =
        s1Poly * (c₂.eqTerms.map fun p ↦ p.1 * p.2).sum := by
      rw [list_mul_sum, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
      simp only [Function.comp_apply]; ring
    have hsums : (sums.map Summand.toPoly).sum =
        s1Poly * (c₂.summands.map Summand.toPoly).sum := by
      change ((c₁.summands.flatMap fun t₁ ↦ c₂.summands.map fun t₂ ↦ mulSummand t₁ t₂).map
        Summand.toPoly).sum = _
      rw [List.map_flatMap, list_sum_flatMap, list_sum_mul, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t₁ _ ↦ ?_)
      simp only [Function.comp_apply, List.map_map]
      rw [list_mul_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t₂ _ ↦ ?_)
      simp only [Function.comp_apply, mulSummand_toPoly]
    rw [List.map_append, List.sum_append, heq1, heq2, hsums]
    calc (c₁.eqTerms.map fun p ↦ p.1 * p.2).sum * f₂ +
            s1Poly * (c₂.eqTerms.map fun p ↦ p.1 * p.2).sum +
            s1Poly * (c₂.summands.map Summand.toPoly).sum
        = (c₁.eqTerms.map fun p ↦ p.1 * p.2).sum * f₂ +
            s1Poly * ((c₂.eqTerms.map fun p ↦ p.1 * p.2).sum +
              (c₂.summands.map Summand.toPoly).sum) := by ring
      _ = (c₁.eqTerms.map fun p ↦ p.1 * p.2).sum * f₂ + s1Poly * f₂ := by rw [hc₂]
      _ = ((c₁.eqTerms.map fun p ↦ p.1 * p.2).sum + s1Poly) * f₂ := by ring
      _ = f₁ * f₂ := by rw [hc₁]
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact c₁.eqTerm_mem q hq
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact c₂.eqTerm_mem q hq
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      calc (q.1 * f₂ * q.2).totalDegree
          = ((q.1 * q.2) * f₂).totalDegree := by ring_nf
        _ ≤ (q.1 * q.2).totalDegree + f₂.totalDegree := totalDegree_mul _ _
        _ ≤ d₁ + d₂ := add_le_add (c₁.totalDegree_eqTerm_le q hq) hf₂_deg
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      calc (s1Poly * q.1 * q.2).totalDegree
          = (s1Poly * (q.1 * q.2)).totalDegree := by rw [mul_assoc]
        _ ≤ s1Poly.totalDegree + (q.1 * q.2).totalDegree := totalDegree_mul _ _
        _ ≤ d₁ + d₂ := add_le_add hs1_deg (c₂.totalDegree_eqTerm_le q hq)
  · intro t ht
    obtain ⟨t₁, ht₁, ht'⟩ := List.mem_flatMap.1 ht
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 ht'
    exact mulSummand_factors_subset (c₁.factors_subset t₁ ht₁) (c₂.factors_subset t₂ ht₂)
  · intro t ht
    obtain ⟨t₁, ht₁, ht'⟩ := List.mem_flatMap.1 ht
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 ht'
    exact mul_nonneg (c₁.weight_nonneg t₁ ht₁) (c₂.weight_nonneg t₂ ht₂)
  · intro t ht
    obtain ⟨t₁, ht₁, ht'⟩ := List.mem_flatMap.1 ht
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 ht'
    exact (mulSummand_degree_le t₁ t₂).trans
      (add_le_add (c₁.degree_le t₁ ht₁) (c₂.degree_le t₂ ht₂))

/-- Finite products of SoS proofs have degree at most the sum of their degrees. -/
theorem SosProof.finset_prod {ι : Type*} {I E : Set (MvPolynomial σ ℝ)}
    (s : Finset ι) (d : ι → ℕ) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i ∈ s, SosProof I E (d i) (f i)) :
    SosProof I E (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SosProof.const_nonneg I E 0 (zero_le_one (α := ℝ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Reflexivity of `SosLe`. -/
theorem SosLe.refl (I E : Set (MvPolynomial σ ℝ)) (d : ℕ) (f : MvPolynomial σ ℝ) :
    SosLe I E d f f := by
  simpa [SosLe] using SosProof.zero I E d

/-- Transitivity of `SosLe`. -/
theorem SosLe.trans {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {f g h : MvPolynomial σ ℝ}
    (h₁ : SosLe I E d f g) (h₂ : SosLe I E d g h) : SosLe I E d f h := by
  have heq : h - f = (h - g) + (g - f) := by ring
  rw [SosLe, heq]
  exact SosProof.add h₂ h₁

/-- Addition of `SosLe` inequalities. -/
theorem SosLe.add {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {f₁ f₂ g₁ g₂ : MvPolynomial σ ℝ}
    (h₁ : SosLe I E d f₁ g₁) (h₂ : SosLe I E d f₂ g₂) :
    SosLe I E d (f₁ + f₂) (g₁ + g₂) := by
  have heq : (g₁ + g₂) - (f₁ + f₂) = (g₁ - f₁) + (g₂ - f₂) := by ring
  rw [SosLe, heq]
  exact SosProof.add h₁ h₂

/-- Nonnegative scalar multiplication of `SosLe`. -/
theorem SosLe.smul_nonneg {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {f g : MvPolynomial σ ℝ} (h : SosLe I E d f g) : SosLe I E d (C a * f) (C a * g) := by
  have heq : C a * g - C a * f = C a * (g - f) := by ring
  rw [SosLe, heq]
  exact SosProof.smul_nonneg ha h

/-- Multiplying an `SosLe` inequality by a nonnegative SoS polynomial. -/
theorem SosLe.mul_nonneg {I E : Set (MvPolynomial σ ℝ)} {d₁ d₂ : ℕ}
    {f g p : MvPolynomial σ ℝ} (h : SosLe I E d₁ f g) (hp : SosProof I E d₂ p) :
    SosLe I E (d₁ + d₂) (f * p) (g * p) := by
  have heq : g * p - f * p = (g - f) * p := by ring
  rw [SosLe, heq]
  exact SosProof.mul h hp

/-- Finite sum of `SosLe` inequalities. -/
theorem SosLe.finset_sum {ι : Type*} {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (s : Finset ι) (f g : ι → MvPolynomial σ ℝ)
    (h : ∀ i ∈ s, SosLe I E d (f i) (g i)) :
    SosLe I E d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [SosLe, ← Finset.sum_sub_distrib]
  exact SosProof.finset_sum s (fun i ↦ g i - f i) h

/-- Polynomial substitution into an SoS proof: if `p(x) ≥ 0` has a degree-`d` SoS proof from
`(I₀, E₀)` and each substituted axiom `aeval g a` has a degree-`(a.totalDegree * d')` SoS proof
from `(I, E)` (for `a ∈ I₀`) and equals `0` modulo `E` (for `a ∈ E₀`), and every `g i` has total
degree at most `d_g`, then `aeval g p ≥ 0` has an SoS proof of degree `d * max d_g d'` from
`(I, E)`. -/
theorem SosProof.aeval_comp {τ : Type*} {I₀ E₀ : Set (MvPolynomial τ ℝ)}
    {I E : Set (MvPolynomial σ ℝ)} {d d_g d' : ℕ} {p : MvPolynomial τ ℝ}
    (hp : SosProof I₀ E₀ d p) (g : τ → MvPolynomial σ ℝ)
    (hg_deg : ∀ i, (g i).totalDegree ≤ d_g)
    (hI : ∀ a ∈ I₀, SosProof I E (a.totalDegree * d') (aeval g a))
    (hE : ∀ q ∈ E₀, ∀ h : MvPolynomial τ ℝ, (h * q).totalDegree ≤ d →
      SosProof I E (d * max d_g d') (aeval g (h * q))) :
    SosProof I E (d * max d_g d') (aeval g p) := by
  obtain ⟨c⟩ := hp
  have hc := c.eq
  have heq : aeval g p =
      (c.eqTerms.map fun pair ↦ aeval g (pair.1 * pair.2)).sum +
        (c.summands.map fun t ↦ aeval g t.toPoly).sum := by
    conv_lhs => rw [← hc]
    rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
    rfl
  rw [heq]
  have h1 : SosProof I E (d * max d_g d')
      (c.eqTerms.map fun pair ↦ aeval g (pair.1 * pair.2)).sum := by
    have : ∀ l : List (MvPolynomial τ ℝ × MvPolynomial τ ℝ),
        (∀ pair ∈ l, pair.2 ∈ E₀ ∧ (pair.1 * pair.2).totalDegree ≤ d) →
        SosProof I E (d * max d_g d') (l.map fun pair ↦ aeval g (pair.1 * pair.2)).sum := by
      intro l hl
      induction l with
      | nil => exact SosProof.zero I E _
      | cons pair rest ih =>
        rw [List.map_cons, List.sum_cons]
        have hp' := hl pair List.mem_cons_self
        exact (hE pair.2 hp'.1 pair.1 hp'.2).add
          (ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
    exact this c.eqTerms fun pair hpair ↦
      ⟨c.eqTerm_mem pair hpair, c.totalDegree_eqTerm_le pair hpair⟩
  have h2 : SosProof I E (d * max d_g d') (c.summands.map fun t ↦ aeval g t.toPoly).sum := by
    have hdeg_aeval : ∀ r : MvPolynomial τ ℝ, (aeval g r).totalDegree ≤ r.totalDegree * d_g := by
      intro r
      rw [aeval_def, eval₂_eq]
      refine totalDegree_finsetSum_le fun m hm ↦ ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
      change (∏ i ∈ m.support, g i ^ m i).totalDegree ≤ r.totalDegree * d_g
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ i ∈ m.support, (g i ^ m i).totalDegree
          ≤ ∑ i ∈ m.support, m i * (g i).totalDegree :=
            Finset.sum_le_sum fun i _ ↦ totalDegree_pow _ _
        _ ≤ ∑ i ∈ m.support, m i * d_g :=
            Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hg_deg i)
        _ = (∑ i ∈ m.support, m i) * d_g := (Finset.sum_mul _ _ _).symm
        _ ≤ r.totalDegree * d_g :=
            Nat.mul_le_mul_right _ (le_totalDegree hm)
    have : ∀ l : List (Summand τ ℝ),
        (∀ t ∈ l, (t.factors : Set (MvPolynomial τ ℝ)) ⊆ I₀ ∧ 0 ≤ t.weight ∧ t.degree ≤ d) →
        SosProof I E (d * max d_g d') (l.map fun t ↦ aeval g t.toPoly).sum := by
      intro l hl
      induction l with
      | nil => exact SosProof.zero I E _
      | cons t rest ih =>
        rw [List.map_cons, List.sum_cons]
        obtain ⟨hfac, hw, hdeg⟩ := hl t List.mem_cons_self
        have ht : SosProof I E (d * max d_g d') (aeval g t.toPoly) := by
          rw [Summand.toPoly_def, map_mul, map_mul, map_pow, map_prod, aeval_C,
            MvPolynomial.algebraMap_eq]
          have hsq : SosProof I E (2 * (aeval g t.base).totalDegree)
              (C t.weight * (aeval g t.base) ^ 2) :=
            SosProof.const_mul_sq I E hw (aeval g t.base)
          have hprod : SosProof I E (∑ f ∈ t.factors, f.totalDegree * d')
              (∏ f ∈ t.factors, aeval g f) :=
            SosProof.finset_prod t.factors (fun f ↦ f.totalDegree * d')
              (fun f ↦ aeval g f) (fun f hf ↦ hI f (hfac hf))
          refine (hsq.mul hprod).mono Set.Subset.rfl Set.Subset.rfl ?_
          have hbase : 2 * (aeval g t.base).totalDegree ≤ 2 * t.base.totalDegree * max d_g d' := by
            calc 2 * (aeval g t.base).totalDegree
                ≤ 2 * (t.base.totalDegree * d_g) := Nat.mul_le_mul_left 2 (hdeg_aeval t.base)
              _ = 2 * t.base.totalDegree * d_g := (Nat.mul_assoc _ _ _).symm
              _ ≤ 2 * t.base.totalDegree * max d_g d' := Nat.mul_le_mul_left _ (le_max_left _ _)
          have hprodd : ∑ f ∈ t.factors, f.totalDegree * d' ≤
              (∑ f ∈ t.factors, f.totalDegree) * max d_g d' := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun f _ ↦ Nat.mul_le_mul_left _ (le_max_right _ _)
          calc 2 * (aeval g t.base).totalDegree + ∑ f ∈ t.factors, f.totalDegree * d'
              ≤ 2 * t.base.totalDegree * max d_g d' +
                  (∑ f ∈ t.factors, f.totalDegree) * max d_g d' := add_le_add hbase hprodd
            _ = t.degree * max d_g d' := by rw [← add_mul, Summand.degree_def]
            _ ≤ d * max d_g d' := Nat.mul_le_mul_right _ hdeg
        exact ht.add (ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))
    exact this c.summands fun t ht ↦
      ⟨c.factors_subset t ht, c.weight_nonneg t ht, c.degree_le t ht⟩
  exact h1.add h2

/-! ### Basic SoS Inequalities -/

/-- Degree-2 SoS Cauchy–Schwarz inequality
`Y * Z ≤ (ε / 2) * Y ^ 2 + (1 / (2 * ε)) * Z ^ 2` for all `ε > 0`. -/
theorem sos_cauchy_schwarz_mul (I E : Set (MvPolynomial σ ℝ)) {ε : ℝ} (hε : 0 < ε)
    (Y Z : MvPolynomial σ ℝ) :
    SosLe I E (2 * max Y.totalDegree Z.totalDegree) (Y * Z)
      (C (ε / 2) * Y ^ 2 + C (1 / (2 * ε)) * Z ^ 2) := by
  have heq : (C (ε / 2) * Y ^ 2 + C (1 / (2 * ε)) * Z ^ 2) - Y * Z =
      C (1 / (2 * ε)) * (C ε * Y - Z) ^ 2 := by
    have hε0 : ε ≠ 0 := hε.ne'
    have h1 : (C (1 / (2 * ε)) : MvPolynomial σ ℝ) * C ε ^ 2 = C (ε / 2) := by
      rw [← map_pow, ← map_mul]; congr 1; field_simp
    have h2 : (C (1 / (2 * ε)) : MvPolynomial σ ℝ) * (2 * C ε) = 1 := by
      rw [(map_ofNat (C : ℝ →+* MvPolynomial σ ℝ) 2).symm, ← map_mul, ← map_mul]
      have : 1 / (2 * ε) * (2 * ε) = 1 := by field_simp
      rw [this, map_one]
    calc C (ε / 2) * Y ^ 2 + C (1 / (2 * ε)) * Z ^ 2 - Y * Z
        = (C (1 / (2 * ε)) * C ε ^ 2) * Y ^ 2 + C (1 / (2 * ε)) * Z ^ 2 -
            (C (1 / (2 * ε)) * (2 * C ε)) * (Y * Z) := by rw [h1, h2, one_mul]
      _ = C (1 / (2 * ε)) * (C ε * Y - Z) ^ 2 := by ring
  rw [SosLe, heq]
  have hdeg : (C ε * Y - Z).totalDegree ≤ max Y.totalDegree Z.totalDegree := by
    refine (totalDegree_sub _ _).trans (max_le_max ?_ le_rfl)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])
  exact (SosProof.const_mul_sq I E (by positivity) (C ε * Y - Z)).mono Set.Subset.rfl
    Set.Subset.rfl (Nat.mul_le_mul_left 2 hdeg)

/-- Cauchy–Schwarz inequality for a degree-`D` pseudoexpectation `P` with
`D ≥ 2 * max (deg f) (deg g)`. -/
theorem pseudoExpectation_mul_sq_le {I E : Set (MvPolynomial σ ℝ)} {D : ℕ}
    (P : PseudoExpectation I E D) {f g : MvPolynomial σ ℝ}
    (hf : 2 * f.totalDegree ≤ D) (hg : 2 * g.totalDegree ≤ D) :
    (P.toLinearMap (f * g)) ^ 2 ≤ P.toLinearMap (f ^ 2) * P.toLinearMap (g ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ P.toLinearMap (f ^ 2) * t ^ 2 +
      2 * P.toLinearMap (f * g) * t + P.toLinearMap (g ^ 2) := by
    intro t
    have hdeg : 2 * (C t * f + g).totalDegree ≤ D := by
      have hd : (C t * f + g).totalDegree ≤ max f.totalDegree g.totalDegree := by
        refine (totalDegree_add _ _).trans (max_le_max ?_ le_rfl)
        exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])
      omega
    have hnn := P.map_sq_mul_prod_nonneg ∅ (C t * f + g) (by simp) (by simpa using hdeg)
    rw [Finset.prod_empty, mul_one] at hnn
    have hexp : (C t * f + g) ^ 2 = C (t ^ 2) * f ^ 2 + C (2 * t) * (f * g) + g ^ 2 := by
      simp only [map_pow, map_mul, map_ofNat]; ring
    rw [hexp, map_add, map_add, C_mul', C_mul', map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hnn
    linarith
  have hf2 : 0 ≤ P.toLinearMap (f ^ 2) := by
    simpa using P.map_sq_mul_prod_nonneg ∅ f (by simp) (by simpa using hf)
  rcases hf2.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    have hlin : ∀ t : ℝ, 0 ≤ 2 * P.toLinearMap (f * g) * t + P.toLinearMap (g ^ 2) := by
      intro t; simpa [← h0] using hquad t
    have hfg : P.toLinearMap (f * g) = 0 := by
      by_contra hne
      have hbad := hlin (-(P.toLinearMap (g ^ 2) + 1) / (2 * P.toLinearMap (f * g)))
      have h2ne : 2 * P.toLinearMap (f * g) ≠ 0 := mul_ne_zero two_ne_zero hne
      have : 2 * P.toLinearMap (f * g) *
          (-(P.toLinearMap (g ^ 2) + 1) / (2 * P.toLinearMap (f * g))) +
          P.toLinearMap (g ^ 2) = -1 := by field_simp; ring
      linarith
    simp [hfg]
  · have hmin := hquad (-P.toLinearMap (f * g) / P.toLinearMap (f ^ 2))
    have hne := hpos.ne'
    have hmul := mul_nonneg hpos.le hmin
    have hsimp : P.toLinearMap (f ^ 2) * (P.toLinearMap (f ^ 2) *
        (-P.toLinearMap (f * g) / P.toLinearMap (f ^ 2)) ^ 2 +
        2 * P.toLinearMap (f * g) * (-P.toLinearMap (f * g) / P.toLinearMap (f ^ 2)) +
        P.toLinearMap (g ^ 2)) =
        P.toLinearMap (f ^ 2) * P.toLinearMap (g ^ 2) - (P.toLinearMap (f * g)) ^ 2 := by
      field_simp; ring
    linarith

/-- Degree-4 SoS Hölder inequality
`Y ^ 3 * Z ≤ (3 * ν / 4) * Y ^ 4 + (1 / (4 * ν ^ 3)) * Z ^ 4` for all `ν > 0`. -/
theorem sos_holder_four (I E : Set (MvPolynomial σ ℝ)) {ν : ℝ} (hν : 0 < ν)
    (Y Z : MvPolynomial σ ℝ) :
    SosLe I E (4 * max Y.totalDegree Z.totalDegree) (Y ^ 3 * Z)
      (C (3 * ν / 4) * Y ^ 4 + C (1 / (4 * ν ^ 3)) * Z ^ 4) := by
  have heq : (C (3 * ν / 4) * Y ^ 4 + C (1 / (4 * ν ^ 3)) * Z ^ 4) - Y ^ 3 * Z =
      C (1 / (2 * ν ^ 3)) * (C ν * Y * (C ν * Y - Z)) ^ 2 +
        C (1 / (4 * ν ^ 3)) * ((C ν * Y - Z) * (C ν * Y + Z)) ^ 2 := by
    have hν0 : ν ≠ 0 := hν.ne'
    have h1 : (C (1 / (2 * ν ^ 3)) : MvPolynomial σ ℝ) * C ν ^ 4 +
        C (1 / (4 * ν ^ 3)) * C ν ^ 4 = C (3 * ν / 4) := by
      rw [← map_pow, ← map_mul, ← map_mul, ← map_add]; congr 1; field_simp; ring
    have h2 : (C (1 / (2 * ν ^ 3)) : MvPolynomial σ ℝ) * (2 * C ν ^ 3) = 1 := by
      rw [(map_ofNat (C : ℝ →+* MvPolynomial σ ℝ) 2).symm, ← map_pow, ← map_mul, ← map_mul]
      have : 1 / (2 * ν ^ 3) * (2 * ν ^ 3) = 1 := by field_simp
      rw [this, map_one]
    have h3 : (C (1 / (2 * ν ^ 3)) : MvPolynomial σ ℝ) * C ν ^ 2 =
        C (1 / (4 * ν ^ 3)) * (2 * C ν ^ 2) := by
      rw [(map_ofNat (C : ℝ →+* MvPolynomial σ ℝ) 2).symm, ← map_pow, ← map_mul, ← map_mul,
        ← map_mul]; congr 1; field_simp; ring
    calc C (3 * ν / 4) * Y ^ 4 + C (1 / (4 * ν ^ 3)) * Z ^ 4 - Y ^ 3 * Z
        = (C (1 / (2 * ν ^ 3)) * C ν ^ 4 + C (1 / (4 * ν ^ 3)) * C ν ^ 4) * Y ^ 4 +
            C (1 / (4 * ν ^ 3)) * Z ^ 4 -
            (C (1 / (2 * ν ^ 3)) * (2 * C ν ^ 3)) * (Y ^ 3 * Z) +
            (C (1 / (2 * ν ^ 3)) * C ν ^ 2 - C (1 / (4 * ν ^ 3)) * (2 * C ν ^ 2)) *
              (Y ^ 2 * Z ^ 2) := by rw [h1, h2, h3, one_mul, sub_self, zero_mul, add_zero]
      _ = C (1 / (2 * ν ^ 3)) * (C ν * Y * (C ν * Y - Z)) ^ 2 +
            C (1 / (4 * ν ^ 3)) * ((C ν * Y - Z) * (C ν * Y + Z)) ^ 2 := by ring
  rw [SosLe, heq]
  have hY : (C ν * Y).totalDegree ≤ max Y.totalDegree Z.totalDegree :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact le_max_left _ _)
  have hsub : (C ν * Y - Z).totalDegree ≤ max Y.totalDegree Z.totalDegree :=
    (totalDegree_sub _ _).trans (max_le hY (le_max_right _ _))
  have hadd : (C ν * Y + Z).totalDegree ≤ max Y.totalDegree Z.totalDegree :=
    (totalDegree_add _ _).trans (max_le hY (le_max_right _ _))
  have hd1 : 2 * (C ν * Y * (C ν * Y - Z)).totalDegree ≤ 4 * max Y.totalDegree Z.totalDegree := by
    have := (totalDegree_mul _ _).trans (add_le_add hY hsub); omega
  have hd2 : 2 * ((C ν * Y - Z) * (C ν * Y + Z)).totalDegree ≤
      4 * max Y.totalDegree Z.totalDegree := by
    have := (totalDegree_mul _ _).trans (add_le_add hsub hadd); omega
  exact ((SosProof.const_mul_sq I E (by positivity) _).mono Set.Subset.rfl Set.Subset.rfl hd1).add
    ((SosProof.const_mul_sq I E (by positivity) _).mono Set.Subset.rfl Set.Subset.rfl hd2)

/-- Product-variance SoS inequality: for polynomials `x_i` certifiably in `[0, 1]` of degree
`d`, `∏_{i < k} x_i - (∏_{i < k} x_i)^2 ≤ ∑_{i < k} (x_i - x_i^2)` in SoS degree
`2 * k * d`. -/
theorem sos_prod_sub_sq_le_sum {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (k : ℕ) (x : Fin k → MvPolynomial σ ℝ)
    (h0 : ∀ i, SosProof I E d (x i))
    (h1 : ∀ i, SosProof I E d (1 - x i)) :
    SosLe I E (2 * k * d)
      ((∏ i, x i) - (∏ i, x i) ^ 2)
      (∑ i, (x i - (x i) ^ 2)) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, one_pow, sub_self]
    exact SosLe.refl I E _ 0
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    set y := ∏ i : Fin k, x i.castSucc
    set z := x (Fin.last k)
    have hy0 : SosProof I E (k * d) y := by
      simpa using SosProof.finset_prod Finset.univ (fun _ : Fin k ↦ d)
        (fun i ↦ x i.castSucc) (fun i _ ↦ h0 i.castSucc)
    have hy1 : SosProof I E (k * d) (1 - y) := by
      clear ih hy0
      induction k with
      | zero => simpa [y] using SosProof.zero I E 0
      | succ m ihm =>
        change SosProof I E ((m + 1) * d) (1 - ∏ i : Fin (m + 1), x i.castSucc)
        rw [Fin.prod_univ_castSucc]
        have hstep : 1 - (∏ i : Fin m, x i.castSucc.castSucc) * x (Fin.last m).castSucc =
            (1 - ∏ i : Fin m, x i.castSucc.castSucc) * x (Fin.last m).castSucc +
              (1 - x (Fin.last m).castSucc) := by ring
        rw [hstep]
        have hrec := ihm (fun i ↦ x i.castSucc) (fun i ↦ h0 i.castSucc) (fun i ↦ h1 i.castSucc)
        have hd : m * d + d = (m + 1) * d := by ring
        have hleft :=
          (hrec.mul (h0 (Fin.last m).castSucc)).mono Set.Subset.rfl Set.Subset.rfl hd.le
        have hright : SosProof I E ((m + 1) * d) (1 - x (Fin.last m).castSucc) :=
          (h1 (Fin.last m).castSucc).mono Set.Subset.rfl Set.Subset.rfl (by nlinarith)
        exact hleft.add hright
    have hz0 : SosProof I E d z := h0 (Fin.last k)
    have hz1 : SosProof I E d (1 - z) := h1 (Fin.last k)
    have htwo : SosLe I E (2 * (k + 1) * d) (y * z - (y * z) ^ 2)
        ((y - y ^ 2) + (z - z ^ 2)) := by
      have hid : ((y - y ^ 2) + (z - z ^ 2)) - (y * z - (y * z) ^ 2) =
          (1 - y) * z * (1 - z) + (1 - z) * (1 + z) * y * (1 - y) := by ring
      rw [SosLe, hid]
      have hterm1 : SosProof I E (k * d + d + d) ((1 - y) * z * (1 - z)) :=
        (hy1.mul hz0).mul hz1
      have h1pz : SosProof I E d (1 + z) :=
        (SosProof.const_nonneg I E d zero_le_one).add hz0
      have hterm2 : SosProof I E (d + d + k * d + k * d)
          ((1 - z) * (1 + z) * y * (1 - y)) :=
        ((hz1.mul h1pz).mul hy0).mul hy1
      refine (hterm1.mono Set.Subset.rfl Set.Subset.rfl ?_).add
        (hterm2.mono Set.Subset.rfl Set.Subset.rfl ?_) <;> nlinarith
    have hrec := ih (fun i ↦ x i.castSucc) (fun i ↦ h0 i.castSucc) (fun i ↦ h1 i.castSucc)
    have hrec' : SosLe I E (2 * (k + 1) * d) (y - y ^ 2)
        (∑ i : Fin k, (x i.castSucc - x i.castSucc ^ 2)) :=
      hrec.mono Set.Subset.rfl Set.Subset.rfl (by nlinarith)
    exact htwo.trans (hrec'.add (SosLe.refl I E (2 * (k + 1) * d) (z - z ^ 2)))

/-! ### Reweighing / Conditioning and Product Pseudoexpectations -/

/-- Reweighing / conditioning a pseudoexpectation: given a degree-`D` pseudoexpectation `P` and
a polynomial `s` with a degree-`d` SoS proof of `s ≥ 0` (`d ≤ D`) and `P s > 0`, the functional
`p ↦ P(p * s) / P(s)` is a valid degree-`(D - d)` pseudoexpectation. -/
noncomputable def reweighPseudoExpectation {I E : Set (MvPolynomial σ ℝ)} {D d : ℕ}
    (P : PseudoExpectation I E D) {s : MvPolynomial σ ℝ} (hs : SosProof I E d s)
    (hd : d ≤ D) (hpos : 0 < P.toLinearMap s) :
    PseudoExpectation I E (D - d) where
  toLinearMap :=
    { toFun := fun f ↦ P.toLinearMap (f * s) / P.toLinearMap s
      map_add' := fun f g ↦ by rw [add_mul, map_add, add_div]
      map_smul' := fun r f ↦ by
        simp only [smul_mul_assoc, map_smul, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
  map_one := by simp [div_self hpos.ne']
  map_sq_mul_prod_nonneg := fun S q hS hq ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    refine div_nonneg ?_ hpos.le
    have hq_sos : SosProof I E (2 * q.totalDegree + ∑ f ∈ S, f.totalDegree)
        (q ^ 2 * ∏ f ∈ S, f) :=
      ⟨⟨[], [⟨S, 1, q⟩], by simp [Summand.toPoly_def], by simp, by simp,
        by simpa using hS, by simp, by simp [Summand.degree_def]⟩⟩
    exact (hq_sos.mul hs).eval_nonneg_of_pseudoExpectation (by omega) P
  map_mul_eq_zero := fun g hg q hq ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hs_deg : s.totalDegree ≤ d := by
      obtain ⟨c⟩ := hs
      have hc := c.eq
      rw [← hc]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact totalDegree_listSum_le fun p hp ↦ by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
          exact c.totalDegree_eqTerm_le r hr
      · exact totalDegree_listSum_le fun p hp ↦ by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
          exact (Summand.totalDegree_toPoly_le t).trans (c.degree_le t ht)
    have hmul : q * g * s = (q * s) * g := by ring
    rw [hmul, P.map_mul_eq_zero g hg (q * s) ?_, zero_div]
    calc (q * s * g).totalDegree
        = ((q * g) * s).totalDegree := by ring_nf
      _ ≤ (q * g).totalDegree + s.totalDegree := totalDegree_mul _ _
      _ ≤ D := by omega

/-- Evaluation formula for a reweighed pseudoexpectation. -/
@[simp]
theorem reweighPseudoExpectation_apply {I E : Set (MvPolynomial σ ℝ)} {D d : ℕ}
    (P : PseudoExpectation I E D) {s : MvPolynomial σ ℝ} (hs : SosProof I E d s)
    (hd : d ≤ D) (hpos : 0 < P.toLinearMap s) (f : MvPolynomial σ ℝ) :
    (reweighPseudoExpectation P hs hd hpos).toLinearMap f =
      P.toLinearMap (f * s) / P.toLinearMap s := by
  rw [reweighPseudoExpectation]
  rfl

/-- Lift an inequality/equality axiom set on `σ₁` and `σ₂` to `σ₁ ⊕ σ₂`. -/
@[expose] noncomputable def liftAxiomsSum {σ₁ σ₂ : Type*} (S₁ : Set (MvPolynomial σ₁ ℝ))
    (S₂ : Set (MvPolynomial σ₂ ℝ)) : Set (MvPolynomial (σ₁ ⊕ σ₂) ℝ) :=
  (rename Sum.inl '' S₁) ∪ (rename Sum.inr '' S₂)

/-- Linear map evaluating `X^α (X')^β ↦ L₁(X^α) * L₂(X'^β)`. -/
private noncomputable def prodLinearMap {σ₁ σ₂ : Type*}
    (L₁ : MvPolynomial σ₁ ℝ →ₗ[ℝ] ℝ) (L₂ : MvPolynomial σ₂ ℝ →ₗ[ℝ] ℝ) :
    MvPolynomial (σ₁ ⊕ σ₂) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ m ∈ p.support, MvPolynomial.lcoeff ℝ m p *
    (L₁ (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) 1) *
      L₂ (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1))
  map_add' p q := by
    classical
    let w : ((σ₁ ⊕ σ₂) →₀ ℕ) → ℝ := fun m ↦
      L₁ (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) 1) *
        L₂ (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1)
    have hp : ∑ m ∈ p.support, MvPolynomial.lcoeff ℝ m p * w m =
        ∑ m ∈ p.support ∪ q.support, MvPolynomial.lcoeff ℝ m p * w m :=
      Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ by
        rw [MvPolynomial.lcoeff_apply, MvPolynomial.notMem_support_iff.1 hm, zero_mul]
    have hq : ∑ m ∈ q.support, MvPolynomial.lcoeff ℝ m q * w m =
        ∑ m ∈ p.support ∪ q.support, MvPolynomial.lcoeff ℝ m q * w m :=
      Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ by
        rw [MvPolynomial.lcoeff_apply, MvPolynomial.notMem_support_iff.1 hm, zero_mul]
    have hpq : ∑ m ∈ (p + q).support, MvPolynomial.lcoeff ℝ m (p + q) * w m =
        ∑ m ∈ p.support ∪ q.support, MvPolynomial.lcoeff ℝ m (p + q) * w m :=
      Finset.sum_subset MvPolynomial.support_add fun m _ hm ↦ by
        rw [MvPolynomial.lcoeff_apply, MvPolynomial.notMem_support_iff.1 hm, zero_mul]
    dsimp only [w] at hp hq hpq
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_add, add_mul]
  map_smul' r p := by
    classical
    let w : ((σ₁ ⊕ σ₂) →₀ ℕ) → ℝ := fun m ↦
      L₁ (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) 1) *
        L₂ (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1)
    have hsub : (r • p).support ⊆ p.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0
      exact hm (by simp [h0])
    have hrp : ∑ m ∈ (r • p).support, MvPolynomial.lcoeff ℝ m (r • p) * w m =
        ∑ m ∈ p.support, MvPolynomial.lcoeff ℝ m (r • p) * w m :=
      Finset.sum_subset hsub fun m _ hm ↦ by
        rw [MvPolynomial.lcoeff_apply, MvPolynomial.notMem_support_iff.1 hm, zero_mul]
    dsimp only [w] at hrp
    rw [hrp, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_assoc]

private lemma prodLinearMap_monomial {σ₁ σ₂ : Type*}
    (L₁ : MvPolynomial σ₁ ℝ →ₗ[ℝ] ℝ) (L₂ : MvPolynomial σ₂ ℝ →ₗ[ℝ] ℝ)
    (m : (σ₁ ⊕ σ₂) →₀ ℕ) (c : ℝ) :
    prodLinearMap L₁ L₂ (monomial m c) =
      c * (L₁ (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) 1) *
        L₂ (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1)) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [prodLinearMap]
  · rw [prodLinearMap]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.support_monomial, hc, ↓reduceIte,
      Finset.sum_singleton, MvPolynomial.lcoeff_apply]
    rw [MvPolynomial.coeff_monomial]
    simp only [↓reduceIte]

private lemma prodLinearMap_rename_mul {σ₁ σ₂ : Type*}
    (L₁ : MvPolynomial σ₁ ℝ →ₗ[ℝ] ℝ) (L₂ : MvPolynomial σ₂ ℝ →ₗ[ℝ] ℝ)
    (p : MvPolynomial σ₁ ℝ) (q : MvPolynomial σ₂ ℝ) :
    prodLinearMap L₁ L₂ (rename Sum.inl p * rename Sum.inr q) = L₁ p * L₂ q := by
  induction p using MvPolynomial.induction_on' with
  | monomial m₁ c₁ =>
    induction q using MvPolynomial.induction_on' with
    | monomial m₂ c₂ =>
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, prodLinearMap_monomial]
      have h1 : (Finsupp.mapDomain Sum.inl m₁ + Finsupp.mapDomain Sum.inr m₂).comapDomain
          Sum.inl Sum.inl_injective.injOn = m₁ := by
        ext i
        rw [Finsupp.comapDomain_apply, Finsupp.add_apply,
          Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
      have h2 : (Finsupp.mapDomain Sum.inl m₁ + Finsupp.mapDomain Sum.inr m₂).comapDomain
          Sum.inr Sum.inr_injective.injOn = m₂ := by
        ext j
        rw [Finsupp.comapDomain_apply, Finsupp.add_apply,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp),
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]
      rw [h1, h2]
      have hc1 : monomial m₁ c₁ = c₁ • monomial m₁ (1 : ℝ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      have hc2 : monomial m₂ c₂ = c₂ • monomial m₂ (1 : ℝ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hc1, hc2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    | add q₁ q₂ ih₁ ih₂ => rw [map_add, mul_add, map_add, map_add, mul_add, ih₁, ih₂]
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, add_mul, map_add, map_add, add_mul, ih₁, ih₂]

private lemma totalDegree_comap_add {σ₁ σ₂ : Type*} (m : (σ₁ ⊕ σ₂) →₀ ℕ) :
    (m.comapDomain Sum.inl Sum.inl_injective.injOn).sum (fun _ k ↦ k) +
      (m.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun _ k ↦ k) =
      m.sum (fun _ k ↦ k) := by
  classical
  have hdisj : Disjoint (m.support.filter fun x ↦ x.isLeft)
      (m.support.filter fun x ↦ x.isRight) := by
    rw [Finset.disjoint_filter]
    intro x _ hL hR; cases x <;> simp at hL hR
  have hunion : m.support.filter (fun x ↦ x.isLeft) ∪ m.support.filter (fun x ↦ x.isRight) =
      m.support := by
    ext x; cases x <;> simp
  conv_rhs => rw [Finsupp.sum, ← hunion, Finset.sum_union hdisj]
  congr 1
  · rw [Finsupp.sum]
    refine Finset.sum_bij (fun i _ ↦ Sum.inl i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq, Sum.isLeft_inl, and_true]
      simpa only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply, ne_eq] using hi
    · intro _ _ _ _ h; exact Sum.inl.inj h
    · intro x hx
      cases x with
      | inl i => exact ⟨i, by simp_all, rfl⟩
      | inr j => simp at hx
    · intro i _; simp [Finsupp.comapDomain_apply]
  · rw [Finsupp.sum]
    refine Finset.sum_bij (fun j _ ↦ Sum.inr j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq, Sum.isRight_inr, and_true]
      simpa only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply, ne_eq] using hj
    · intro _ _ _ _ h; exact Sum.inr.inj h
    · intro x hx
      cases x with
      | inl i => simp at hx
      | inr j => exact ⟨j, by simp_all, rfl⟩
    · intro j _; simp [Finsupp.comapDomain_apply]

/-- Renaming variables along an injection preserves `totalDegree`. -/
theorem totalDegree_rename_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (p : MvPolynomial α ℝ) : (rename f p).totalDegree = p.totalDegree := by
  refine le_antisymm (totalDegree_rename_le f p) ?_
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have hmem : Finsupp.mapDomain f m ∈ (rename f p).support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rwa [MvPolynomial.coeff_rename_mapDomain f hf]
  have hsum : (Finsupp.mapDomain f m).sum (fun _ k ↦ k) = m.sum (fun _ k ↦ k) := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  rw [← hsum]
  exact le_totalDegree hmem

private lemma monomial_eq_rename_mul_rename {σ₁ σ₂ : Type*} (m : (σ₁ ⊕ σ₂) →₀ ℕ) (c : ℝ) :
    monomial m c = C c *
      rename Sum.inl (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) 1) *
      rename Sum.inr (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1) := by
  rw [rename_monomial, rename_monomial, mul_assoc, monomial_mul_monomial, C_mul_monomial, mul_one,
    mul_one]
  refine congrArg (fun a ↦ monomial a c) ?_
  ext x
  cases x with
  | inl i =>
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero, Finsupp.comapDomain_apply]
  | inr j =>
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add, Finsupp.comapDomain_apply]

private lemma real_hermitian_spectral_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x y : ι) :
    M x y = ∑ k : ι, hM.eigenvalues k *
      ((hM.eigenvectorUnitary : Matrix ι ι ℝ) x k *
        (hM.eigenvectorUnitary : Matrix ι ι ℝ) y k) := by
  have h := congrFun (congrFun hM.spectral_theorem x) y
  rw [Unitary.conjStarAlgAut_apply] at h
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.star_apply, star_trivial, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Spectral nonnegativity of the Kronecker bilinear form of two real PSD matrices. -/
private lemma psd_kronecker_bilinear_nonneg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (c : ι₁ → ι₂ → ℝ) :
    0 ≤ ∑ α : ι₁, ∑ α' : ι₁, ∑ β : ι₂, ∑ β' : ι₂, c α β * c α' β' * A α α' * B β β' := by
  classical
  let uA : ι₁ → ι₁ → ℝ := fun α i ↦ (hA.1.eigenvectorUnitary : Matrix ι₁ ι₁ ℝ) α i
  let uB : ι₂ → ι₂ → ℝ := fun β j ↦ (hB.1.eigenvectorUnitary : Matrix ι₂ ι₂ ℝ) β j
  have hRHS : ∀ i : ι₁, ∀ j : ι₂,
      hA.1.eigenvalues i * hB.1.eigenvalues j *
        (∑ α : ι₁, ∑ β : ι₂, c α β * uA α i * uB β j) ^ 2 =
      ∑ α : ι₁, ∑ α' : ι₁, ∑ β : ι₂, ∑ β' : ι₂,
        c α β * c α' β' * (hA.1.eigenvalues i * (uA α i * uA α' i)) *
          (hB.1.eigenvalues j * (uB β j * uB β' j)) := by
    intro i j
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' _ ↦ by ring
  have hLHS :
      ∑ α : ι₁, ∑ α' : ι₁, ∑ β : ι₂, ∑ β' : ι₂, c α β * c α' β' * A α α' * B β β' =
      ∑ α : ι₁, ∑ α' : ι₁, ∑ β : ι₂, ∑ β' : ι₂, ∑ i : ι₁, ∑ j : ι₂,
        c α β * c α' β' * (hA.1.eigenvalues i * (uA α i * uA α' i)) *
          (hB.1.eigenvalues j * (uB β j * uB β' j)) := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun α' _ ↦
      Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
    rw [real_hermitian_spectral_entry hA.1 α α', real_hermitian_spectral_entry hB.1 β β']
    rw [Finset.mul_sum (s := Finset.univ) (a := c α β * c α' β'), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.mul_sum _ _ _
  have hswap :
      ∑ α : ι₁, ∑ α' : ι₁, ∑ β : ι₂, ∑ β' : ι₂, ∑ i : ι₁, ∑ j : ι₂,
        c α β * c α' β' * (hA.1.eigenvalues i * (uA α i * uA α' i)) *
          (hB.1.eigenvalues j * (uB β j * uB β' j)) =
      ∑ i : ι₁, ∑ j : ι₂, ∑ α : ι₁, ∑ α' : ι₁, ∑ β : ι₂, ∑ β' : ι₂,
        c α β * c α' β' * (hA.1.eigenvalues i * (uA α i * uA α' i)) *
          (hB.1.eigenvalues j * (uB β j * uB β' j)) := by
    let F : ι₁ → ι₁ → ι₂ → ι₂ → ι₁ → ι₂ → ℝ := fun α α' β β' i j ↦
      c α β * c α' β' * (hA.1.eigenvalues i * (uA α i * uA α' i)) *
        (hB.1.eigenvalues j * (uB β j * uB β' j))
    change ∑ α, ∑ α', ∑ β, ∑ β', ∑ i, ∑ j, F α α' β β' i j =
      ∑ i, ∑ j, ∑ α, ∑ α', ∑ β, ∑ β', F α α' β β' i j
    symm
    have h1 : ∀ i, ∑ j, ∑ α, ∑ α', ∑ β, ∑ β', F α α' β β' i j =
        ∑ α, ∑ j, ∑ α', ∑ β, ∑ β', F α α' β β' i j := fun i ↦ Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h2 : ∀ i, ∑ j, ∑ α', ∑ β, ∑ β', F α α' β β' i j =
        ∑ α', ∑ j, ∑ β, ∑ β', F α α' β β' i j := fun i ↦ Finset.sum_comm
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    have h3 : ∀ i, ∑ j, ∑ β, ∑ β', F α α' β β' i j =
        ∑ β, ∑ j, ∑ β', F α α' β β' i j := fun i ↦ Finset.sum_comm
    simp_rw [h3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have h4 : ∀ i, ∑ j, ∑ β', F α α' β β' i j =
        ∑ β', ∑ j, F α α' β β' i j := fun i ↦ Finset.sum_comm
    simp_rw [h4]
    exact Finset.sum_comm
  have heigA : ∀ i, 0 ≤ hA.1.eigenvalues i := fun i ↦ by
    rw [hA.1.eigenvalues_eq i, RCLike.re_to_real]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.1 hA).2 ⇑(hA.1.eigenvectorBasis i)
  have heigB : ∀ j, 0 ≤ hB.1.eigenvalues j := fun j ↦ by
    rw [hB.1.eigenvalues_eq j, RCLike.re_to_real]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.1 hB).2 ⇑(hB.1.eigenvectorBasis j)
  rw [hLHS, hswap]
  simp_rw [← hRHS]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (heigA i) (heigB j)) (sq_nonneg _)

/-- The product pseudoexpectation `P₁ × P₂` of two valid degree-`D` pseudoexpectations is a
valid degree-`D` pseudoexpectation on `σ₁ ⊕ σ₂` satisfying all lifted axioms from both
factors. -/
noncomputable def prodPseudoExpectation {σ₁ σ₂ : Type*}
    {I₁ E₁ : Set (MvPolynomial σ₁ ℝ)} {I₂ E₂ : Set (MvPolynomial σ₂ ℝ)} {D : ℕ}
    (P₁ : PseudoExpectation I₁ E₁ D) (P₂ : PseudoExpectation I₂ E₂ D) :
    PseudoExpectation (liftAxiomsSum I₁ I₂) (liftAxiomsSum E₁ E₂) D where
  toLinearMap := prodLinearMap P₁.toLinearMap P₂.toLinearMap
  map_one := by
    have h := prodLinearMap_rename_mul P₁.toLinearMap P₂.toLinearMap 1 1
    simpa [P₁.map_one, P₂.map_one] using h
  map_sq_mul_prod_nonneg := fun S s hS hdeg ↦ by
    classical
    let S₁ : Finset (MvPolynomial σ₁ ℝ) :=
      S.attach.biUnion fun ⟨f, _⟩ ↦
        if h : ∃ g ∈ I₁, rename Sum.inl g = f then {h.choose} else ∅
    let S₂ : Finset (MvPolynomial σ₂ ℝ) :=
      S.attach.biUnion fun ⟨f, _⟩ ↦
        if _ : ∃ g ∈ I₁, rename Sum.inl g = f then ∅
        else if h' : ∃ g ∈ I₂, rename Sum.inr g = f then {h'.choose} else ∅
    have hS₁ : (S₁ : Set (MvPolynomial σ₁ ℝ)) ⊆ I₁ := by
      intro g hg
      simp only [S₁, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists] at hg
      obtain ⟨f, _, hf⟩ := hg
      split_ifs at hf with h
      · rw [Finset.mem_singleton.1 hf]; exact h.choose_spec.1
      · simp at hf
    have hS₂ : (S₂ : Set (MvPolynomial σ₂ ℝ)) ⊆ I₂ := by
      intro g hg
      simp only [S₂, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists] at hg
      obtain ⟨f, _, hf⟩ := hg
      split_ifs at hf with h h'
      · simp at hf
      · rw [Finset.mem_singleton.1 hf]; exact h'.choose_spec.1
      · simp at hf
    let T₂ := S.filter fun f ↦ ¬ ∃ g ∈ I₁, rename Sum.inl g = f
    have hT₂ : ∀ f ∈ T₂, ∃ g ∈ I₂, rename Sum.inr g = f := by
      intro f hf
      obtain ⟨hfS, hnot⟩ := Finset.mem_filter.1 hf
      rcases hS hfS with h1 | h2
      · exact absurd h1 hnot
      · exact h2
    have hprod_S : ∏ f ∈ S, f =
        rename Sum.inl (∏ g ∈ S₁, g) * rename Sum.inr (∏ g ∈ S₂, g) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun f ↦ ∃ g ∈ I₁, rename Sum.inl g = f)]
      rw [map_prod, map_prod]
      congr 1
      · refine Finset.prod_bij (fun f hf ↦ (Finset.mem_filter.1 hf).2.choose) ?_ ?_ ?_ ?_
        · intro f hf
          simp only [S₁, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
          refine ⟨f, (Finset.mem_filter.1 hf).1, ?_⟩
          simp only [(Finset.mem_filter.1 hf).2, ↓reduceDIte, Finset.mem_singleton]
        · intro f₁ hf₁ f₂ hf₂ heq
          have h1 := (Finset.mem_filter.1 hf₁).2.choose_spec.2
          have h2 := (Finset.mem_filter.1 hf₂).2.choose_spec.2
          rw [← h1, ← h2, heq]
        · intro g hg
          simp only [S₁, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hg
          obtain ⟨f, hf, hfg⟩ := hg
          split_ifs at hfg with h
          · exact ⟨f, Finset.mem_filter.2 ⟨hf, h⟩, (Finset.mem_singleton.1 hfg).symm⟩
          · simp at hfg
        · intro f hf; exact (Finset.mem_filter.1 hf).2.choose_spec.2.symm
      · refine Finset.prod_bij (fun f hf ↦ (hT₂ f hf).choose) ?_ ?_ ?_ ?_
        · intro f hf
          simp only [S₂, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
          refine ⟨f, (Finset.mem_filter.1 hf).1, ?_⟩
          simp only [(Finset.mem_filter.1 hf).2, hT₂ f hf, ↓reduceDIte, Finset.mem_singleton]
        · intro f₁ hf₁ f₂ hf₂ heq
          have h1 := (hT₂ f₁ hf₁).choose_spec.2
          have h2 := (hT₂ f₂ hf₂).choose_spec.2
          rw [← h1, ← h2, heq]
        · intro g hg
          simp only [S₂, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hg
          obtain ⟨f, hf, hfg⟩ := hg
          split_ifs at hfg with h h'
          · simp at hfg
          · exact ⟨f, Finset.mem_filter.2 ⟨hf, h⟩, (Finset.mem_singleton.1 hfg).symm⟩
          · simp at hfg
        · intro f hf; exact (hT₂ f hf).choose_spec.2.symm
    have hdeg_split : ∑ g ∈ S₁, g.totalDegree + ∑ g ∈ S₂, g.totalDegree =
        ∑ f ∈ S, f.totalDegree := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun f ↦ ∃ g ∈ I₁, rename Sum.inl g = f)]
      congr 1
      · refine (Finset.sum_bij (fun f hf ↦ (Finset.mem_filter.1 hf).2.choose) ?_ ?_ ?_ ?_).symm
        · intro f hf
          simp only [S₁, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
          refine ⟨f, (Finset.mem_filter.1 hf).1, ?_⟩
          simp only [(Finset.mem_filter.1 hf).2, ↓reduceDIte, Finset.mem_singleton]
        · intro f₁ hf₁ f₂ hf₂ heq
          have h1 := (Finset.mem_filter.1 hf₁).2.choose_spec.2
          have h2 := (Finset.mem_filter.1 hf₂).2.choose_spec.2
          rw [← h1, ← h2, heq]
        · intro g hg
          simp only [S₁, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hg
          obtain ⟨f, hf, hfg⟩ := hg
          split_ifs at hfg with h
          · exact ⟨f, Finset.mem_filter.2 ⟨hf, h⟩, (Finset.mem_singleton.1 hfg).symm⟩
          · simp at hfg
        · intro f hf
          conv_lhs => rw [← (Finset.mem_filter.1 hf).2.choose_spec.2]
          exact totalDegree_rename_inj Sum.inl_injective _
      · refine (Finset.sum_bij (fun f hf ↦ (hT₂ f hf).choose) ?_ ?_ ?_ ?_).symm
        · intro f hf
          simp only [S₂, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
          refine ⟨f, (Finset.mem_filter.1 hf).1, ?_⟩
          simp only [(Finset.mem_filter.1 hf).2, hT₂ f hf, ↓reduceDIte, Finset.mem_singleton]
        · intro f₁ hf₁ f₂ hf₂ heq
          have h1 := (hT₂ f₁ hf₁).choose_spec.2
          have h2 := (hT₂ f₂ hf₂).choose_spec.2
          rw [← h1, ← h2, heq]
        · intro g hg
          simp only [S₂, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hg
          obtain ⟨f, hf, hfg⟩ := hg
          split_ifs at hfg with h h'
          · simp at hfg
          · exact ⟨f, Finset.mem_filter.2 ⟨hf, h⟩, (Finset.mem_singleton.1 hfg).symm⟩
          · simp at hfg
        · intro f hf
          conv_lhs => rw [← (hT₂ f hf).choose_spec.2]
          exact totalDegree_rename_inj Sum.inr_injective _
    let M₁ : Finset (σ₁ →₀ ℕ) :=
      s.support.image fun m ↦ m.comapDomain Sum.inl Sum.inl_injective.injOn
    let M₂ : Finset (σ₂ →₀ ℕ) :=
      s.support.image fun m ↦ m.comapDomain Sum.inr Sum.inr_injective.injOn
    let g₁ : MvPolynomial σ₁ ℝ := ∏ g ∈ S₁, g
    let g₂ : MvPolynomial σ₂ ℝ := ∏ g ∈ S₂, g
    let A : Matrix M₁ M₁ ℝ := fun α α' ↦
      P₁.toLinearMap (monomial (α.1 + α'.1) 1 * g₁)
    let B : Matrix M₂ M₂ ℝ := fun β β' ↦
      P₂.toLinearMap (monomial (β.1 + β'.1) 1 * g₂)
    have hA_herm : A.IsHermitian := by
      ext α α'; change A α' α = A α α'; simp [A, add_comm]
    have hB_herm : B.IsHermitian := by
      ext β β'; change B β' β = B β β'; simp [B, add_comm]
    have hA_psd : A.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hA_herm, fun v ↦ ?_⟩
      let p₁ : MvPolynomial σ₁ ℝ := ∑ α : M₁, C (v α) * monomial α.1 1
      have hp₁_deg : p₁.totalDegree ≤ s.totalDegree := by
        refine totalDegree_finsetSum_le fun α _ ↦ ?_
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        obtain ⟨m, hm, hmα⟩ := Finset.mem_image.1 α.2
        calc (monomial α.1 (1 : ℝ)).totalDegree
            ≤ α.1.sum (fun _ k ↦ k) := totalDegree_monomial_le α.1 1
          _ ≤ m.sum (fun _ k ↦ k) := by rw [← hmα, ← totalDegree_comap_add m]; omega
          _ ≤ s.totalDegree := le_totalDegree hm
      have hp₁_sq : p₁ ^ 2 * g₁ = ∑ α : M₁, ∑ α' : M₁,
          (v α * v α') • (monomial (α.1 + α'.1) 1 * g₁) := by
        rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α' _ ↦ ?_
        rw [smul_eq_C_mul, map_mul]
        have : monomial α.1 (1 : ℝ) * monomial α'.1 1 = monomial (α.1 + α'.1) 1 := by
          rw [monomial_mul_monomial, mul_one]
        calc C (v α) * monomial α.1 1 * (C (v α') * monomial α'.1 1) * g₁
            = C (v α) * C (v α') * (monomial α.1 1 * monomial α'.1 1) * g₁ := by ring
          _ = C (v α) * C (v α') * (monomial (α.1 + α'.1) 1 * g₁) := by rw [this]; ring
      have hquad : star v ⬝ᵥ (A *ᵥ v) = P₁.toLinearMap (p₁ ^ 2 * g₁) := by
        rw [hp₁_sq]
        simp only [map_sum, map_smul, smul_eq_mul, dotProduct, Matrix.mulVec, star_trivial,
          Finset.mul_sum, A]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun α' _ ↦ by ring
      rw [hquad]
      exact P₁.map_sq_mul_prod_nonneg S₁ p₁ hS₁ (by omega)
    have hB_psd : B.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hB_herm, fun v ↦ ?_⟩
      let p₂ : MvPolynomial σ₂ ℝ := ∑ β : M₂, C (v β) * monomial β.1 1
      have hp₂_deg : p₂.totalDegree ≤ s.totalDegree := by
        refine totalDegree_finsetSum_le fun β _ ↦ ?_
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        obtain ⟨m, hm, hmβ⟩ := Finset.mem_image.1 β.2
        calc (monomial β.1 (1 : ℝ)).totalDegree
            ≤ β.1.sum (fun _ k ↦ k) := totalDegree_monomial_le β.1 1
          _ ≤ m.sum (fun _ k ↦ k) := by rw [← hmβ, ← totalDegree_comap_add m]; omega
          _ ≤ s.totalDegree := le_totalDegree hm
      have hp₂_sq : p₂ ^ 2 * g₂ = ∑ β : M₂, ∑ β' : M₂,
          (v β * v β') • (monomial (β.1 + β'.1) 1 * g₂) := by
        rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β' _ ↦ ?_
        rw [smul_eq_C_mul, map_mul]
        have : monomial β.1 (1 : ℝ) * monomial β'.1 1 = monomial (β.1 + β'.1) 1 := by
          rw [monomial_mul_monomial, mul_one]
        calc C (v β) * monomial β.1 1 * (C (v β') * monomial β'.1 1) * g₂
            = C (v β) * C (v β') * (monomial β.1 1 * monomial β'.1 1) * g₂ := by ring
          _ = C (v β) * C (v β') * (monomial (β.1 + β'.1) 1 * g₂) := by rw [this]; ring
      have hquad : star v ⬝ᵥ (B *ᵥ v) = P₂.toLinearMap (p₂ ^ 2 * g₂) := by
        rw [hp₂_sq]
        simp only [map_sum, map_smul, smul_eq_mul, dotProduct, Matrix.mulVec, star_trivial,
          Finset.mul_sum, B]
        refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun β' _ ↦ by ring
      rw [hquad]
      exact P₂.map_sq_mul_prod_nonneg S₂ p₂ hS₂ (by omega)
    let coeffMat : M₁ → M₂ → ℝ := fun α β ↦
      s.coeff (Finsupp.mapDomain Sum.inl α.1 + Finsupp.mapDomain Sum.inr β.1)
    have hs_eq : s = ∑ α : M₁, ∑ β : M₂, C (coeffMat α β) *
        rename Sum.inl (monomial α.1 1) * rename Sum.inr (monomial β.1 1) := by
      conv_lhs => rw [s.as_sum]
      have hpair : ∀ m ∈ s.support,
          monomial m (s.coeff m) =
            C (s.coeff m) *
              rename Sum.inl (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) 1) *
              rename Sum.inr (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1) :=
        fun m _ ↦ monomial_eq_rename_mul_rename m (s.coeff m)
      rw [Finset.sum_congr rfl hpair, ← Fintype.sum_prod_type']
      refine Finset.sum_bij_ne_zero
        (fun m hm _ ↦ (⟨m.comapDomain Sum.inl Sum.inl_injective.injOn,
          Finset.mem_image_of_mem _ hm⟩,
          ⟨m.comapDomain Sum.inr Sum.inr_injective.injOn, Finset.mem_image_of_mem _ hm⟩))
        ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro m₁ _ _ m₂ _ _ heq
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
        ext x
        cases x with
        | inl i => simpa [Finsupp.comapDomain_apply] using DFunLike.congr_fun heq.1 i
        | inr j => simpa [Finsupp.comapDomain_apply] using DFunLike.congr_fun heq.2 j
      · intro ⟨α, β⟩ _ hne
        have hcoeff_ne : coeffMat α β ≠ 0 := fun h0 ↦ hne (by simp [h0])
        have hc1 : (Finsupp.mapDomain Sum.inl α.1 + Finsupp.mapDomain Sum.inr β.1).comapDomain
            Sum.inl Sum.inl_injective.injOn = α.1 := by
          ext x
          rw [Finsupp.comapDomain_apply, Finsupp.add_apply,
            Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
            Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
        have hc2 : (Finsupp.mapDomain Sum.inl α.1 + Finsupp.mapDomain Sum.inr β.1).comapDomain
            Sum.inr Sum.inr_injective.injOn = β.1 := by
          ext x
          rw [Finsupp.comapDomain_apply, Finsupp.add_apply,
            Finsupp.mapDomain_of_notMem_range _ _ (by simp),
            Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]
        refine ⟨Finsupp.mapDomain Sum.inl α.1 + Finsupp.mapDomain Sum.inr β.1,
          Finsupp.mem_support_iff.2 hcoeff_ne, ?_, ?_⟩
        · intro h0
          apply hne
          rw [hc1, hc2] at h0
          exact h0
        · exact Prod.ext (Subtype.ext hc1) (Subtype.ext hc2)
      · intro m _ _
        have hm_eq : Finsupp.mapDomain Sum.inl (m.comapDomain Sum.inl Sum.inl_injective.injOn) +
            Finsupp.mapDomain Sum.inr (m.comapDomain Sum.inr Sum.inr_injective.injOn) = m := by
          ext x
          cases x with
          | inl i =>
            rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
              Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero, Finsupp.comapDomain_apply]
          | inr j =>
            rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
              Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add,
              Finsupp.comapDomain_apply]
        simp only [coeffMat, hm_eq]
    have hval : prodLinearMap P₁.toLinearMap P₂.toLinearMap (s ^ 2 * ∏ f ∈ S, f) =
        ∑ α : M₁, ∑ α' : M₁, ∑ β : M₂, ∑ β' : M₂,
          coeffMat α β * coeffMat α' β' * A α α' * B β β' := by
      have hexp : s ^ 2 * ∏ f ∈ S, f =
          ∑ α : M₁, ∑ α' : M₁, ∑ β : M₂, ∑ β' : M₂,
            (coeffMat α β * coeffMat α' β') •
              (rename Sum.inl (monomial (α.1 + α'.1) 1 * g₁) *
                rename Sum.inr (monomial (β.1 + β'.1) 1 * g₂)) := by
        rw [hprod_S, hs_eq, sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        have h1 : ∑ β : M₂,
            C (coeffMat α β) * rename Sum.inl (monomial α.1 1) * rename Sum.inr (monomial β.1 1) *
              (∑ α' : M₁, ∑ β' : M₂, C (coeffMat α' β') * rename Sum.inl (monomial α'.1 1) *
                rename Sum.inr (monomial β'.1 1)) * (rename Sum.inl g₁ * rename Sum.inr g₂) =
            ∑ β : M₂, ∑ α' : M₁, ∑ β' : M₂,
              (coeffMat α β * coeffMat α' β') •
                (rename Sum.inl (monomial (α.1 + α'.1) 1 * g₁) *
                  rename Sum.inr (monomial (β.1 + β'.1) 1 * g₂)) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α' _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β' _ ↦ ?_
          rw [smul_eq_C_mul, map_mul, map_mul, map_mul]
          have hm1 : monomial (α.1 + α'.1) (1 : ℝ) = monomial α.1 1 * monomial α'.1 1 := by
            rw [monomial_mul_monomial, mul_one]
          have hm2 : monomial (β.1 + β'.1) (1 : ℝ) = monomial β.1 1 * monomial β'.1 1 := by
            rw [monomial_mul_monomial, mul_one]
          rw [hm1, hm2, map_mul, map_mul]
          ring
        rw [h1, Finset.sum_comm]
      rw [hexp]
      simp only [map_sum, map_smul, smul_eq_mul, prodLinearMap_rename_mul]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun α' _ ↦
        Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun β' _ ↦ by
          dsimp only [A, B]; ring
    rw [hval]
    exact psd_kronecker_bilinear_nonneg hA_psd hB_psd coeffMat
  map_mul_eq_zero := fun g hg q hq ↦ by
    rcases hg with ⟨g₁, hg₁, rfl⟩ | ⟨g₂, hg₂, rfl⟩
    · rw [q.as_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [monomial_eq_rename_mul_rename m (q.coeff m)]
      have hmul : C (q.coeff m) *
            rename Sum.inl (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) 1) *
            rename Sum.inr (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1) *
            rename Sum.inl g₁ =
          q.coeff m •
            (rename Sum.inl (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) 1 * g₁) *
              rename Sum.inr (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1)) := by
        rw [smul_eq_C_mul, map_mul]; ring
      rw [hmul, map_smul, smul_eq_mul, prodLinearMap_rename_mul]
      have hdeg₁ : (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) (1 : ℝ) *
          g₁).totalDegree ≤ D := by
        by_cases hg0 : g₁ = 0
        · simp [hg0]
        · have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hm
          have hr0 : rename (Sum.inl : σ₁ → σ₁ ⊕ σ₂) g₁ ≠ 0 := fun h ↦
            hg0 (rename_injective (Sum.inl : σ₁ → σ₁ ⊕ σ₂) Sum.inl_injective (by simpa using h))
          refine (totalDegree_mul _ _).trans (le_trans ?_ hq)
          rw [totalDegree_mul_of_isDomain hq0 hr0,
            totalDegree_rename_inj Sum.inl_injective]
          refine Nat.add_le_add_right ?_ _
          calc (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) (1 : ℝ)).totalDegree
              ≤ (m.comapDomain Sum.inl Sum.inl_injective.injOn).sum (fun _ k ↦ k) :=
                totalDegree_monomial_le _ 1
            _ ≤ m.sum (fun _ k ↦ k) := by rw [← totalDegree_comap_add m]; omega
            _ ≤ q.totalDegree := le_totalDegree hm
      rw [P₁.map_mul_eq_zero g₁ hg₁ _ hdeg₁, zero_mul, mul_zero]
    · rw [q.as_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [monomial_eq_rename_mul_rename m (q.coeff m)]
      have hmul : C (q.coeff m) *
            rename Sum.inl (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) 1) *
            rename Sum.inr (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1) *
            rename Sum.inr g₂ =
          q.coeff m •
            (rename Sum.inl (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) 1) *
              rename Sum.inr
                (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1 * g₂)) := by
        rw [smul_eq_C_mul, map_mul]; ring
      rw [hmul, map_smul, smul_eq_mul, prodLinearMap_rename_mul]
      have hdeg₂ : (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) (1 : ℝ) *
          g₂).totalDegree ≤ D := by
        by_cases hg0 : g₂ = 0
        · simp [hg0]
        · have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hm
          have hr0 : rename (Sum.inr : σ₂ → σ₁ ⊕ σ₂) g₂ ≠ 0 := fun h ↦
            hg0 (rename_injective (Sum.inr : σ₂ → σ₁ ⊕ σ₂) Sum.inr_injective (by simpa using h))
          refine (totalDegree_mul _ _).trans (le_trans ?_ hq)
          rw [totalDegree_mul_of_isDomain hq0 hr0,
            totalDegree_rename_inj Sum.inr_injective]
          refine Nat.add_le_add_right ?_ _
          calc (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) (1 : ℝ)).totalDegree
              ≤ (m.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun _ k ↦ k) :=
                totalDegree_monomial_le _ 1
            _ ≤ m.sum (fun _ k ↦ k) := by rw [← totalDegree_comap_add m]; omega
            _ ≤ q.totalDegree := le_totalDegree hm
      rw [P₂.map_mul_eq_zero g₂ hg₂ _ hdeg₂, mul_zero, mul_zero]

/-- Product pseudoexpectation factorizes on polynomials in disjoint variable blocks. -/
@[simp]
theorem prodPseudoExpectation_rename_mul {σ₁ σ₂ : Type*}
    {I₁ E₁ : Set (MvPolynomial σ₁ ℝ)} {I₂ E₂ : Set (MvPolynomial σ₂ ℝ)} {D : ℕ}
    (P₁ : PseudoExpectation I₁ E₁ D) (P₂ : PseudoExpectation I₂ E₂ D)
    (p : MvPolynomial σ₁ ℝ) (q : MvPolynomial σ₂ ℝ) :
    (prodPseudoExpectation P₁ P₂).toLinearMap (rename Sum.inl p * rename Sum.inr q) =
      P₁.toLinearMap p * P₂.toLinearMap q := by
  rw [prodPseudoExpectation]
  exact prodLinearMap_rename_mul P₁.toLinearMap P₂.toLinearMap p q

end SosCalculus

end CslibFrontier.SumOfSquares

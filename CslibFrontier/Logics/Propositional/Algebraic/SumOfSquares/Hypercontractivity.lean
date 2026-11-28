/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Positivstellensatz
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Degree-4 Sum-of-Squares Hypercontractivity on the Boolean Hypercube

This module extends the Positivstellensatz refutation infrastructure
(`Cslib.Logic.PL.SOS.Psatz`) with positive degree-`d` Sum-of-Squares certificates `I, E ⊢_d h ≥ 0`
and proves the degree-4 Sum-of-Squares Bonami–Beckner hypercontractive inequality over `{0, 1}ⁿ`:

* For formal Boolean polynomials `g, h` with degree-`≤ 1` polynomial Fourier coefficients,
  `⊢_4 E[G²] E[H²] - E[(T_{1/√3} G)² (T_{1/√3} H)²] ≥ 0` (`sos_hypercontractivity_two_func`).
* For any degree-`≤ d` formal Boolean polynomial `ℓ(x) = ∑_{|S| ≤ d} c(S) χ_S(x)` whose
  coefficients `c(S)` have degree at most `1`, `⊢_4 9ᵈ (E[ℓ²])² - E[ℓ⁴] ≥ 0`
  (`sos_hypercontractivity_deg4`).

The proof proceeds by induction on the cube dimension `n`, factoring out the first coordinate and
splitting the cross terms into explicit weighted squares of degree-`≤ 2` polynomials.

## Main definitions

* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SosProof`,
  `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SosProves`: degree-`d`
  Sum-of-Squares certificates and provability built on `Cslib.Logic.PL.SOS.Psatz.Summand`.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.walshBit`,
  `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.formalBoolEval`,
  `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.formalExpect`,
  `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.formalNoiseCoeff`: formal Boolean
  Fourier expansion and noise operator in `MvPolynomial σ ℝ`.

## Main results

* `sosProves_neg_one_iff_refutableInDegree`: equivalence between `SosProves I E d (-1)` and
  `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree`.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.formalExpect_sq_eq_sum_sq`:
  formal Parseval identity `E_x [F(x)²] = ∑_S c(S)²`.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.sos_hypercontractivity_two_func`:
  two-function degree-4 Sum-of-Squares hypercontractivity.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.sos_hypercontractivity_deg4`:
  degree-4 Sum-of-Squares `(2, 4)`-hypercontractivity `⊢_4 9ᵈ (E[ℓ²])² - E[ℓ⁴] ≥ 0`.
-/

public section

open MvPolynomial Finset
open scoped BigOperators
open Cslib.Logic.PL.SOS

namespace CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares

private theorem disjoint_sdiff_sdiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    Disjoint (s \ t) (t \ s) :=
  Finset.disjoint_iff_ne.2 fun _ ha _ hb h ↦
    (Finset.mem_sdiff.1 ha).2 (h ▸ (Finset.mem_sdiff.1 hb).1)

/-- A degree-`d` Sum-of-Squares proof certificate for `h ≥ 0` from inequality constraints `I`
and equality constraints `E`, built on `Cslib.Logic.PL.SOS.Psatz.Summand`. -/
structure SosProof {σ : Type*} (I E : Set (MvPolynomial σ ℝ)) (d : ℕ)
    (h : MvPolynomial σ ℝ) where
  /-- Equality multiplier terms `(q, g)` standing for `q * g`. -/
  eqTerms : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ)
  /-- Weighted square-times-product summands `c · s² · ∏_{f ∈ S} f`. -/
  summands : List (Psatz.Summand σ ℝ)
  /-- The polynomial identity `∑ q * g + ∑ c · s² · ∏ f = h`. -/
  eq : (eqTerms.map fun p ↦ p.1 * p.2).sum + (summands.map Psatz.Summand.toPoly).sum = h
  /-- Every equality term uses a constraint from `E`. -/
  eqTerm_mem : ∀ p ∈ eqTerms, p.2 ∈ E
  /-- Every equality term has total degree at most `d`. -/
  totalDegree_eqTerm_le : ∀ p ∈ eqTerms, (p.1 * p.2).totalDegree ≤ d
  /-- Every summand multiplies constraints from `I`. -/
  factors_subset : ∀ t ∈ summands, ↑t.factors ⊆ I
  /-- Every summand weight is nonnegative. -/
  weight_nonneg : ∀ t ∈ summands, 0 ≤ t.weight
  /-- Every summand has formal degree at most `d`. -/
  degree_le : ∀ t ∈ summands, t.degree ≤ d

/-- `SosProves I E d h` holds when `h ≥ 0` has a degree-`d` Sum-of-Squares proof from `I, E`. -/
def SosProves {σ : Type*} (I E : Set (MvPolynomial σ ℝ)) (d : ℕ)
    (h : MvPolynomial σ ℝ) : Prop :=
  Nonempty (SosProof I E d h)

/-- Degree-`d` SoS refutation (`SosProves I E d (-1)`) coincides with
`Cslib.Logic.PL.SOS.Psatz.RefutableInDegree I E d`. -/
theorem sosProves_neg_one_iff_refutableInDegree {σ : Type*}
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} :
    SosProves I E d (-1) ↔ Psatz.RefutableInDegree I E d := by
  rw [Psatz.refutableInDegree_iff]
  constructor
  · rintro ⟨r⟩
    exact ⟨⟨r.eqTerms, r.summands, r.eq, r.eqTerm_mem, r.totalDegree_eqTerm_le,
      r.factors_subset, r.weight_nonneg, r.degree_le⟩⟩
  · rintro ⟨r⟩
    exact ⟨⟨r.eqTerms, r.summands, r.eq, r.eqTerm_mem, r.totalDegree_eqTerm_le,
      r.factors_subset, r.weight_nonneg, r.degree_le⟩⟩

/-- Soundness against any degree-`d` pseudo-expectation: `SosProves I E d h` implies `Ẽ(h) ≥ 0`. -/
theorem SosProves.pseudoExpectation_nonneg {σ : Type*} {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    {h : MvPolynomial σ ℝ} (hp : SosProves I E d h) (P : Psatz.PseudoExpectation I E d) :
    0 ≤ P.toLinearMap h := by
  rcases hp with ⟨r⟩
  rw [← r.eq, map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
  dsimp only [Function.comp_def]
  rw [List.sum_eq_zero (List.forall_mem_map.2 fun p hp ↦
      P.map_mul_eq_zero _ (r.eqTerm_mem p hp) _ (r.totalDegree_eqTerm_le p hp)), zero_add]
  exact List.sum_nonneg <| List.forall_mem_map.2 fun t ht ↦ by
    rw [Psatz.Summand.toPoly_def, mul_assoc, MvPolynomial.C_mul', map_smul, smul_eq_mul]
    exact mul_nonneg (r.weight_nonneg t ht)
      (P.map_sq_mul_prod_nonneg _ _ (r.factors_subset t ht)
        (Psatz.Summand.degree_def t ▸ r.degree_le t ht))

/-- Soundness on true assignments: if `SosProves I E d h` and `x` satisfies `I, E`, then
`h(x) ≥ 0`. -/
theorem SosProves.eval_nonneg {σ : Type*} {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    {h : MvPolynomial σ ℝ} (hp : SosProves I E d h) (x : σ → ℝ)
    (hI : ∀ f ∈ I, 0 ≤ MvPolynomial.eval x f) (hE : ∀ g ∈ E, MvPolynomial.eval x g = 0) :
    0 ≤ MvPolynomial.eval x h := by
  have hP := hp.pseudoExpectation_nonneg
    (Psatz.PseudoExpectation.ofEval (d := d) x hI fun g hg q _ ↦ by
      rw [map_mul, hE g hg, mul_zero])
  simpa using hP

/-- Monotonicity of `SosProves` in constraints and degree. -/
theorem SosProves.mono {σ : Type*} {I I' E E' : Set (MvPolynomial σ ℝ)} {d d' : ℕ}
    {h : MvPolynomial σ ℝ} (hp : SosProves I E d h) (hI : I ⊆ I') (hE : E ⊆ E') (hd : d ≤ d') :
    SosProves I' E' d' h :=
  let ⟨r⟩ := hp
  ⟨{ r with
    eqTerm_mem := fun p hp ↦ hE (r.eqTerm_mem p hp)
    totalDegree_eqTerm_le := fun p hp ↦ (r.totalDegree_eqTerm_le p hp).trans hd
    factors_subset := fun t ht ↦ (r.factors_subset t ht).trans hI
    degree_le := fun t ht ↦ (r.degree_le t ht).trans hd }⟩

/-- Zero has a degree-`d` SoS proof under any constraints. -/
theorem SosProves.zero {σ : Type*} (I E : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    SosProves I E d 0 :=
  ⟨⟨[], [], by simp, by simp, by simp, by simp, by simp, by simp⟩⟩

/-- Any square `s ^ 2` with `2 * s.totalDegree ≤ d` has a degree-`d` SoS proof. -/
theorem SosProves.sq {σ : Type*} (I E : Set (MvPolynomial σ ℝ)) {d : ℕ}
    (s : MvPolynomial σ ℝ) (hd : 2 * s.totalDegree ≤ d) :
    SosProves I E d (s ^ 2) :=
  ⟨⟨[], [⟨∅, 1, s⟩], by simp [Psatz.Summand.toPoly_def], by simp, by simp, by simp,
    by simp, by simpa [Psatz.Summand.degree_def] using hd⟩⟩

/-- Any nonnegatively weighted square `C c * s ^ 2` with `2 * s.totalDegree ≤ d` has a degree-`d`
SoS proof. -/
theorem SosProves.weighted_sq {σ : Type*} (I E : Set (MvPolynomial σ ℝ)) {d : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (s : MvPolynomial σ ℝ) (hd : 2 * s.totalDegree ≤ d) :
    SosProves I E d (MvPolynomial.C c * s ^ 2) :=
  ⟨⟨[], [⟨∅, c, s⟩], by simp [Psatz.Summand.toPoly_def], by simp, by simp, by simp,
    by simp [hc], by simpa [Psatz.Summand.degree_def] using hd⟩⟩

/-- Transport a degree-`d` SoS proof along a polynomial equality. -/
theorem SosProves.of_eq {σ : Type*} {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    {p q : MvPolynomial σ ℝ} (hp : SosProves I E d p) (heq : p = q) :
    SosProves I E d q :=
  heq ▸ hp

/-- Nonnegative scalar multiplication preserves degree-`d` SoS provability. -/
theorem SosProves.smul {σ : Type*} {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ} (hp : SosProves I E d p) :
    SosProves I E d (MvPolynomial.C c * p) := by
  rcases hp with ⟨r⟩
  refine ⟨⟨r.eqTerms.map fun e ↦ (MvPolynomial.C c * e.1, e.2),
    r.summands.map fun t ↦ ⟨t.factors, c * t.weight, t.base⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · conv_rhs => rw [← r.eq]
    rw [mul_add]
    congr 1
    · induction r.eqTerms with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]; ring
    · induction r.summands with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, ih, mul_add, Psatz.Summand.toPoly_def, map_mul]
        ring
  · intro e he
    rcases List.mem_map.1 he with ⟨a, ha, rfl⟩
    exact r.eqTerm_mem a ha
  · intro e he
    rcases List.mem_map.1 he with ⟨a, ha, rfl⟩
    rw [mul_assoc]
    exact (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact r.totalDegree_eqTerm_le a ha
  · intro t ht
    rcases List.mem_map.1 ht with ⟨a, ha, rfl⟩
    exact r.factors_subset a ha
  · intro t ht
    rcases List.mem_map.1 ht with ⟨a, ha, rfl⟩
    exact mul_nonneg hc (r.weight_nonneg a ha)
  · intro t ht
    rcases List.mem_map.1 ht with ⟨a, ha, rfl⟩
    simpa only [Psatz.Summand.degree_def] using r.degree_le a ha

/-- Addition of SoS proofs under shared constraints preserves the degree `d`. -/
theorem SosProves.add {σ : Type*} {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    {p q : MvPolynomial σ ℝ} (hp : SosProves I E d p) (hq : SosProves I E d q) :
    SosProves I E d (p + q) := by
  rcases hp with ⟨r₁⟩
  rcases hq with ⟨r₂⟩
  refine ⟨⟨r₁.eqTerms ++ r₂.eqTerms, r₁.summands ++ r₂.summands, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [List.map_append, List.sum_append]
    conv_rhs => rw [← r₁.eq, ← r₂.eq]
    ring
  · intro e he
    rcases List.mem_append.1 he with h | h
    · exact r₁.eqTerm_mem e h
    · exact r₂.eqTerm_mem e h
  · intro e he
    rcases List.mem_append.1 he with h | h
    · exact r₁.totalDegree_eqTerm_le e h
    · exact r₂.totalDegree_eqTerm_le e h
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact r₁.factors_subset t h
    · exact r₂.factors_subset t h
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact r₁.weight_nonneg t h
    · exact r₂.weight_nonneg t h
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact r₁.degree_le t h
    · exact r₂.degree_le t h

/-- Finite sums preserve degree-`d` SoS provability. -/
theorem SosProves.sum {σ ι : Type*} {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (s : Finset ι) {f : ι → MvPolynomial σ ℝ} (hf : ∀ i ∈ s, SosProves I E d (f i)) :
    SosProves I E d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SosProves.zero I E d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def mulSummand {σ : Type*} [DecidableEq (MvPolynomial σ ℝ)]
    (t₁ t₂ : Psatz.Summand σ ℝ) : Psatz.Summand σ ℝ where
  factors := symmDiff t₁.factors t₂.factors
  weight := t₁.weight * t₂.weight
  base := t₁.base * t₂.base * ∏ f ∈ t₁.factors ∩ t₂.factors, f

private lemma mulSummand_toPoly {σ : Type*} [DecidableEq (MvPolynomial σ ℝ)]
    (t₁ t₂ : Psatz.Summand σ ℝ) :
    (mulSummand t₁ t₂).toPoly = t₁.toPoly * t₂.toPoly := by
  simp only [mulSummand, Psatz.Summand.toPoly_def, map_mul, mul_pow]
  have hdisj₁ : Disjoint (t₁.factors \ t₂.factors) (t₁.factors ∩ t₂.factors) :=
    Finset.disjoint_sdiff_inter _ _
  have hdisj₂ : Disjoint (t₂.factors \ t₁.factors) (t₁.factors ∩ t₂.factors) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter _ _
  have hdisj_sd : Disjoint (t₁.factors \ t₂.factors) (t₂.factors \ t₁.factors) :=
    disjoint_sdiff_sdiff _ _
  have h1 : ∏ f ∈ t₁.factors, f =
      (∏ f ∈ t₁.factors \ t₂.factors, f) * (∏ f ∈ t₁.factors ∩ t₂.factors, f) := by
    rw [← Finset.prod_union hdisj₁, Finset.sdiff_union_inter]
  have h2 : ∏ f ∈ t₂.factors, f =
      (∏ f ∈ t₂.factors \ t₁.factors, f) * (∏ f ∈ t₁.factors ∩ t₂.factors, f) := by
    rw [← Finset.prod_union hdisj₂, Finset.inter_comm, Finset.sdiff_union_inter]
  have hsd : ∏ f ∈ symmDiff t₁.factors t₂.factors, f =
      (∏ f ∈ t₁.factors \ t₂.factors, f) * (∏ f ∈ t₂.factors \ t₁.factors, f) := by
    rw [symmDiff_def, Finset.prod_union hdisj_sd]
  rw [h1, h2, hsd]
  ring

private lemma mulSummand_degree_le {σ : Type*} [DecidableEq (MvPolynomial σ ℝ)]
    (t₁ t₂ : Psatz.Summand σ ℝ) :
    (mulSummand t₁ t₂).degree ≤ t₁.degree + t₂.degree := by
  simp only [mulSummand, Psatz.Summand.degree_def]
  have hb : (t₁.base * t₂.base * ∏ f ∈ t₁.factors ∩ t₂.factors, f).totalDegree ≤
      t₁.base.totalDegree + t₂.base.totalDegree + ∑ f ∈ t₁.factors ∩ t₂.factors, f.totalDegree :=
    (MvPolynomial.totalDegree_mul _ _).trans <|
      add_le_add (MvPolynomial.totalDegree_mul _ _) (MvPolynomial.totalDegree_finsetProd _ _)
  have hdisj₁ : Disjoint (t₁.factors \ t₂.factors) (t₁.factors ∩ t₂.factors) :=
    Finset.disjoint_sdiff_inter _ _
  have hdisj₂ : Disjoint (t₂.factors \ t₁.factors) (t₁.factors ∩ t₂.factors) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter _ _
  have hdisj_sd : Disjoint (t₁.factors \ t₂.factors) (t₂.factors \ t₁.factors) :=
    disjoint_sdiff_sdiff _ _
  have hs1 : ∑ f ∈ t₁.factors, f.totalDegree =
      (∑ f ∈ t₁.factors \ t₂.factors, f.totalDegree) +
        ∑ f ∈ t₁.factors ∩ t₂.factors, f.totalDegree := by
    rw [← Finset.sum_union hdisj₁, Finset.sdiff_union_inter]
  have hs2 : ∑ f ∈ t₂.factors, f.totalDegree =
      (∑ f ∈ t₂.factors \ t₁.factors, f.totalDegree) +
        ∑ f ∈ t₁.factors ∩ t₂.factors, f.totalDegree := by
    rw [← Finset.sum_union hdisj₂, Finset.inter_comm, Finset.sdiff_union_inter]
  have hssd : ∑ f ∈ symmDiff t₁.factors t₂.factors, f.totalDegree =
      (∑ f ∈ t₁.factors \ t₂.factors, f.totalDegree) +
        ∑ f ∈ t₂.factors \ t₁.factors, f.totalDegree := by
    rw [symmDiff_def, Finset.sum_union hdisj_sd]
  omega

/-- Multiplication of SoS proofs adds their degrees. -/
theorem SosProves.mul {σ : Type*} {I E : Set (MvPolynomial σ ℝ)} {d d' : ℕ}
    {p q : MvPolynomial σ ℝ} (hp : SosProves I E d p) (hq : SosProves I E d' q) :
    SosProves I E (d + d') (p * q) := by
  classical
  rcases hp with ⟨r₁⟩
  rcases hq with ⟨r₂⟩
  have heq_mul : ∀ (e : MvPolynomial σ ℝ × MvPolynomial σ ℝ) (r : MvPolynomial σ ℝ),
      e.2 ∈ E → (e.1 * e.2).totalDegree ≤ d → r.totalDegree ≤ d' →
      SosProves I E (d + d') ((e.1 * e.2) * r) := fun e r he hd1 hd2 ↦
    ⟨⟨[(e.1 * r, e.2)], [], by simp; ring, by simp [he],
      by
        simp only [List.mem_singleton, forall_eq]
        rw [show e.1 * r * e.2 = (e.1 * e.2) * r by ring]
        exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hd1 hd2),
      by simp, by simp, by simp⟩⟩
  have heq_mul_right : ∀ (r : MvPolynomial σ ℝ) (e : MvPolynomial σ ℝ × MvPolynomial σ ℝ),
      e.2 ∈ E → r.totalDegree ≤ d → (e.1 * e.2).totalDegree ≤ d' →
      SosProves I E (d + d') (r * (e.1 * e.2)) := fun r e he hd1 hd2 ↦
    ⟨⟨[(r * e.1, e.2)], [], by simp; ring, by simp [he],
      by
        simp only [List.mem_singleton, forall_eq]
        rw [mul_assoc]
        exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hd1 hd2),
      by simp, by simp, by simp⟩⟩
  have hsum_mul : ∀ (t₁ t₂ : Psatz.Summand σ ℝ),
      ↑t₁.factors ⊆ I → 0 ≤ t₁.weight → t₁.degree ≤ d →
      ↑t₂.factors ⊆ I → 0 ≤ t₂.weight → t₂.degree ≤ d' →
      SosProves I E (d + d') (t₁.toPoly * t₂.toPoly) := fun t₁ t₂ hf1 hw1 hd1 hf2 hw2 hd2 ↦
    ⟨⟨[], [mulSummand t₁ t₂], by simp [mulSummand_toPoly], by simp, by simp,
      by
        simp only [List.mem_singleton, forall_eq, mulSummand]
        intro x hx
        rcases Finset.mem_symmDiff.1 (Finset.mem_coe.1 hx) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hf1 h
        · exact hf2 h,
      by simp [mulSummand, mul_nonneg hw1 hw2],
      by
        simp only [List.mem_singleton, forall_eq]
        exact (mulSummand_degree_le t₁ t₂).trans (add_le_add hd1 hd2)⟩⟩
  have hlist_mul_left : ∀ (l₁ l₂ : List (MvPolynomial σ ℝ)),
      (∀ a ∈ l₁, ∀ b ∈ l₂, SosProves I E (d + d') (a * b)) →
      SosProves I E (d + d') (l₁.sum * l₂.sum) := by
    intro l₁ l₂ h
    induction l₁ with
    | nil => simpa using SosProves.zero I E (d + d')
    | cons a l₁ ih =>
      simp only [List.sum_cons, add_mul]
      refine SosProves.add ?_ (ih fun x hx y hy ↦ h x (List.mem_cons_of_mem _ hx) y hy)
      clear ih
      induction l₂ with
      | nil => simpa using SosProves.zero I E (d + d')
      | cons b l₂ ih2 =>
        simp only [List.sum_cons, mul_add]
        exact (h a List.mem_cons_self b List.mem_cons_self).add
          (ih2 fun x hx y hy ↦ h x hx y (List.mem_cons_of_mem _ hy))
  rw [← r₁.eq, ← r₂.eq, add_mul, mul_add, mul_add]
  refine ((?_ : SosProves I E (d + d') _).add ?_).add ((?_ : SosProves I E (d + d') _).add ?_)
  · refine hlist_mul_left _ _ fun a ha b hb ↦ ?_
    rcases List.mem_map.1 ha with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.1 hb with ⟨e₂, he₂, rfl⟩
    exact heq_mul e₁ (e₂.1 * e₂.2) (r₁.eqTerm_mem e₁ he₁)
      (r₁.totalDegree_eqTerm_le e₁ he₁) (r₂.totalDegree_eqTerm_le e₂ he₂)
  · refine hlist_mul_left _ _ fun a ha b hb ↦ ?_
    rcases List.mem_map.1 ha with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.1 hb with ⟨t₂, ht₂, rfl⟩
    exact heq_mul e₁ t₂.toPoly (r₁.eqTerm_mem e₁ he₁) (r₁.totalDegree_eqTerm_le e₁ he₁)
      (t₂.totalDegree_toPoly_le.trans (r₂.degree_le t₂ ht₂))
  · refine hlist_mul_left _ _ fun a ha b hb ↦ ?_
    rcases List.mem_map.1 ha with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.1 hb with ⟨e₂, he₂, rfl⟩
    exact heq_mul_right t₁.toPoly e₂ (r₂.eqTerm_mem e₂ he₂)
      (t₁.totalDegree_toPoly_le.trans (r₁.degree_le t₁ ht₁)) (r₂.totalDegree_eqTerm_le e₂ he₂)
  · refine hlist_mul_left _ _ fun a ha b hb ↦ ?_
    rcases List.mem_map.1 ha with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.1 hb with ⟨t₂, ht₂, rfl⟩
    exact hsum_mul t₁ t₂ (r₁.factors_subset t₁ ht₁) (r₁.weight_nonneg t₁ ht₁) (r₁.degree_le t₁ ht₁)
      (r₂.factors_subset t₂ ht₂) (r₂.weight_nonneg t₂ ht₂) (r₂.degree_le t₂ ht₂)

/-! ### Formal Boolean Fourier expansion and degree-4 SoS hypercontractivity -/

/-- The Boolean Walsh character `χ_S(x) = ∏_{i ∈ S} (if x i then 1 else -1)` on `{false, true}ⁿ`. -/
def walshBit {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) : ℝ :=
  ∏ i ∈ S, if x i then (1 : ℝ) else -1

/-- Formal Fourier expansion `∑_S c(S) χ_S(x)` of a polynomial-valued Boolean function. -/
noncomputable def formalBoolEval {σ : Type*} {n : ℕ}
    (c : Finset (Fin n) → MvPolynomial σ ℝ) (x : Fin n → Bool) : MvPolynomial σ ℝ :=
  ∑ S : Finset (Fin n), MvPolynomial.C (walshBit x S) * c S

/-- Uniform expectation `(1 / 2ⁿ) ∑_{x ∈ {0, 1}ⁿ} F(x)` in the polynomial ring. -/
noncomputable def formalExpect {σ : Type*} {n : ℕ}
    (F : (Fin n → Bool) → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  MvPolynomial.C ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, F x

/-- Formal noise operator `(T_ρ c)(S) = ρ^{|S|} c(S)` on Fourier coefficients. -/
noncomputable def formalNoiseCoeff {σ : Type*} {n : ℕ} (ρ : ℝ)
    (c : Finset (Fin n) → MvPolynomial σ ℝ) (S : Finset (Fin n)) : MvPolynomial σ ℝ :=
  MvPolynomial.C (ρ ^ S.card) * c S

private lemma walshBit_mul_walshBit {n : ℕ} (x : Fin n → Bool) (S T : Finset (Fin n)) :
    walshBit x S * walshBit x T = walshBit x (symmDiff S T) := by
  classical
  have hsq : ∀ i : Fin n, (if x i then (1 : ℝ) else -1) ^ 2 = 1 := fun i ↦ by
    cases x i <;> norm_num
  have h1 : walshBit x S = walshBit x (S \ T) * walshBit x (S ∩ T) := by
    simp only [walshBit, ← Finset.prod_union (Finset.disjoint_sdiff_inter S T),
      Finset.sdiff_union_inter]
  have h2 : walshBit x T = walshBit x (T \ S) * walshBit x (S ∩ T) := by
    have hdisj : Disjoint (T \ S) (S ∩ T) := by
      rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
    rw [walshBit, walshBit, walshBit, ← Finset.prod_union hdisj, Finset.inter_comm S T,
      Finset.sdiff_union_inter]
  have hsd : walshBit x (symmDiff S T) = walshBit x (S \ T) * walshBit x (T \ S) := by
    rw [walshBit, walshBit, walshBit, symmDiff_def, Finset.prod_union (disjoint_sdiff_sdiff S T)]
  have hinter : walshBit x (S ∩ T) * walshBit x (S ∩ T) = 1 := by
    rw [walshBit, ← Finset.prod_mul_distrib]
    simp only [← sq, hsq, Finset.prod_const_one]
  rw [h1, h2, hsd]
  calc (walshBit x (S \ T) * walshBit x (S ∩ T)) * (walshBit x (T \ S) * walshBit x (S ∩ T))
      = (walshBit x (S \ T) * walshBit x (T \ S)) *
          (walshBit x (S ∩ T) * walshBit x (S ∩ T)) := by ring
    _ = walshBit x (S \ T) * walshBit x (T \ S) := by rw [hinter, mul_one]

private lemma sum_walshBit {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walshBit x S = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  classical
  by_cases hS : S = ∅
  · subst hS; simp [walshBit]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hS
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun x j ↦ if j = i₀ then !x j else x j
    have hflip_inv : Function.Involutive flip := fun x ↦ by
      ext j; simp only [flip]; split_ifs <;> simp
    have hflip_val : ∀ x, walshBit (flip x) S = -walshBit x S := fun x ↦ by
      simp only [walshBit]
      rw [← Finset.mul_prod_erase _ _ hi₀, ← Finset.mul_prod_erase _ _ hi₀]
      have hrest : ∏ i ∈ S.erase i₀, (if flip x i then (1 : ℝ) else -1) =
          ∏ i ∈ S.erase i₀, (if x i then (1 : ℝ) else -1) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [flip, Finset.ne_of_mem_erase hi]
      rw [hrest]; simp only [flip, ↓reduceIte]; cases x i₀ <;> simp
    have hsum_eq : ∑ x : Fin n → Bool, walshBit x S = ∑ x : Fin n → Bool, walshBit (flip x) S :=
      (Fintype.sum_equiv (Equiv.ofBijective flip hflip_inv.bijective) _ _ fun _ ↦ rfl).symm
    simp_rw [hflip_val, Finset.sum_neg_distrib] at hsum_eq
    linarith

/-- Formal Parseval identity in `MvPolynomial`: `E_x [F(x)²] = ∑_S c(S)²`. -/
theorem formalExpect_sq_eq_sum_sq {σ : Type*} {n : ℕ}
    (c : Finset (Fin n) → MvPolynomial σ ℝ) :
    formalExpect (fun x ↦ formalBoolEval c x ^ 2) = ∑ S : Finset (Fin n), c S ^ 2 := by
  classical
  simp only [formalExpect, formalBoolEval, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ S : Finset (Fin n),
      ∑ x : Fin n → Bool, ∑ T : Finset (Fin n),
        MvPolynomial.C (walshBit x S) * c S * (MvPolynomial.C (walshBit x T) * c T) =
      ∑ T : Finset (Fin n),
        MvPolynomial.C (∑ x : Fin n → Bool, walshBit x (symmDiff S T)) * (c S * c T) := by
    intro S
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← walshBit_mul_walshBit, map_mul]; ring
  simp_rw [hswap, sum_walshBit]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_eq_single S]
  · simp only [symmDiff_self, Finset.bot_eq_empty, ↓reduceIte, ← mul_assoc, ← map_mul]
    have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hne, map_one, one_mul]
  · intro T _ hTS
    have hne : symmDiff S T ≠ ∅ := fun h ↦ hTS (symmDiff_eq_bot.1 h).symm
    simp [hne]
  · simp

private lemma formalExpect_succ {σ : Type*} {n : ℕ}
    (F : (Fin (n + 1) → Bool) → MvPolynomial σ ℝ) :
    formalExpect F =
      MvPolynomial.C (1 / 2 : ℝ) *
        (formalExpect (fun x' ↦ F (Fin.cons true x')) +
         formalExpect (fun x' ↦ F (Fin.cons false x'))) := by
  simp only [formalExpect]
  have hsplit : ∑ x : Fin (n + 1) → Bool, F x =
      (∑ x' : Fin n → Bool, F (Fin.cons true x')) +
      (∑ x' : Fin n → Bool, F (Fin.cons false x')) := by
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun x ↦ (x 0, fun i ↦ x i.succ)
        left_inv := fun ⟨b, x'⟩ ↦ by ext <;> simp
        right_inv := fun x ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool]
    rfl
  rw [hsplit, ← mul_add, ← mul_assoc, ← map_mul]
  congr 2
  rw [pow_succ, mul_inv]; ring

/-- Two-function degree-4 Sum-of-Squares hypercontractive inequality: for any `g, h` with
degree-`≤ 1` polynomial Fourier coefficients,
`⊢_4 E[G²] E[H²] - E[(T_{1/√3} G)² (T_{1/√3} H)²] ≥ 0`. -/
theorem sos_hypercontractivity_two_func {σ : Type*} :
    ∀ (n : ℕ) (g h : Finset (Fin n) → MvPolynomial σ ℝ),
      (∀ S, (g S).totalDegree ≤ 1) → (∀ S, (h S).totalDegree ≤ 1) →
      SosProves ∅ ∅ 4
        (formalExpect (fun x ↦ formalBoolEval g x ^ 2) *
          formalExpect (fun x ↦ formalBoolEval h x ^ 2) -
         formalExpect (fun x ↦
           formalBoolEval (formalNoiseCoeff (1 / Real.sqrt 3) g) x ^ 2 *
           formalBoolEval (formalNoiseCoeff (1 / Real.sqrt 3) h) x ^ 2))
  | 0, g, h, _, _ => by
    have h0 : ∀ (c : Finset (Fin 0) → MvPolynomial σ ℝ) (x : Fin 0 → Bool),
        formalBoolEval (formalNoiseCoeff (1 / Real.sqrt 3) c) x =
          formalBoolEval c x := fun c x ↦ by
      simp only [formalBoolEval, formalNoiseCoeff]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      simp [hS]
    have hrew : formalExpect (fun x ↦ formalBoolEval g x ^ 2) *
          formalExpect (fun x ↦ formalBoolEval h x ^ 2) -
        formalExpect (fun x ↦
          formalBoolEval (formalNoiseCoeff (1 / Real.sqrt 3) g) x ^ 2 *
          formalBoolEval (formalNoiseCoeff (1 / Real.sqrt 3) h) x ^ 2) = 0 := by
      simp only [formalExpect, Fintype.sum_unique, pow_zero, inv_one, map_one, one_mul, h0,
        sub_self]
    rw [hrew]
    exact SosProves.zero ∅ ∅ 4
  | n + 1, g, h, hg, hh => by
    classical
    let embed : Finset (Fin n) → Finset (Fin (n + 1)) :=
      fun S ↦ S.map ⟨Fin.succ, Fin.succ_injective n⟩
    let g0 : Finset (Fin n) → MvPolynomial σ ℝ := fun S ↦ g (embed S)
    let g1 : Finset (Fin n) → MvPolynomial σ ℝ := fun S ↦ g (insert 0 (embed S))
    let h0 : Finset (Fin n) → MvPolynomial σ ℝ := fun S ↦ h (embed S)
    let h1 : Finset (Fin n) → MvPolynomial σ ℝ := fun S ↦ h (insert 0 (embed S))
    have hg0 : ∀ S, (g0 S).totalDegree ≤ 1 := fun S ↦ hg _
    have hg1 : ∀ S, (g1 S).totalDegree ≤ 1 := fun S ↦ hg _
    have hh0 : ∀ S, (h0 S).totalDegree ≤ 1 := fun S ↦ hh _
    have hh1 : ∀ S, (h1 S).totalDegree ≤ 1 := fun S ↦ hh _
    have h0not : ∀ S : Finset (Fin n), (0 : Fin (n + 1)) ∉ embed S := fun S hmem ↦ by
      rcases Finset.mem_map.1 hmem with ⟨i, _, hi⟩
      exact Fin.succ_ne_zero i hi
    have hsplit_eval : ∀ (c : Finset (Fin (n + 1)) → MvPolynomial σ ℝ) (b : Bool)
        (x' : Fin n → Bool),
        formalBoolEval c (Fin.cons b x') =
          formalBoolEval (fun S ↦ c (embed S)) x' +
          MvPolynomial.C (if b then (1 : ℝ) else -1) *
            formalBoolEval (fun S ↦ c (insert 0 (embed S))) x' := by
      intro c b x'
      simp only [formalBoolEval]
      have hpart : (Finset.univ : Finset (Finset (Fin (n + 1)))) =
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∉ S) ∪
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∈ S) := by
        ext S
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        tauto
      have hdisj : Disjoint
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∉ S)
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∈ S) :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h1 h2
      rw [hpart, Finset.sum_union hdisj, Finset.mul_sum]
      congr 1
      · refine Finset.sum_nbij'
          (fun S ↦ S.preimage Fin.succ (by intro a _ b _ h; exact Fin.succ_injective n h))
          embed ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro S _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h0not S⟩
        · intro S hS
          have h0S : (0 : Fin (n + 1)) ∉ S := (Finset.mem_filter.1 hS).2
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [h0not, h0S]
          · simp only [embed, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj,
              exists_eq_right]
            exact Finset.mem_preimage
        · intro S _
          ext j
          refine Finset.mem_preimage.trans ?_
          simp [embed]
        · intro S hS
          have h0S : (0 : Fin (n + 1)) ∉ S := (Finset.mem_filter.1 hS).2
          have hS_eq : S = embed (S.preimage Fin.succ (by
              intro a _ b _ h; exact Fin.succ_injective n h)) := by
            ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp [h0not, h0S]
            · simp only [embed, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj,
                exists_eq_right]
              exact Finset.mem_preimage.symm
          conv_lhs => rw [hS_eq]
          congr 2
          simp [walshBit, embed]
      · refine Finset.sum_nbij'
          (fun S ↦ S.preimage Fin.succ (by intro a _ b _ h; exact Fin.succ_injective n h))
          (fun S ↦ insert 0 (embed S)) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro S _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self 0 _⟩
        · intro S hS
          have h0S : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.1 hS).2
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [h0S]
          · simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, embed, Finset.mem_map,
              Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
            exact Finset.mem_preimage
        · intro S _
          ext j
          refine Finset.mem_preimage.trans ?_
          simp [embed, Fin.succ_ne_zero]
        · intro S hS
          have h0S : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.1 hS).2
          have hS_eq : S = insert 0 (embed (S.preimage Fin.succ (by
              intro a _ b _ h; exact Fin.succ_injective n h))) := by
            ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp [h0S]
            · simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, embed, Finset.mem_map,
                Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
              exact Finset.mem_preimage.symm
          conv_lhs => rw [hS_eq]
          rw [← mul_assoc, ← map_mul]
          congr 2
          simp only [walshBit, embed, Finset.prod_insert (h0not _), Fin.cons_zero, Finset.prod_map,
            Function.Embedding.coeFn_mk, Fin.cons_succ]
    set ρ : ℝ := 1 / Real.sqrt 3
    have hρ2 : ρ ^ 2 = 1 / 3 := by
      simp only [ρ, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    let a : (Fin n → Bool) → MvPolynomial σ ℝ := fun x' ↦ formalBoolEval (formalNoiseCoeff ρ g0) x'
    let b : (Fin n → Bool) → MvPolynomial σ ℝ := fun x' ↦ formalBoolEval (formalNoiseCoeff ρ g1) x'
    let c : (Fin n → Bool) → MvPolynomial σ ℝ := fun x' ↦ formalBoolEval (formalNoiseCoeff ρ h0) x'
    let d : (Fin n → Bool) → MvPolynomial σ ℝ := fun x' ↦ formalBoolEval (formalNoiseCoeff ρ h1) x'
    have hnoise_eval : ∀ (u : Finset (Fin (n + 1)) → MvPolynomial σ ℝ) (bit : Bool)
        (x' : Fin n → Bool),
        formalBoolEval (formalNoiseCoeff ρ u) (Fin.cons bit x') =
          formalBoolEval (formalNoiseCoeff ρ (fun S ↦ u (embed S))) x' +
          MvPolynomial.C (if bit then ρ else -ρ) *
            formalBoolEval (formalNoiseCoeff ρ (fun S ↦ u (insert 0 (embed S)))) x' := by
      intro u bit x'
      rw [hsplit_eval]
      congr 1
      · simp only [formalBoolEval, formalNoiseCoeff, embed, Finset.card_map]
      · simp only [formalBoolEval, formalNoiseCoeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.card_insert_of_notMem (h0not S), Finset.card_map, pow_succ]
        cases bit <;> simp only [↓reduceIte, Bool.false_eq_true, map_neg, map_mul, map_one] <;> ring
    have hE_split : ∀ (u : Finset (Fin (n + 1)) → MvPolynomial σ ℝ),
        formalExpect (fun x ↦ formalBoolEval u x ^ 2) =
          formalExpect (fun x' ↦ formalBoolEval (fun S ↦ u (embed S)) x' ^ 2) +
          formalExpect (fun x' ↦ formalBoolEval (fun S ↦ u (insert 0 (embed S))) x' ^ 2) := by
      intro u
      rw [formalExpect_succ]
      simp_rw [hsplit_eval u true, hsplit_eval u false, formalExpect]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hinner : ∀ x' : Fin n → Bool,
          (formalBoolEval (fun S ↦ u (embed S)) x' +
            MvPolynomial.C (1 : ℝ) * formalBoolEval (fun S ↦ u (insert 0 (embed S))) x') ^ 2 +
          (formalBoolEval (fun S ↦ u (embed S)) x' +
            MvPolynomial.C (-1 : ℝ) * formalBoolEval (fun S ↦ u (insert 0 (embed S))) x') ^ 2 =
          MvPolynomial.C (2 : ℝ) * (formalBoolEval (fun S ↦ u (embed S)) x' ^ 2 +
            formalBoolEval (fun S ↦ u (insert 0 (embed S))) x' ^ 2) := fun x' ↦ by
        simp only [map_one, map_neg, one_mul, neg_mul, map_ofNat]; ring
      have hsum_inner : ∑ x' : Fin n → Bool,
          ((formalBoolEval (fun S ↦ u (embed S)) x' +
            MvPolynomial.C (1 : ℝ) * formalBoolEval (fun S ↦ u (insert 0 (embed S))) x') ^ 2 +
           (formalBoolEval (fun S ↦ u (embed S)) x' +
            MvPolynomial.C (-1 : ℝ) * formalBoolEval (fun S ↦ u (insert 0 (embed S))) x') ^ 2) =
          MvPolynomial.C (2 : ℝ) *
            (∑ x' : Fin n → Bool, formalBoolEval (fun S ↦ u (embed S)) x' ^ 2 +
             ∑ x' : Fin n → Bool, formalBoolEval (fun S ↦ u (insert 0 (embed S))) x' ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x' _ ↦ hinner x'
      rw [hsum_inner]
      rw [show MvPolynomial.C (1 / 2 : ℝ) *
          (MvPolynomial.C ((2 : ℝ) ^ n)⁻¹ *
            (MvPolynomial.C (2 : ℝ) *
              (∑ x' : Fin n → Bool, formalBoolEval (fun S ↦ u (embed S)) x' ^ 2 +
               ∑ x' : Fin n → Bool, formalBoolEval (fun S ↦ u (insert 0 (embed S))) x' ^ 2))) =
        (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C (2 : ℝ)) *
          (MvPolynomial.C ((2 : ℝ) ^ n)⁻¹ *
            ∑ x' : Fin n → Bool, formalBoolEval (fun S ↦ u (embed S)) x' ^ 2 +
           MvPolynomial.C ((2 : ℝ) ^ n)⁻¹ *
            ∑ x' : Fin n → Bool, formalBoolEval (fun S ↦ u (insert 0 (embed S))) x' ^ 2) by ring,
        ← map_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, map_one, one_mul]
    have hdeg_eval : ∀ (u : Finset (Fin n) → MvPolynomial σ ℝ),
        (∀ S, (u S).totalDegree ≤ 1) → ∀ x', (formalBoolEval u x').totalDegree ≤ 1 := by
      intro u hu x'
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S _ ↦ ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans <| by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact hu S
    have hdeg_noise : ∀ (u : Finset (Fin n) → MvPolynomial σ ℝ),
        (∀ S, (u S).totalDegree ≤ 1) → ∀ S, (formalNoiseCoeff ρ u S).totalDegree ≤ 1 := fun u hu S ↦
      (MvPolynomial.totalDegree_mul _ _).trans <| by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact hu S
    have hda : ∀ x', (a x').totalDegree ≤ 1 := fun x' ↦ hdeg_eval _ (hdeg_noise g0 hg0) x'
    have hdb : ∀ x', (b x').totalDegree ≤ 1 := fun x' ↦ hdeg_eval _ (hdeg_noise g1 hg1) x'
    have hdc : ∀ x', (c x').totalDegree ≤ 1 := fun x' ↦ hdeg_eval _ (hdeg_noise h0 hh0) x'
    have hdd : ∀ x', (d x').totalDegree ≤ 1 := fun x' ↦ hdeg_eval _ (hdeg_noise h1 hh1) x'
    have hpt_sos : SosProves ∅ ∅ 4
        (formalExpect fun x' ↦
          MvPolynomial.C (2 / 3 : ℝ) * (a x' * d x' - b x' * c x') ^ 2 +
          MvPolynomial.C (8 / 9 : ℝ) * (b x' * d x') ^ 2) := by
      rw [formalExpect]
      refine (SosProves.sum Finset.univ fun x' _ ↦ SosProves.add ?_ ?_).smul (by positivity)
      · refine SosProves.weighted_sq ∅ ∅ (by norm_num) _ ?_
        have h1 : (a x' * d x').totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hda x') (hdd x'))
        have h2 : (b x' * c x').totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hdb x') (hdc x'))
        rw [sub_eq_add_neg]
        have := (MvPolynomial.totalDegree_add _ _).trans
          (max_le h1 (by rw [MvPolynomial.totalDegree_neg]; exact h2))
        omega
      · refine SosProves.weighted_sq ∅ ∅ (by norm_num) _ ?_
        have := (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hdb x') (hdd x'))
        omega
    have ih00 := sos_hypercontractivity_two_func n g0 h0 hg0 hh0
    have ih01 := sos_hypercontractivity_two_func n g0 h1 hg0 hh1
    have ih10 := sos_hypercontractivity_two_func n g1 h0 hg1 hh0
    have ih11 := sos_hypercontractivity_two_func n g1 h1 hg1 hh1
    refine (((ih00.add ih01).add (ih10.add ih11)).add hpt_sos).of_eq ?_
    rw [hE_split g, hE_split h, formalExpect_succ]
    simp_rw [hnoise_eval g true, hnoise_eval g false, hnoise_eval h true, hnoise_eval h false]
    have hhalf_avg : ∀ x' : Fin n → Bool,
        MvPolynomial.C (1 / 2 : ℝ) *
          (((a x' + MvPolynomial.C ρ * b x') ^ 2 * (c x' + MvPolynomial.C ρ * d x') ^ 2) +
           ((a x' + MvPolynomial.C (-ρ) * b x') ^ 2 * (c x' + MvPolynomial.C (-ρ) * d x') ^ 2)) =
        (a x' ^ 2 * c x' ^ 2 + a x' ^ 2 * d x' ^ 2 + b x' ^ 2 * c x' ^ 2 + b x' ^ 2 * d x' ^ 2) -
          (MvPolynomial.C (2 / 3 : ℝ) * (a x' * d x' - b x' * c x') ^ 2 +
           MvPolynomial.C (8 / 9 : ℝ) * (b x' * d x') ^ 2) := by
      intro x'
      have hρ2c : (MvPolynomial.C ρ : MvPolynomial σ ℝ) ^ 2 = MvPolynomial.C (1 / 3 : ℝ) := by
        rw [← map_pow, hρ2]
      have hρ4c : (MvPolynomial.C ρ : MvPolynomial σ ℝ) ^ 4 = MvPolynomial.C (1 / 9 : ℝ) := by
        rw [show (MvPolynomial.C ρ : MvPolynomial σ ℝ) ^ 4 =
          ((MvPolynomial.C ρ : MvPolynomial σ ℝ) ^ 2) ^ 2 by ring, hρ2c, ← map_pow]
        norm_num
      have hc1 : MvPolynomial.C (1 / 2 : ℝ) * (2 : MvPolynomial σ ℝ) = 1 := by
        rw [show (2 : MvPolynomial σ ℝ) = MvPolynomial.C 2 by rw [map_ofNat], ← map_mul]; norm_num
      have hc2 : MvPolynomial.C (1 / 2 : ℝ) *
          ((2 : MvPolynomial σ ℝ) * MvPolynomial.C (1 / 3 : ℝ)) +
          MvPolynomial.C (2 / 3 : ℝ) = 1 := by
        rw [show (2 : MvPolynomial σ ℝ) = MvPolynomial.C 2 by rw [map_ofNat], ← map_mul, ← map_mul,
          ← map_add]
        norm_num
      have hc3 : MvPolynomial.C (1 / 2 : ℝ) *
          ((2 : MvPolynomial σ ℝ) * MvPolynomial.C (1 / 9 : ℝ)) +
          MvPolynomial.C (8 / 9 : ℝ) = 1 := by
        rw [show (2 : MvPolynomial σ ℝ) = MvPolynomial.C 2 by rw [map_ofNat], ← map_mul, ← map_mul,
          ← map_add]
        norm_num
      have hc4 : MvPolynomial.C (1 / 2 : ℝ) *
          ((8 : MvPolynomial σ ℝ) * MvPolynomial.C (1 / 3 : ℝ)) =
          (2 : MvPolynomial σ ℝ) * MvPolynomial.C (2 / 3 : ℝ) := by
        rw [show (8 : MvPolynomial σ ℝ) = MvPolynomial.C 8 by rw [map_ofNat],
          show (2 : MvPolynomial σ ℝ) = MvPolynomial.C 2 by rw [map_ofNat], ← map_mul, ← map_mul,
          ← map_mul]
        norm_num
      have hlhs :
          MvPolynomial.C (1 / 2 : ℝ) *
            ((a x' + MvPolynomial.C ρ * b x') ^ 2 * (c x' + MvPolynomial.C ρ * d x') ^ 2 +
             (a x' + MvPolynomial.C (-ρ) * b x') ^ 2 * (c x' + MvPolynomial.C (-ρ) * d x') ^ 2) =
          (MvPolynomial.C (1 / 2 : ℝ) * 2) * (a x' ^ 2 * c x' ^ 2) +
          (MvPolynomial.C (1 / 2 : ℝ) * (2 * MvPolynomial.C ρ ^ 2)) * (a x' ^ 2 * d x' ^ 2 +
            b x' ^ 2 * c x' ^ 2) +
          (MvPolynomial.C (1 / 2 : ℝ) * (2 * MvPolynomial.C ρ ^ 4)) * (b x' ^ 2 * d x' ^ 2) +
          (MvPolynomial.C (1 / 2 : ℝ) * (8 * MvPolynomial.C ρ ^ 2)) *
            (a x' * b x' * c x' * d x') := by
        rw [map_neg]; ring
      rw [hlhs, hρ2c, hρ4c, hc1, hc4]
      have h1sub : MvPolynomial.C (1 / 2 : ℝ) * (2 * MvPolynomial.C (1 / 3 : ℝ)) =
          1 - MvPolynomial.C (2 / 3 : ℝ) := eq_sub_of_add_eq hc2
      have h2sub : MvPolynomial.C (1 / 2 : ℝ) * (2 * MvPolynomial.C (1 / 9 : ℝ)) =
          1 - MvPolynomial.C (8 / 9 : ℝ) := eq_sub_of_add_eq hc3
      rw [h1sub, h2sub]
      ring
    have hE_comb :
        MvPolynomial.C (1 / 2 : ℝ) *
          (formalExpect (fun x' ↦ (a x' + MvPolynomial.C ρ * b x') ^ 2 *
              (c x' + MvPolynomial.C ρ * d x') ^ 2) +
           formalExpect (fun x' ↦ (a x' + MvPolynomial.C (-ρ) * b x') ^ 2 *
              (c x' + MvPolynomial.C (-ρ) * d x') ^ 2)) =
        formalExpect (fun x' ↦ a x' ^ 2 * c x' ^ 2) +
        formalExpect (fun x' ↦ a x' ^ 2 * d x' ^ 2) +
        formalExpect (fun x' ↦ b x' ^ 2 * c x' ^ 2) +
        formalExpect (fun x' ↦ b x' ^ 2 * d x' ^ 2) -
        formalExpect (fun x' ↦
          MvPolynomial.C (2 / 3 : ℝ) * (a x' * d x' - b x' * c x') ^ 2 +
          MvPolynomial.C (8 / 9 : ℝ) * (b x' * d x') ^ 2) := by
      simp only [formalExpect]
      rw [← mul_add, ← Finset.sum_add_distrib, ← mul_assoc, mul_comm (MvPolynomial.C (1 / 2 : ℝ)),
        mul_assoc, Finset.mul_sum]
      simp_rw [hhalf_avg, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    simp only [↓reduceIte, Bool.false_eq_true]
    change _ = _ - MvPolynomial.C (1 / 2 : ℝ) *
      (formalExpect (fun x' ↦ (a x' + MvPolynomial.C ρ * b x') ^ 2 *
          (c x' + MvPolynomial.C ρ * d x') ^ 2) +
       formalExpect (fun x' ↦ (a x' + MvPolynomial.C (-ρ) * b x') ^ 2 *
          (c x' + MvPolynomial.C (-ρ) * d x') ^ 2))
    rw [hE_comb]
    ring

/-- **Degree-4 Sum-of-Squares Bonami–Beckner hypercontractivity**: for any degree-`≤ d` formal
Boolean polynomial `ℓ(x) = ∑_{|S| ≤ d} c(S) χ_S(x)` whose polynomial coefficients `c(S)` have
total degree at most `1`, `⊢_4 9ᵈ · (E[ℓ²])² - E[ℓ⁴] ≥ 0`. -/
theorem sos_hypercontractivity_deg4 {σ : Type*} {n d : ℕ}
    (c : Finset (Fin n) → MvPolynomial σ ℝ)
    (hc_deg : ∀ S, (c S).totalDegree ≤ 1)
    (hc_supp : ∀ S, d < S.card → c S = 0) :
    SosProves ∅ ∅ 4
      (MvPolynomial.C ((9 : ℝ) ^ d) * (formalExpect (fun x ↦ formalBoolEval c x ^ 2)) ^ 2 -
       formalExpect (fun x ↦ formalBoolEval c x ^ 4)) := by
  let g : Finset (Fin n) → MvPolynomial σ ℝ := fun S ↦
    MvPolynomial.C ((Real.sqrt 3) ^ S.card) * c S
  have hg_deg : ∀ S, (g S).totalDegree ≤ 1 := fun S ↦
    (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add]; exact hc_deg S
  have hnoise_g : formalNoiseCoeff (1 / Real.sqrt 3) g = c := by
    ext S
    simp only [formalNoiseCoeff, g, ← mul_assoc, ← map_mul]
    rw [← mul_pow, one_div_mul_cancel (Real.sqrt_pos.2 (by norm_num)).ne', one_pow,
      map_one, one_mul]
  have htwo := sos_hypercontractivity_two_func n g g hg_deg hg_deg
  rw [hnoise_g] at htwo
  have hfour : (fun x ↦ formalBoolEval c x ^ 2 * formalBoolEval c x ^ 2) =
      (fun x ↦ formalBoolEval c x ^ 4) := funext fun x ↦ by ring
  rw [hfour, ← sq] at htwo
  have hdiff : SosProves ∅ ∅ 2
      (MvPolynomial.C ((3 : ℝ) ^ d) * formalExpect (fun x ↦ formalBoolEval c x ^ 2) -
       formalExpect (fun x ↦ formalBoolEval g x ^ 2)) := by
    rw [formalExpect_sq_eq_sum_sq c, formalExpect_sq_eq_sum_sq g, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine SosProves.sum Finset.univ fun S _ ↦ ?_
    by_cases hSd : S.card ≤ d
    · have h3 : (Real.sqrt 3 ^ S.card) ^ 2 = (3 : ℝ) ^ S.card := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hterm : MvPolynomial.C ((3 : ℝ) ^ d) * c S ^ 2 - g S ^ 2 =
          MvPolynomial.C ((3 : ℝ) ^ d - (3 : ℝ) ^ S.card) * c S ^ 2 := by
        simp only [g, mul_pow, ← map_pow, h3, map_sub]
        ring
      rw [hterm]
      refine SosProves.weighted_sq ∅ ∅ ?_ (c S) (by have := hc_deg S; omega)
      exact sub_nonneg.2 (pow_le_pow_right₀ (by norm_num) hSd)
    · push Not at hSd
      simp only [g, hc_supp S hSd, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_self]
      exact SosProves.zero ∅ ∅ 2
  have hsum : SosProves ∅ ∅ 2
      (MvPolynomial.C ((3 : ℝ) ^ d) * formalExpect (fun x ↦ formalBoolEval c x ^ 2) +
       formalExpect (fun x ↦ formalBoolEval g x ^ 2)) := by
    rw [formalExpect_sq_eq_sum_sq c, formalExpect_sq_eq_sum_sq g, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine SosProves.sum Finset.univ fun S _ ↦
      (SosProves.weighted_sq ∅ ∅ (by positivity) (c S) (by have := hc_deg S; omega)).add
        (SosProves.sq ∅ ∅ (g S) (by have := hg_deg S; omega))
  have hsq_diff := hdiff.mul hsum
  refine (hsq_diff.add htwo).of_eq ?_
  have h9 : (MvPolynomial.C ((9 : ℝ) ^ d) : MvPolynomial σ ℝ) =
      (MvPolynomial.C ((3 : ℝ) ^ d) : MvPolynomial σ ℝ) ^ 2 := by
    rw [← map_pow, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
  rw [h9]
  ring

end CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares

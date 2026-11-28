/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tropical Polynomials, Tropical Circuits, and Balanced Decomposition

This module defines formal tropical polynomials and acyclic `(max, +)` and `(min, +)` tropical
circuits, proves semantic uniqueness for multilinear tropical polynomials and circuits, establishes
exact negation duality between `(min, +)` and `(max, +)` circuits, and proves the degree-balanced
rectangle decomposition theorem for homogeneous multilinear polynomials computed by tropical
circuits.

## Main definitions

* `CslibFrontier.Computability.Circuit.Tropical.Monomial`,
  `CslibFrontier.Computability.Circuit.Tropical.TropicalPoly`: formal monomials and tropical
  polynomials represented as finite sets of monomials.
* `CslibFrontier.Computability.Circuit.Tropical.TropicalCircuit`,
  `CslibFrontier.Computability.Circuit.Tropical.MinTropicalCircuit`: topologically ordered
  `(max, +)` and `(min, +)` tropical circuits.
* `CslibFrontier.Computability.Circuit.Tropical.TropicalCircuit.belowPoly`,
  `CslibFrontier.Computability.Circuit.Tropical.TropicalCircuit.abovePoly`: below and above
  polynomials associated with a circuit gate.

## Main results

* `CslibFrontier.Computability.Circuit.Tropical.eval_eq_iff_eq_of_multilinear`,
  `CslibFrontier.Computability.Circuit.Tropical.evalMin_eq_iff_eq_of_multilinear`: two nonempty
  multilinear tropical polynomials agree on all real valuations iff they have the same monomials.
* `CslibFrontier.Computability.Circuit.Tropical.TropicalCircuit.calculates_iff_eq_of_multilinear`:
  a tropical circuit calculates a multilinear polynomial iff its formal polynomial coincides with
  it.
* `CslibFrontier.Computability.Circuit.Tropical.MinTropicalCircuit.calculates_iff_toMax_calculates`:
  exact negation duality between `(min, +)` and `(max, +)` tropical circuits.
* `CslibFrontier.Computability.Circuit.Tropical.TropicalCircuit.balanced_decomposition`,
  `CslibFrontier.Computability.Circuit.Tropical.MinTropicalCircuit.balanced_decomposition`: every
  nonempty homogeneous multilinear polynomial of degree `d ≥ 2` computed by a tropical circuit of
  size `τ` decomposes into at most `τ` homogeneous rectangles `g · h ⊆ f` with factor degrees at
  most `2d / 3`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Tropical

open Finset

/-! ### Monomials and Tropical Polynomials -/

/-- A formal monomial over variable type `α`, assigning a natural-number exponent to each variable
with finite support. -/
abbrev Monomial (α : Type*) := α →₀ ℕ

/-- The degree of a monomial `m`: the sum of its exponents. -/
def monomialDeg {α : Type*} (m : Monomial α) : ℕ :=
  m.sum fun _ e => e

/-- A monomial is multilinear if every variable appears with exponent at most `1`. -/
def IsMultilinearMonomial {α : Type*} (m : Monomial α) : Prop :=
  ∀ x, m x ≤ 1

lemma isMultilinearMonomial_iff {α : Type*} {m : Monomial α} :
    IsMultilinearMonomial m ↔ ∀ x, m x ≤ 1 := Iff.rfl

/-- The multilinear monomial corresponding to a finite set of variables `S : Finset α`. -/
noncomputable def finsetMonomial {α : Type*} (S : Finset α) : Monomial α :=
  Finsupp.indicator S (fun _ _ => 1)

lemma finsetMonomial_apply {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    finsetMonomial S x = if x ∈ S then 1 else 0 := by
  classical
  simp [finsetMonomial, Finsupp.indicator_apply]

lemma support_finsetMonomial {α : Type*} (S : Finset α) :
    (finsetMonomial S).support = S := by
  classical
  ext x
  simp [finsetMonomial, Finsupp.indicator_apply]

lemma isMultilinear_finsetMonomial {α : Type*} (S : Finset α) :
    IsMultilinearMonomial (finsetMonomial S) := by
  classical
  intro x
  rw [finsetMonomial_apply]
  split_ifs <;> omega

lemma monomialDeg_finsetMonomial {α : Type*} (S : Finset α) :
    monomialDeg (finsetMonomial S) = S.card := by
  classical
  simp [monomialDeg, Finsupp.sum, support_finsetMonomial, finsetMonomial_apply]

lemma finsetMonomial_injective {α : Type*} : Function.Injective (finsetMonomial (α := α)) := by
  intro S T h
  have := congrArg Finsupp.support h
  rwa [support_finsetMonomial, support_finsetMonomial] at this

lemma eq_finsetMonomial_support {α : Type*} {m : Monomial α} (hm : IsMultilinearMonomial m) :
    m = finsetMonomial m.support := by
  classical
  ext x
  by_cases hx : x ∈ m.support
  · have hpos : m x ≠ 0 := Finsupp.mem_support_iff.mp hx
    have hle := hm x
    simp only [finsetMonomial_apply, hx, ↓reduceIte]
    omega
  · have h0 : m x = 0 := Finsupp.notMem_support_iff.mp hx
    simp [finsetMonomial_apply, hx, h0]

lemma monomialDeg_eq_card_support {α : Type*} {m : Monomial α} (hm : IsMultilinearMonomial m) :
    monomialDeg m = m.support.card := by
  conv_lhs => rw [eq_finsetMonomial_support hm]
  exact monomialDeg_finsetMonomial m.support

lemma monomialDeg_add {α : Type*} (m₁ m₂ : Monomial α) :
    monomialDeg (m₁ + m₂) = monomialDeg m₁ + monomialDeg m₂ := by
  classical
  simp only [monomialDeg]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma monomialDeg_zero {α : Type*} : monomialDeg (0 : Monomial α) = 0 := by
  simp [monomialDeg]

lemma monomialDeg_single_one {α : Type*} (x : α) : monomialDeg (Finsupp.single x 1) = 1 := by
  simp [monomialDeg]

/-- Tropical evaluation of a monomial `m` at a real valuation `v : α → ℝ`:
$\sum_{x} m(x) \cdot v(x)$. -/
def evalMonomial {α : Type*} (m : Monomial α) (v : α → ℝ) : ℝ :=
  m.sum fun x e => (e : ℝ) * v x

lemma evalMonomial_zero {α : Type*} (v : α → ℝ) : evalMonomial (0 : Monomial α) v = 0 := by
  simp [evalMonomial]

lemma evalMonomial_single_one {α : Type*} (x : α) (v : α → ℝ) :
    evalMonomial (Finsupp.single x 1) v = v x := by
  simp [evalMonomial]

lemma evalMonomial_add {α : Type*} (m₁ m₂ : Monomial α) (v : α → ℝ) :
    evalMonomial (m₁ + m₂) v = evalMonomial m₁ v + evalMonomial m₂ v := by
  classical
  simp only [evalMonomial]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

lemma evalMonomial_finsetMonomial {α : Type*} (S : Finset α) (v : α → ℝ) :
    evalMonomial (finsetMonomial S) v = ∑ x ∈ S, v x := by
  classical
  simp [evalMonomial, Finsupp.sum, support_finsetMonomial, finsetMonomial_apply]

/-- Characteristic valuation `χ_m`: maps variables in `m.support` to `1` and others to `-1`. -/
noncomputable def charVal {α : Type*} (m : Monomial α) : α → ℝ := by
  classical
  exact fun x => if x ∈ m.support then 1 else -1

lemma evalMonomial_charVal_self {α : Type*} {m : Monomial α} (hm : IsMultilinearMonomial m) :
    evalMonomial m (charVal m) = (m.support.card : ℝ) := by
  classical
  rw [show evalMonomial m (charVal m) = evalMonomial (finsetMonomial m.support) (charVal m) from
    congrArg (fun p => evalMonomial p (charVal m)) (eq_finsetMonomial_support hm)]
  rw [evalMonomial_finsetMonomial]
  have h : ∀ x ∈ m.support, charVal m x = 1 := fun x hx => by simp [charVal, hx]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma evalMonomial_charVal_lt {α : Type*} {m₁ m₂ : Monomial α}
    (hm₁ : IsMultilinearMonomial m₁) (hm₂ : IsMultilinearMonomial m₂) (hne : m₂ ≠ m₁) :
    evalMonomial m₂ (charVal m₁) < (m₁.support.card : ℝ) := by
  classical
  have hsupp_ne : m₂.support ≠ m₁.support := by
    intro h
    apply hne
    rw [eq_finsetMonomial_support hm₁, eq_finsetMonomial_support hm₂, h]
  rw [show evalMonomial m₂ (charVal m₁) = evalMonomial (finsetMonomial m₂.support) (charVal m₁) from
    congrArg (fun p => evalMonomial p (charVal m₁)) (eq_finsetMonomial_support hm₂)]
  rw [evalMonomial_finsetMonomial]
  have hsplit : ∑ x ∈ m₂.support, charVal m₁ x =
      ((m₂.support ∩ m₁.support).card : ℝ) - ((m₂.support \ m₁.support).card : ℝ) := by
    have hdisj : Disjoint (m₂.support ∩ m₁.support) (m₂.support \ m₁.support) :=
      Finset.disjoint_sdiff_inter m₂.support m₁.support |>.symm
    have hunion : (m₂.support ∩ m₁.support) ∪ (m₂.support \ m₁.support) = m₂.support := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ x ∈ m₂.support ∩ m₁.support, charVal m₁ x =
        ((m₂.support ∩ m₁.support).card : ℝ) := by
      have : ∀ x ∈ m₂.support ∩ m₁.support, charVal m₁ x = 1 := fun x hx => by
        simp [charVal, (Finset.mem_inter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ x ∈ m₂.support \ m₁.support, charVal m₁ x =
        -((m₂.support \ m₁.support).card : ℝ) := by
      have : ∀ x ∈ m₂.support \ m₁.support, charVal m₁ x = -1 := fun x hx => by
        simp [charVal, (Finset.mem_sdiff.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
    rw [h1, h2, sub_eq_add_neg]
  rw [hsplit]
  have hinter_le : (m₂.support ∩ m₁.support).card ≤ m₁.support.card :=
    Finset.card_le_card Finset.inter_subset_right
  by_cases hdiff : (m₂.support \ m₁.support).Nonempty
  · have hpos : (0 : ℝ) < ((m₂.support \ m₁.support).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hdiff)
    have hle : ((m₂.support ∩ m₁.support).card : ℝ) ≤ (m₁.support.card : ℝ) :=
      Nat.cast_le.mpr hinter_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hdiff
    have hss : m₂.support ⊂ m₁.support := Finset.ssubset_iff_subset_ne.mpr ⟨hdiff, hsupp_ne⟩
    have hlt : (m₂.support ∩ m₁.support).card < m₁.support.card := by
      rw [Finset.inter_eq_left.mpr hdiff]
      exact Finset.card_lt_card hss
    have hltR : ((m₂.support ∩ m₁.support).card : ℝ) < (m₁.support.card : ℝ) :=
      Nat.cast_lt.mpr hlt
    have hnn : (0 : ℝ) ≤ ((m₂.support \ m₁.support).card : ℝ) := Nat.cast_nonneg _
    linarith

/-- A tropical polynomial (identified up to monomial-set equivalence `≃`) is a finite set of
monomials. Under this canonical quotient, `p ⊆ q` is `Finset.Subset` and `p ≃ q` is `=`. -/
abbrev TropicalPoly (α : Type*) := Finset (Monomial α)

namespace TropicalPoly

/-- Tropical addition of polynomials: union of monomial sets. -/
noncomputable def add {α : Type*} (p q : TropicalPoly α) : TropicalPoly α := by
  classical exact p ∪ q

/-- Tropical multiplication of polynomials: Minkowski sum of monomial sets. -/
noncomputable def mul {α : Type*} (p q : TropicalPoly α) : TropicalPoly α := by
  classical exact (p ×ˢ q).image fun ab => ab.1 + ab.2

/-- The constant monomial `1` (exponent vector `0`). -/
def one {α : Type*} : TropicalPoly α := {0}

/-- The single-variable polynomial `x`. -/
noncomputable def var {α : Type*} (x : α) : TropicalPoly α := {Finsupp.single x 1}

/-- The variable support $\sup(p)$ of a tropical polynomial `p`. -/
noncomputable def support {α : Type*} (p : TropicalPoly α) : Finset α := by
  classical exact p.biUnion Finsupp.support

/-- A polynomial is multilinear if all of its monomials are multilinear. -/
def IsMultilinear {α : Type*} (p : TropicalPoly α) : Prop :=
  ∀ m ∈ p, IsMultilinearMonomial m

lemma isMultilinear_iff {α : Type*} {p : TropicalPoly α} :
    p.IsMultilinear ↔ ∀ m ∈ p, IsMultilinearMonomial m := Iff.rfl

/-- A polynomial is homogeneous of degree `d` if every monomial in `p` has degree `d`. -/
def IsHomogeneous {α : Type*} (p : TropicalPoly α) (d : ℕ) : Prop :=
  ∀ m ∈ p, monomialDeg m = d

lemma isHomogeneous_iff {α : Type*} {p : TropicalPoly α} {d : ℕ} :
    p.IsHomogeneous d ↔ ∀ m ∈ p, monomialDeg m = d := Iff.rfl

lemma card_one {α : Type*} : (one (α := α)).card = 1 :=
  Finset.card_singleton 0

lemma card_var {α : Type*} (x : α) : (var x).card = 1 :=
  Finset.card_singleton (Finsupp.single x 1)

lemma mem_one {α : Type*} {m : Monomial α} : m ∈ one ↔ m = 0 :=
  Finset.mem_singleton

lemma mem_var {α : Type*} {x : α} {m : Monomial α} : m ∈ var x ↔ m = Finsupp.single x 1 :=
  Finset.mem_singleton

lemma mem_add {α : Type*} {p q : TropicalPoly α} {m : Monomial α} :
    m ∈ add p q ↔ m ∈ p ∨ m ∈ q := by
  classical simp [add]

lemma mem_mul {α : Type*} {p q : TropicalPoly α} {m : Monomial α} :
    m ∈ mul p q ↔ ∃ a ∈ p, ∃ b ∈ q, a + b = m := by
  classical simp [mul, Prod.exists, and_assoc]

lemma add_mem_mul {α : Type*} {p q : TropicalPoly α} {a b : Monomial α}
    (ha : a ∈ p) (hb : b ∈ q) : a + b ∈ mul p q :=
  mem_mul.mpr ⟨a, ha, b, hb, rfl⟩

lemma one_nonempty {α : Type*} : (one (α := α)).Nonempty :=
  Finset.singleton_nonempty 0

lemma var_nonempty {α : Type*} (x : α) : (var x).Nonempty :=
  Finset.singleton_nonempty (Finsupp.single x 1)

lemma mul_nonempty {α : Type*} {p q : TropicalPoly α} (hp : p.Nonempty) (hq : q.Nonempty) :
    (mul p q).Nonempty := by
  obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
  exact ⟨a + b, add_mem_mul ha hb⟩

lemma add_nonempty {α : Type*} {p q : TropicalPoly α} (hp : p.Nonempty) :
    (add p q).Nonempty := by
  obtain ⟨a, ha⟩ := hp; exact ⟨a, mem_add.mpr (.inl ha)⟩

lemma mem_support {α : Type*} {p : TropicalPoly α} {x : α} :
    x ∈ support p ↔ ∃ m ∈ p, x ∈ m.support := by
  classical simp [support]

lemma support_subset_support {α : Type*} {p : TropicalPoly α} {m : Monomial α} (hm : m ∈ p) :
    m.support ⊆ support p :=
  fun _ hx => mem_support.mpr ⟨m, hm, hx⟩

lemma mul_comm {α : Type*} (p q : TropicalPoly α) : mul p q = mul q p := by
  ext m
  simp only [mem_mul]
  constructor <;> (rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, add_comm b a⟩)

lemma mul_mono {α : Type*} {p₁ p₂ q₁ q₂ : TropicalPoly α} (hp : p₁ ⊆ p₂) (hq : q₁ ⊆ q₂) :
    mul p₁ q₁ ⊆ mul p₂ q₂ := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hm
  exact add_mem_mul (hp ha) (hq hb)

lemma card_mul_le {α : Type*} (p q : TropicalPoly α) : (mul p q).card ≤ p.card * q.card := by
  classical
  simpa [mul, Finset.card_product] using
    Finset.card_image_le (s := p ×ˢ q) (f := fun ab => ab.1 + ab.2)

/-- Evaluation of a nonempty tropical polynomial in the `(max, +)` semiring. -/
noncomputable def evalMax {α : Type*} (p : TropicalPoly α) (hp : p.Nonempty) (v : α → ℝ) : ℝ :=
  (p.image fun m => evalMonomial m v).max' (hp.image _)

/-- Evaluation of a nonempty tropical polynomial in the `(min, +)` semiring. -/
noncomputable def evalMin {α : Type*} (p : TropicalPoly α) (hp : p.Nonempty) (v : α → ℝ) : ℝ :=
  (p.image fun m => evalMonomial m v).min' (hp.image _)

lemma evalMax_le_iff {α : Type*} {p : TropicalPoly α} (hp : p.Nonempty) {v : α → ℝ} {r : ℝ} :
    evalMax p hp v ≤ r ↔ ∀ m ∈ p, evalMonomial m v ≤ r := by
  simp [evalMax]

lemma le_evalMax_of_mem {α : Type*} {p : TropicalPoly α} (hp : p.Nonempty) {v : α → ℝ}
    {m : Monomial α} (hm : m ∈ p) : evalMonomial m v ≤ evalMax p hp v := by
  unfold evalMax
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun m => evalMonomial m v) hm)

lemma evalMax_lt_iff {α : Type*} {p : TropicalPoly α} (hp : p.Nonempty) {v : α → ℝ} {r : ℝ} :
    evalMax p hp v < r ↔ ∀ m ∈ p, evalMonomial m v < r := by
  simp [evalMax]

lemma evalMax_one {α : Type*} (v : α → ℝ) :
    evalMax (one (α := α)) one_nonempty v = 0 := by
  simp [evalMax, one, evalMonomial_zero]

lemma evalMax_var {α : Type*} (x : α) (v : α → ℝ) :
    evalMax (var x) (var_nonempty x) v = v x := by
  simp [evalMax, var, evalMonomial_single_one]

lemma evalMax_add {α : Type*} {p q : TropicalPoly α} (hp : p.Nonempty) (hq : q.Nonempty)
    (v : α → ℝ) :
    evalMax (add p q) (add_nonempty hp) v = max (evalMax p hp v) (evalMax q hq v) := by
  apply le_antisymm
  · rw [evalMax_le_iff]
    intro m hm
    rcases mem_add.mp hm with h1 | h2
    · exact le_max_of_le_left (le_evalMax_of_mem hp h1)
    · exact le_max_of_le_right (le_evalMax_of_mem hq h2)
  · apply max_le
    · rw [evalMax_le_iff]
      intro m hm; exact le_evalMax_of_mem _ (mem_add.mpr (.inl hm))
    · rw [evalMax_le_iff]
      intro m hm; exact le_evalMax_of_mem _ (mem_add.mpr (.inr hm))

lemma evalMax_mul {α : Type*} {p q : TropicalPoly α} (hp : p.Nonempty) (hq : q.Nonempty)
    (v : α → ℝ) :
    evalMax (mul p q) (mul_nonempty hp hq) v = evalMax p hp v + evalMax q hq v := by
  apply le_antisymm
  · rw [evalMax_le_iff]
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hm
    rw [evalMonomial_add]
    exact add_le_add (le_evalMax_of_mem hp ha) (le_evalMax_of_mem hq hb)
  · have hpm : ∃ a ∈ p, evalMonomial a v = evalMax p hp v := by
      have hmem := Finset.max'_mem (p.image fun m => evalMonomial m v) (hp.image _)
      simpa [evalMax] using hmem
    have hqm : ∃ b ∈ q, evalMonomial b v = evalMax q hq v := by
      have hmem := Finset.max'_mem (q.image fun m => evalMonomial m v) (hq.image _)
      simpa [evalMax] using hmem
    obtain ⟨a, ha, hae⟩ := hpm
    obtain ⟨b, hb, hbe⟩ := hqm
    rw [← hae, ← hbe, ← evalMonomial_add]
    exact le_evalMax_of_mem _ (add_mem_mul ha hb)

lemma evalMin_eq_neg_evalMax_neg {α : Type*} {p : TropicalPoly α} (hp : p.Nonempty) (v : α → ℝ) :
    evalMin p hp v = -evalMax p hp (fun x => -v x) := by
  have hneg : ∀ m : Monomial α, evalMonomial m (fun x => -v x) = -evalMonomial m v := by
    intro m
    simp only [evalMonomial, Finsupp.sum, mul_neg, Finset.sum_neg_distrib]
  apply le_antisymm
  · rw [le_neg, evalMax_le_iff]
    intro m hm
    rw [hneg, neg_le_neg_iff]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)
  · rw [neg_le]
    have hmem := Finset.min'_mem (p.image fun m => evalMonomial m v) (hp.image _)
    simp only [Finset.mem_image] at hmem
    obtain ⟨m, hm, hmeq⟩ := hmem
    change -evalMin p hp v ≤ evalMax p hp (fun x => -v x)
    rw [evalMin, ← hmeq, ← hneg]
    exact le_evalMax_of_mem hp hm

end TropicalPoly

/-- two nonempty multilinear tropical polynomials are
equivalent (equal as monomial sets) iff they evaluate identically on every real valuation. -/
theorem eval_eq_iff_eq_of_multilinear {α : Type*} {f g : TropicalPoly α}
    (hf : f.Nonempty) (hg : g.Nonempty)
    (hfm : f.IsMultilinear) (hgm : g.IsMultilinear) :
    f = g ↔ ∀ v : α → ℝ, f.evalMax hf v = g.evalMax hg v := by
  constructor
  · rintro rfl v; rfl
  · intro heval
    ext m
    constructor
    · intro hm
      by_contra hng
      have h1 : (m.support.card : ℝ) ≤ f.evalMax hf (charVal m) := by
        rw [← evalMonomial_charVal_self (hfm m hm)]
        exact TropicalPoly.le_evalMax_of_mem hf hm
      have h2 : g.evalMax hg (charVal m) < (m.support.card : ℝ) := by
        rw [TropicalPoly.evalMax_lt_iff]
        intro m' hm'
        exact evalMonomial_charVal_lt (hfm m hm) (hgm m' hm') (fun h => hng (h ▸ hm'))
      linarith [heval (charVal m)]
    · intro hm
      by_contra hnf
      have h1 : (m.support.card : ℝ) ≤ g.evalMax hg (charVal m) := by
        rw [← evalMonomial_charVal_self (hgm m hm)]
        exact TropicalPoly.le_evalMax_of_mem hg hm
      have h2 : f.evalMax hf (charVal m) < (m.support.card : ℝ) := by
        rw [TropicalPoly.evalMax_lt_iff]
        intro m' hm'
        exact evalMonomial_charVal_lt (hgm m hm) (hfm m' hm') (fun h => hnf (h ▸ hm'))
      linarith [heval (charVal m)]

/-- `(min, +)` counterpart of `eval_eq_iff_eq_of_multilinear`. -/
theorem evalMin_eq_iff_eq_of_multilinear {α : Type*} {f g : TropicalPoly α}
    (hf : f.Nonempty) (hg : g.Nonempty)
    (hfm : f.IsMultilinear) (hgm : g.IsMultilinear) :
    f = g ↔ ∀ v : α → ℝ, f.evalMin hf v = g.evalMin hg v := by
  rw [eval_eq_iff_eq_of_multilinear hf hg hfm hgm]
  constructor
  · intro h v
    rw [TropicalPoly.evalMin_eq_neg_evalMax_neg, TropicalPoly.evalMin_eq_neg_evalMax_neg, h]
  · intro h v
    have hv := h (fun x => -v x)
    rw [TropicalPoly.evalMin_eq_neg_evalMax_neg, TropicalPoly.evalMin_eq_neg_evalMax_neg] at hv
    have hneg : (fun x => - -v x) = v := funext fun x => neg_neg (v x)
    rw [hneg] at hv
    linarith

/-! ### Tropical Circuits -/

/-- A gate of a `(max, +)` tropical circuit on `n` topologically ordered nodes:
node `i` may only reference predecessors `u, v : Fin n` with `u < i` and `v < i`. -/
inductive TropicalGate (α : Type*) (n : ℕ) (i : Fin n) where
  /-- Constant `0` node (computes the monomial `1`). -/
  | constZero : TropicalGate α n i
  /-- Input node labeled with variable `x : α`. -/
  | input (x : α) : TropicalGate α n i
  /-- Tropical addition (`max`) gate with two earlier predecessors. -/
  | maxGate (u v : Fin n) (hu : u.val < i.val) (hv : v.val < i.val) : TropicalGate α n i
  /-- Tropical multiplication (`+`) gate with two earlier predecessors. -/
  | addGate (u v : Fin n) (hu : u.val < i.val) (hv : v.val < i.val) : TropicalGate α n i

/-- A `(max, +)` tropical circuit over variables `α` is a nonempty topologically ordered DAG of
`size` nodes (`Fin size`), each labeled by a `TropicalGate`, with a designated output node. -/
structure TropicalCircuit (α : Type*) where
  /-- Number of nodes (gates) in the circuit. -/
  size : ℕ
  /-- Every circuit has at least one node (its output node). -/
  size_pos : 0 < size
  /-- Gate specification for each node in topological order. -/
  gate : (i : Fin size) → TropicalGate α size i
  /-- Designated output node. -/
  output : Fin size

/-- A `(min, +)` tropical circuit over variables `α`: identical DAG structure, except operation
nodes compute `min` and `+` instead of `max` and `+`. -/
structure MinTropicalCircuit (α : Type*) where
  /-- Underlying circuit DAG (where `maxGate` is interpreted as `min` under `(min, +)`). -/
  toMax : TropicalCircuit α

namespace TropicalCircuit

/-- Real evaluation of node `i` of `Γ` under valuation `v : α → ℝ`. -/
def evalNode {α : Type*} (Γ : TropicalCircuit α) (v : α → ℝ) (i : Fin Γ.size) : ℝ :=
  match Γ.gate i with
  | .constZero => 0
  | .input x => v x
  | .maxGate u w _ _ => max (Γ.evalNode v u) (Γ.evalNode v w)
  | .addGate u w _ _ => Γ.evalNode v u + Γ.evalNode v w
termination_by i.val

/-- Real evaluation of a `(max, +)` tropical circuit `Γ` at its output node. -/
def eval {α : Type*} (Γ : TropicalCircuit α) (v : α → ℝ) : ℝ :=
  Γ.evalNode v Γ.output

lemma eval_eq_evalNode_output {α : Type*} (Γ : TropicalCircuit α) (v : α → ℝ) :
    Γ.eval v = Γ.evalNode v Γ.output := by
  unfold eval; rfl

lemma evalNode_constZero {α : Type*} (Γ : TropicalCircuit α) (v : α → ℝ) {i : Fin Γ.size}
    (h : Γ.gate i = .constZero) : Γ.evalNode v i = 0 := by
  conv_lhs => unfold evalNode
  rw [h]

lemma evalNode_input {α : Type*} (Γ : TropicalCircuit α) (v : α → ℝ) {i : Fin Γ.size} {x : α}
    (h : Γ.gate i = .input x) : Γ.evalNode v i = v x := by
  conv_lhs => unfold evalNode
  rw [h]

lemma evalNode_maxGate {α : Type*} (Γ : TropicalCircuit α) (v : α → ℝ) {i u w : Fin Γ.size}
    {hu : u.val < i.val} {hw : w.val < i.val} (h : Γ.gate i = .maxGate u w hu hw) :
    Γ.evalNode v i = max (Γ.evalNode v u) (Γ.evalNode v w) := by
  conv_lhs => unfold evalNode
  rw [h]

lemma evalNode_addGate {α : Type*} (Γ : TropicalCircuit α) (v : α → ℝ) {i u w : Fin Γ.size}
    {hu : u.val < i.val} {hw : w.val < i.val} (h : Γ.gate i = .addGate u w hu hw) :
    Γ.evalNode v i = Γ.evalNode v u + Γ.evalNode v w := by
  conv_lhs => unfold evalNode
  rw [h]

/-- Below polynomial `B_w` computed at node `w` of `Γ`. -/
noncomputable def belowPoly {α : Type*} (Γ : TropicalCircuit α) (i : Fin Γ.size) :
    TropicalPoly α :=
  match Γ.gate i with
  | .constZero => TropicalPoly.one
  | .input x => TropicalPoly.var x
  | .maxGate u w _ _ => TropicalPoly.add (Γ.belowPoly u) (Γ.belowPoly w)
  | .addGate u w _ _ => TropicalPoly.mul (Γ.belowPoly u) (Γ.belowPoly w)
termination_by i.val

lemma belowPoly_constZero {α : Type*} (Γ : TropicalCircuit α) {i : Fin Γ.size}
    (h : Γ.gate i = .constZero) : Γ.belowPoly i = TropicalPoly.one := by
  conv_lhs => unfold belowPoly
  rw [h]

lemma belowPoly_input {α : Type*} (Γ : TropicalCircuit α) {i : Fin Γ.size} {x : α}
    (h : Γ.gate i = .input x) : Γ.belowPoly i = TropicalPoly.var x := by
  conv_lhs => unfold belowPoly
  rw [h]

lemma belowPoly_maxGate {α : Type*} (Γ : TropicalCircuit α) {i u w : Fin Γ.size}
    {hu : u.val < i.val} {hw : w.val < i.val} (h : Γ.gate i = .maxGate u w hu hw) :
    Γ.belowPoly i = TropicalPoly.add (Γ.belowPoly u) (Γ.belowPoly w) := by
  conv_lhs => unfold belowPoly
  rw [h]

lemma belowPoly_addGate {α : Type*} (Γ : TropicalCircuit α) {i u w : Fin Γ.size}
    {hu : u.val < i.val} {hw : w.val < i.val} (h : Γ.gate i = .addGate u w hu hw) :
    Γ.belowPoly i = TropicalPoly.mul (Γ.belowPoly u) (Γ.belowPoly w) := by
  conv_lhs => unfold belowPoly
  rw [h]

/-- The polynomial computed by `Γ` at its output node. -/
noncomputable def poly {α : Type*} (Γ : TropicalCircuit α) : TropicalPoly α :=
  Γ.belowPoly Γ.output

lemma poly_eq_belowPoly_output {α : Type*} (Γ : TropicalCircuit α) :
    Γ.poly = Γ.belowPoly Γ.output := by
  unfold poly; rfl

lemma belowPoly_nonempty {α : Type*} (Γ : TropicalCircuit α) (i : Fin Γ.size) :
    (Γ.belowPoly i).Nonempty := by
  unfold belowPoly
  match h : Γ.gate i with
  | .constZero => exact TropicalPoly.one_nonempty
  | .input x => exact TropicalPoly.var_nonempty x
  | .maxGate u w hu _ => exact TropicalPoly.add_nonempty (Γ.belowPoly_nonempty u)
  | .addGate u w hu hv =>
    exact TropicalPoly.mul_nonempty (Γ.belowPoly_nonempty u) (Γ.belowPoly_nonempty w)
termination_by i.val

lemma poly_nonempty {α : Type*} (Γ : TropicalCircuit α) : Γ.poly.Nonempty :=
  Γ.belowPoly_nonempty Γ.output

lemma evalNode_eq_evalMax_belowPoly {α : Type*} (Γ : TropicalCircuit α) (v : α → ℝ)
    (i : Fin Γ.size) :
    Γ.evalNode v i = (Γ.belowPoly i).evalMax (Γ.belowPoly_nonempty i) v := by
  have hE : Γ.evalNode v i =
      match Γ.gate i with
      | .constZero => 0
      | .input x => v x
      | .maxGate u w _ _ => max (Γ.evalNode v u) (Γ.evalNode v w)
      | .addGate u w _ _ => Γ.evalNode v u + Γ.evalNode v w := by
    conv_lhs => unfold evalNode
  have hB : Γ.belowPoly i =
      match Γ.gate i with
      | .constZero => TropicalPoly.one
      | .input x => TropicalPoly.var x
      | .maxGate u w _ _ => TropicalPoly.add (Γ.belowPoly u) (Γ.belowPoly w)
      | .addGate u w _ _ => TropicalPoly.mul (Γ.belowPoly u) (Γ.belowPoly w) := by
    conv_lhs => unfold belowPoly
  match h : Γ.gate i with
  | .constZero =>
    rw [h] at hE hB; dsimp only at hE hB
    rw [hE]
    simp only [hB, TropicalPoly.evalMax_one]
  | .input x =>
    rw [h] at hE hB; dsimp only at hE hB
    rw [hE]
    simp only [hB, TropicalPoly.evalMax_var]
  | .maxGate u w hu hv =>
    rw [h] at hE hB; dsimp only at hE hB
    rw [hE, Γ.evalNode_eq_evalMax_belowPoly v u, Γ.evalNode_eq_evalMax_belowPoly v w]
    simp only [hB]
    exact (TropicalPoly.evalMax_add (Γ.belowPoly_nonempty u) (Γ.belowPoly_nonempty w) v).symm
  | .addGate u w hu hv =>
    rw [h] at hE hB; dsimp only at hE hB
    rw [hE, Γ.evalNode_eq_evalMax_belowPoly v u, Γ.evalNode_eq_evalMax_belowPoly v w]
    simp only [hB]
    exact (TropicalPoly.evalMax_mul (Γ.belowPoly_nonempty u) (Γ.belowPoly_nonempty w) v).symm
termination_by i.val

lemma eval_eq_evalMax_poly {α : Type*} (Γ : TropicalCircuit α) (v : α → ℝ) :
    Γ.eval v = Γ.poly.evalMax Γ.poly_nonempty v :=
  Γ.evalNode_eq_evalMax_belowPoly v Γ.output

/-- `Γ` calculates a nonempty polynomial `f` in `(max, +)` iff `Γ.eval v = f.evalMax hf v` for all
real valuations `v`. -/
def Calculates {α : Type*} (Γ : TropicalCircuit α) (f : TropicalPoly α) (hf : f.Nonempty) :
    Prop :=
  ∀ v : α → ℝ, Γ.eval v = f.evalMax hf v

lemma calculates_iff {α : Type*} {Γ : TropicalCircuit α} {f : TropicalPoly α} {hf : f.Nonempty} :
    Γ.Calculates f hf ↔ ∀ v : α → ℝ, Γ.eval v = f.evalMax hf v := Iff.rfl

/-- If a circuit `Γ` calculates a multilinear polynomial `f`, then every monomial of `Γ.poly` is
multilinear. -/
lemma poly_isMultilinear_of_calculates {α : Type*} {Γ : TropicalCircuit α}
    {f : TropicalPoly α} {hf : f.Nonempty} (hfm : f.IsMultilinear)
    (hcalc : Γ.Calculates f hf) : Γ.poly.IsMultilinear := by
  classical
  intro m hm x
  by_contra hgt
  push Not at hgt
  let v : α → ℝ := fun y => if y = x then 1 else 0
  have h1 : (2 : ℝ) ≤ evalMonomial m v := by
    have hmx : evalMonomial m v = (m x : ℝ) := by
      simp only [evalMonomial, Finsupp.sum, v]
      by_cases hx : x ∈ m.support
      · rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [hyx]
        · intro h; exact (h hx).elim
      · have h0 : m x = 0 := Finsupp.notMem_support_iff.mp hx
        omega
    rw [hmx]
    exact_mod_cast hgt
  have h2 : f.evalMax hf v ≤ 1 := by
    rw [TropicalPoly.evalMax_le_iff]
    intro m' hm'
    have hmx' : evalMonomial m' v = (m' x : ℝ) := by
      simp only [evalMonomial, Finsupp.sum, v]
      by_cases hx : x ∈ m'.support
      · rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [hyx]
        · intro h; exact (h hx).elim
      · simp [Finsupp.notMem_support_iff.mp hx]
    rw [hmx']
    exact_mod_cast hfm m' hm' x
  have h3 := TropicalPoly.le_evalMax_of_mem Γ.poly_nonempty hm (v := v)
  have h4 := hcalc v
  rw [Γ.eval_eq_evalMax_poly v] at h4
  linarith

/-- If `Γ` calculates a nonempty multilinear polynomial `f`, then `Γ.poly = f`. -/
theorem poly_eq_of_calculates {α : Type*} {Γ : TropicalCircuit α}
    {f : TropicalPoly α} {hf : f.Nonempty} (hfm : f.IsMultilinear)
    (hcalc : Γ.Calculates f hf) : Γ.poly = f := by
  have hpm := poly_isMultilinear_of_calculates hfm hcalc
  rw [eval_eq_iff_eq_of_multilinear Γ.poly_nonempty hf hpm hfm]
  intro v
  rw [← Γ.eval_eq_evalMax_poly v]
  exact hcalc v

/-- if `Γ` calculates `f` (both `f, g` nonempty and
multilinear), then `Γ` calculates `g` iff `f = g`. -/
theorem calculates_iff_eq_of_multilinear {α : Type*} {Γ : TropicalCircuit α}
    {f g : TropicalPoly α} {hf : f.Nonempty} {hg : g.Nonempty}
    (hfm : f.IsMultilinear) (hgm : g.IsMultilinear) (hcalc : Γ.Calculates f hf) :
    Γ.Calculates g hg ↔ f = g := by
  constructor
  · intro hcg
    exact (poly_eq_of_calculates hfm hcalc).symm.trans (poly_eq_of_calculates hgm hcg)
  · rintro rfl; exact hcalc

/-- Above polynomial `A_w` of node `w` relative to target polynomial `f`: the set of all monomials
`m` that can multiply `B_w` inside `f` (bounded inside `f.biUnion ...` for finiteness, or simply
all monomials `m` with `∀ b ∈ B_w, m + b ∈ f` — since `B_w` is nonempty, `m` is bounded by
`m ≤ m + b ∈ f` so there are finitely many!). -/
noncomputable def abovePoly {α : Type*} (Γ : TropicalCircuit α) (f : TropicalPoly α)
    (i : Fin Γ.size) : TropicalPoly α := by
  classical
  let b₀ := (Γ.belowPoly_nonempty i).choose
  exact (f.image fun c => c - b₀).filter fun m =>
    TropicalPoly.mul {m} (Γ.belowPoly i) ⊆ f

lemma mem_abovePoly {α : Type*} {Γ : TropicalCircuit α} {f : TropicalPoly α}
    {i : Fin Γ.size} {m : Monomial α} :
    m ∈ Γ.abovePoly f i ↔ TropicalPoly.mul {m} (Γ.belowPoly i) ⊆ f := by
  classical
  simp only [abovePoly, Finset.mem_filter, Finset.mem_image]
  constructor
  · exact fun h => h.2
  · intro hsub
    refine ⟨?_, hsub⟩
    set b₀ := (Γ.belowPoly_nonempty i).choose
    have hb₀ : b₀ ∈ Γ.belowPoly i := (Γ.belowPoly_nonempty i).choose_spec
    have hmem : m + b₀ ∈ f := hsub (TropicalPoly.add_mem_mul (Finset.mem_singleton_self m) hb₀)
    refine ⟨m + b₀, hmem, ?_⟩
    ext x
    simp

lemma mul_abovePoly_belowPoly_subset {α : Type*} (Γ : TropicalCircuit α) (f : TropicalPoly α)
    (i : Fin Γ.size) :
    TropicalPoly.mul (Γ.abovePoly f i) (Γ.belowPoly i) ⊆ f := by
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := TropicalPoly.mem_mul.mp hc
  exact (mem_abovePoly.mp ha) (TropicalPoly.add_mem_mul (Finset.mem_singleton_self a) hb)

/-- Every monomial `c ∈ Γ.poly` factors as `a + b` with `a ∈ A_w, b ∈ B_w` at the output node. -/
lemma mem_mul_abovePoly_belowPoly_output {α : Type*} (Γ : TropicalCircuit α)
    {c : Monomial α} (hc : c ∈ Γ.poly) :
    c ∈ TropicalPoly.mul (Γ.abovePoly Γ.poly Γ.output) (Γ.belowPoly Γ.output) := by
  have h0 : (0 : Monomial α) ∈ Γ.abovePoly Γ.poly Γ.output := by
    rw [mem_abovePoly]
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := TropicalPoly.mem_mul.mp hm
    rw [Finset.mem_singleton.mp ha, zero_add]
    exact hb
  have hc' : c ∈ Γ.belowPoly Γ.output := hc
  simpa [zero_add] using TropicalPoly.add_mem_mul h0 hc'

/-- If `Γ.poly` is homogeneous of degree `d`, then every node `w` with nonempty `A_w` has
`B_w` homogeneous of some fixed degree `deg(w) ≤ d`, and `A_w` homogeneous of degree
`d - deg(w)`. -/
lemma belowPoly_isHomogeneous_of_above_nonempty {α : Type*} {Γ : TropicalCircuit α} {d : ℕ}
    (hhom : Γ.poly.IsHomogeneous d) {i : Fin Γ.size} {a : Monomial α}
    (ha : a ∈ Γ.abovePoly Γ.poly i) :
    (Γ.belowPoly i).IsHomogeneous (d - monomialDeg a) ∧
      (Γ.abovePoly Γ.poly i).IsHomogeneous (monomialDeg a) ∧
      monomialDeg a ≤ d := by
  have hsub := mem_abovePoly.mp ha
  obtain ⟨b₀, hb₀⟩ := Γ.belowPoly_nonempty i
  have h0 : monomialDeg a + monomialDeg b₀ = d := by
    rw [← monomialDeg_add]
    exact hhom _ (hsub (TropicalPoly.add_mem_mul (Finset.mem_singleton_self a) hb₀))
  refine ⟨fun b hb => ?_, fun a' ha' => ?_, by omega⟩
  · have h1 : monomialDeg a + monomialDeg b = d := by
      rw [← monomialDeg_add]
      exact hhom _ (hsub (TropicalPoly.add_mem_mul (Finset.mem_singleton_self a) hb))
    omega
  · have hsub' := mem_abovePoly.mp ha'
    have h2 : monomialDeg a' + monomialDeg b₀ = d := by
      rw [← monomialDeg_add]
      exact hhom _ (hsub' (TropicalPoly.add_mem_mul (Finset.mem_singleton_self a') hb₀))
    omega

/-- Recursive descent for balanced decomposition: given a node `i` whose below polynomial `B_i`
satisfies `d ≤ 3 * deg(B_i)` (with `d ≥ 2`), descending along the heavier child at `+`-gates finds
a node `w` whose rectangle `A_w · B_w` contains `c` and satisfies `d ≤ 3 * deg(B_w) ≤ 2 * d`. -/
private lemma exists_balanced_node_exact {α : Type*} (Γ : TropicalCircuit α) {d : ℕ}
    (hd : 2 ≤ d) (hhom : Γ.poly.IsHomogeneous d) (i : Fin Γ.size)
    {c a b : Monomial α} (ha : a ∈ Γ.abovePoly Γ.poly i) (hb : b ∈ Γ.belowPoly i)
    (hcab : a + b = c) (hb_ge : d ≤ 3 * monomialDeg b) :
    ∃ w : Fin Γ.size,
      c ∈ TropicalPoly.mul (Γ.abovePoly Γ.poly w) (Γ.belowPoly w) ∧
      ∃ dw : ℕ, d ≤ 3 * dw ∧ 3 * dw ≤ 2 * d ∧
        (Γ.belowPoly w).IsHomogeneous dw ∧
        (Γ.abovePoly Γ.poly w).IsHomogeneous (d - dw) := by
  by_cases hle : 3 * monomialDeg b ≤ 2 * d
  · obtain ⟨hBh, hAh, had⟩ := belowPoly_isHomogeneous_of_above_nonempty hhom ha
    have hdb : monomialDeg b = d - monomialDeg a := hBh b hb
    refine ⟨i, hcab ▸ TropicalPoly.add_mem_mul ha hb, monomialDeg b, hb_ge, hle, ?_, ?_⟩
    · rwa [hdb]
    · have hda : d - monomialDeg b = monomialDeg a := by omega
      rwa [hda]
  · have hb2 : 2 ≤ monomialDeg b := by omega
    match hgate : Γ.gate i with
    | .constZero =>
      have hb0 : b = 0 := by
        unfold belowPoly at hb; rw [hgate] at hb; simpa [TropicalPoly.one] using hb
      subst hb0; rw [monomialDeg_zero] at hb2; omega
    | .input x =>
      have hb1 : b = Finsupp.single x 1 := by
        unfold belowPoly at hb; rw [hgate] at hb; simpa [TropicalPoly.var] using hb
      subst hb1; rw [monomialDeg_single_one] at hb2; omega
    | .maxGate u v hu hv =>
      have hbuv : b ∈ TropicalPoly.add (Γ.belowPoly u) (Γ.belowPoly v) := by
        unfold belowPoly at hb; rw [hgate] at hb; exact hb
      have hsub_u : Γ.belowPoly u ⊆ Γ.belowPoly i := by
        intro m hm; unfold belowPoly; rw [hgate]; exact TropicalPoly.mem_add.mpr (.inl hm)
      have hsub_v : Γ.belowPoly v ⊆ Γ.belowPoly i := by
        intro m hm; unfold belowPoly; rw [hgate]; exact TropicalPoly.mem_add.mpr (.inr hm)
      rcases TropicalPoly.mem_add.mp hbuv with hbu | hbv
      · have hau : a ∈ Γ.abovePoly Γ.poly u := by
          rw [mem_abovePoly]
          exact (TropicalPoly.mul_mono Subset.rfl hsub_u).trans (mem_abovePoly.mp ha)
        exact Γ.exists_balanced_node_exact hd hhom u hau hbu hcab hb_ge
      · have hav : a ∈ Γ.abovePoly Γ.poly v := by
          rw [mem_abovePoly]
          exact (TropicalPoly.mul_mono Subset.rfl hsub_v).trans (mem_abovePoly.mp ha)
        exact Γ.exists_balanced_node_exact hd hhom v hav hbv hcab hb_ge
    | .addGate u v hu hv =>
      have hbuv : b ∈ TropicalPoly.mul (Γ.belowPoly u) (Γ.belowPoly v) := by
        unfold belowPoly at hb; rw [hgate] at hb; exact hb
      obtain ⟨bu, hbu, bv, hbv, hbubv⟩ := TropicalPoly.mem_mul.mp hbuv
      have hdeg_add : monomialDeg bu + monomialDeg bv = monomialDeg b := by
        rw [← monomialDeg_add, hbubv]
      have hB_eq : Γ.belowPoly i = TropicalPoly.mul (Γ.belowPoly u) (Γ.belowPoly v) := by
        conv_lhs => unfold belowPoly
        rw [hgate]
      by_cases hcmp : monomialDeg bv ≤ monomialDeg bu
      · have hau : a + bv ∈ Γ.abovePoly Γ.poly u := by
          rw [mem_abovePoly]
          intro m hm
          obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := TropicalPoly.mem_mul.mp hm
          rw [Finset.mem_singleton.mp hm₁]
          have hmem : a + (m₂ + bv) ∈ TropicalPoly.mul {a} (Γ.belowPoly i) := by
            rw [hB_eq]
            exact TropicalPoly.add_mem_mul (Finset.mem_singleton_self a)
              (TropicalPoly.add_mem_mul hm₂ hbv)
          have heq : a + bv + m₂ = a + (m₂ + bv) := by abel
          rw [heq]; exact mem_abovePoly.mp ha hmem
        have hcab' : (a + bv) + bu = c := by rw [← hcab, ← hbubv]; abel
        exact Γ.exists_balanced_node_exact hd hhom u hau hbu hcab' (by omega)
      · have hav : a + bu ∈ Γ.abovePoly Γ.poly v := by
          rw [mem_abovePoly]
          intro m hm
          obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := TropicalPoly.mem_mul.mp hm
          rw [Finset.mem_singleton.mp hm₁]
          have hmem : a + (bu + m₂) ∈ TropicalPoly.mul {a} (Γ.belowPoly i) := by
            rw [hB_eq]
            exact TropicalPoly.add_mem_mul (Finset.mem_singleton_self a)
              (TropicalPoly.add_mem_mul hbu hm₂)
          have heq : a + bu + m₂ = a + (bu + m₂) := by abel
          rw [heq]; exact mem_abovePoly.mp ha hmem
        have hcab' : (a + bu) + bv = c := by rw [← hcab, ← hbubv]; abel
        exact Γ.exists_balanced_node_exact hd hhom v hav hbv hcab' (by omega)
termination_by i.val

/-- Degree-balanced rectangle decomposition: any nonempty homogeneous multilinear polynomial `f` of
degree `d ≥ 2` calculated by a `(max, +)` tropical circuit `Γ` of size `τ` can be written as a union
of at most `τ` rectangles `g_i · h_i ⊆ f`, where both `g_i` and `h_i` are homogeneous of degree at
most `2d / 3` (in fact `d ≤ 3 * deg ≤ 2d`). -/
theorem balanced_decomposition {α : Type*} (Γ : TropicalCircuit α) {f : TropicalPoly α}
    {hf : f.Nonempty} {d : ℕ} (hd : 2 ≤ d) (hfm : f.IsMultilinear) (hhom : f.IsHomogeneous d)
    (hcalc : Γ.Calculates f hf) :
    ∃ (W : Finset (Fin Γ.size)) (g h : Fin Γ.size → TropicalPoly α),
      W.card ≤ Γ.size ∧
      (∀ w ∈ W, TropicalPoly.mul (g w) (h w) ⊆ f) ∧
      (∀ w ∈ W, ∃ dg dh : ℕ, 3 * dg ≤ 2 * d ∧ 3 * dh ≤ 2 * d ∧
        (g w).IsHomogeneous dg ∧ (h w).IsHomogeneous dh) ∧
      ∀ c ∈ f, ∃ w ∈ W, c ∈ TropicalPoly.mul (g w) (h w) := by
  classical
  have hpf : Γ.poly = f := poly_eq_of_calculates hfm hcalc
  let P : Fin Γ.size → Prop := fun w =>
    ∃ dw : ℕ, d ≤ 3 * dw ∧ 3 * dw ≤ 2 * d ∧
      (Γ.belowPoly w).IsHomogeneous dw ∧
      (Γ.abovePoly Γ.poly w).IsHomogeneous (d - dw)
  let W : Finset (Fin Γ.size) := Finset.univ.filter P
  refine ⟨W, fun w => Γ.abovePoly Γ.poly w, fun w => Γ.belowPoly w,
    (Finset.card_le_univ W).trans_eq (Fintype.card_fin Γ.size), ?_, ?_, ?_⟩
  · intro w _
    rw [← hpf]
    exact Γ.mul_abovePoly_belowPoly_subset Γ.poly w
  · intro w hw
    obtain ⟨dw, hlo, hhi, hBh, hAh⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨d - dw, dw, by omega, hhi, hAh, hBh⟩
  · intro c hc
    have hc' : c ∈ Γ.poly := hpf.symm ▸ hc
    have h0 : (0 : Monomial α) ∈ Γ.abovePoly Γ.poly Γ.output := by
      rw [mem_abovePoly]
      intro m hm
      obtain ⟨a, ha, b, hb, rfl⟩ := TropicalPoly.mem_mul.mp hm
      rw [Finset.mem_singleton.mp ha, zero_add]
      exact hb
    have hhom' : Γ.poly.IsHomogeneous d := hpf.symm ▸ hhom
    obtain ⟨w, hcw, dw, hlo, hhi, hBh, hAh⟩ :=
      Γ.exists_balanced_node_exact hd hhom' Γ.output h0 hc' (zero_add c)
        (by rw [hhom' c hc']; omega)
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, dw, hlo, hhi, hBh, hAh⟩, hcw⟩

end TropicalCircuit

/-! ### `(min, +)` Tropical Circuits and Duality -/

namespace MinTropicalCircuit

/-- Real evaluation of a `(min, +)` tropical circuit at node `i`. -/
def evalNode {α : Type*} (Γ : MinTropicalCircuit α) (v : α → ℝ) (i : Fin Γ.toMax.size) : ℝ :=
  match Γ.toMax.gate i with
  | .constZero => 0
  | .input x => v x
  | .maxGate u w _ _ => min (Γ.evalNode v u) (Γ.evalNode v w)
  | .addGate u w _ _ => Γ.evalNode v u + Γ.evalNode v w
termination_by i.val

/-- Real evaluation of a `(min, +)` tropical circuit at its output node. -/
def eval {α : Type*} (Γ : MinTropicalCircuit α) (v : α → ℝ) : ℝ :=
  Γ.evalNode v Γ.toMax.output

/-- Size (number of nodes) of a `(min, +)` tropical circuit. -/
@[expose] def size {α : Type*} (Γ : MinTropicalCircuit α) : ℕ :=
  Γ.toMax.size

/-- `Γ` calculates `f` in the `(min, +)` semiring iff `Γ.eval v = f.evalMin hf v` for all `v`. -/
def Calculates {α : Type*} (Γ : MinTropicalCircuit α) (f : TropicalPoly α) (hf : f.Nonempty) :
    Prop :=
  ∀ v : α → ℝ, Γ.eval v = f.evalMin hf v

lemma evalNode_eq_neg_toMax_evalNode {α : Type*} (Γ : MinTropicalCircuit α) (v : α → ℝ)
    (i : Fin Γ.toMax.size) :
    Γ.evalNode v i = -Γ.toMax.evalNode (fun x => -v x) i := by
  conv_lhs => unfold evalNode
  conv_rhs => unfold TropicalCircuit.evalNode
  match h : Γ.toMax.gate i with
  | .constZero => simp
  | .input x => simp
  | .maxGate u w hu hv =>
    dsimp only
    rw [Γ.evalNode_eq_neg_toMax_evalNode v u, Γ.evalNode_eq_neg_toMax_evalNode v w,
      min_def, max_def]
    split_ifs <;> linarith
  | .addGate u w hu hv =>
    dsimp only
    rw [Γ.evalNode_eq_neg_toMax_evalNode v u, Γ.evalNode_eq_neg_toMax_evalNode v w,
      neg_add]
termination_by i.val

/-- Duality between `(min, +)` and `(max, +)` circuits: a `(min, +)` circuit `Γ` calculates `f`
in `(min, +)` iff its underlying DAG `Γ.toMax` calculates `f` in `(max, +)`. -/
theorem calculates_iff_toMax_calculates {α : Type*} {Γ : MinTropicalCircuit α}
    {f : TropicalPoly α} {hf : f.Nonempty} :
    Γ.Calculates f hf ↔ Γ.toMax.Calculates f hf := by
  constructor
  · intro h v
    have hv := h (fun x => -v x)
    rw [eval, evalNode_eq_neg_toMax_evalNode, TropicalPoly.evalMin_eq_neg_evalMax_neg] at hv
    have hneg : (fun x => - -v x) = v := funext fun x => neg_neg (v x)
    rw [hneg] at hv
    change Γ.toMax.evalNode v Γ.toMax.output = f.evalMax hf v
    linarith
  · intro h v
    rw [eval, evalNode_eq_neg_toMax_evalNode, TropicalPoly.evalMin_eq_neg_evalMax_neg]
    exact congrArg Neg.neg (h (fun x => -v x))

/-- Degree-balanced rectangle decomposition for `(min, +)` tropical circuits. -/
theorem balanced_decomposition {α : Type*} (Γ : MinTropicalCircuit α) {f : TropicalPoly α}
    {hf : f.Nonempty} {d : ℕ} (hd : 2 ≤ d) (hfm : f.IsMultilinear) (hhom : f.IsHomogeneous d)
    (hcalc : Γ.Calculates f hf) :
    ∃ (W : Finset (Fin Γ.size)) (g h : Fin Γ.size → TropicalPoly α),
      W.card ≤ Γ.size ∧
      (∀ w ∈ W, TropicalPoly.mul (g w) (h w) ⊆ f) ∧
      (∀ w ∈ W, ∃ dg dh : ℕ, 3 * dg ≤ 2 * d ∧ 3 * dh ≤ 2 * d ∧
        (g w).IsHomogeneous dg ∧ (h w).IsHomogeneous dh) ∧
      ∀ c ∈ f, ∃ w ∈ W, c ∈ TropicalPoly.mul (g w) (h w) :=
  Γ.toMax.balanced_decomposition hd hfm hhom (calculates_iff_toMax_calculates.mp hcalc)

end MinTropicalCircuit

end CslibFrontier.Computability.Circuit.Tropical

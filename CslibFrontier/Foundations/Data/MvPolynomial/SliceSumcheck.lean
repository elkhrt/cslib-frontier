/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-!
# Slice Monomial Interpolation and Shifted-Coordinate Weight-Tracking Sumcheck

This module provides three reusable multivariate polynomial and Boolean-slice utilities:

1. **Degree bound under substitution** (`totalDegree_bind₁_le`): substituting polynomials of total
   degree at most `k` into a multivariate polynomial `p` yields a polynomial of total degree at
   most `k * p.totalDegree`.
2. **Multilinear monomial interpolation on a Hamming-weight slice** (`SliceIdx`, `indVec`,
   `monomPoly`, `eval_monomPoly_indVec`): on `{S ⊆ Fin m | |S| = d}`, the multilinear monomial
   `∏ i ∈ S, X_i` evaluates on the indicator vector of `T` to the Kronecker delta `δ_{S, T}`.
3. **Shifted-coordinate weight-tracking sumcheck** (`shift0`, `shift1`, `sumcheck_recurrence_eval`,
   `sumcheck_top_eq_slice_sum`, `sumcheckPoly`, `totalDegree_sumcheckPoly_le`): a uniform
   two-shift recurrence over `(r, w) ∈ {0, ..., m} × {0, ..., d}` that tracks Boolean prefixes of
   exact Hamming weight `w` without varying the shift maps across rounds, computing the slice sum
   `∑_{|S| = d} q(1_S)` at `(m, d)` without increasing polynomial total degree.

## Main definitions

* `CslibFrontier.MvPolynomial.SliceIdx`: subsets of `Fin m` of exact cardinality `d`.
* `CslibFrontier.MvPolynomial.indVec`: `0`/`1` indicator vector of a subset `S ⊆ Fin m`.
* `CslibFrontier.MvPolynomial.monomPoly`: multilinear monomial `∏ i ∈ S, X_i`.
* `CslibFrontier.MvPolynomial.shift0`, `CslibFrontier.MvPolynomial.shift1`: right-shifts on
  `Fin m → R` inserting `0` or `1` at coordinate `0`.
* `CslibFrontier.MvPolynomial.sumcheckPoly`: polynomial family realizing the shifted-coordinate
  weight-tracking sumcheck recursion.

## Main results

* `CslibFrontier.MvPolynomial.totalDegree_bind₁_le`: total degree bound under `MvPolynomial.bind₁`.
* `CslibFrontier.MvPolynomial.eval_monomPoly_indVec`: Kronecker-delta evaluation on `SliceIdx`.
* `CslibFrontier.MvPolynomial.sumcheck_recurrence_eval`: exact prefix-sum characterization of the
  shifted-coordinate weight-tracking recurrence.
* `CslibFrontier.MvPolynomial.sumcheck_top_eq_slice_sum`: top sumcheck output equals the sum over
  `SliceIdx m d`.
* `CslibFrontier.MvPolynomial.totalDegree_sumcheckPoly_le`: `sumcheckPoly` preserves total-degree
  upper bounds.
-/

public section

namespace CslibFrontier.MvPolynomial

open scoped BigOperators

/-- Every variable polynomial `MvPolynomial.X i` has total degree at most `1`. -/
theorem totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  calc (MvPolynomial.X i : MvPolynomial σ R).totalDegree
      = (MvPolynomial.monomial (Finsupp.single i 1) (1 : R)).totalDegree := rfl
    _ ≤ (Finsupp.single i 1).sum fun _ e => e := MvPolynomial.totalDegree_monomial_le _ _
    _ = 1 := by simp

/-- Evaluating `MvPolynomial.bind₁ f p` at `g` evaluates `p` at `fun i => eval g (f i)`. -/
theorem eval_bind₁ {σ τ R : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (g : τ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval g (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval g (f i)) p :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id R) g f p

/-- Substituting polynomials of total degree at most `k` multiplies total degree by at most `k`. -/
theorem totalDegree_bind₁_le {σ τ R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) {k : ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ k) :
    (MvPolynomial.bind₁ f p).totalDegree ≤ k * p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro d hd
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (MvPolynomial.bind₁ f (MvPolynomial.X i ^ d i)).totalDegree
      ≤ ∑ i ∈ d.support, d i * k := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_pow, MvPolynomial.bind₁_X_right]
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = k * ∑ i ∈ d.support, d i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    _ ≤ k * p.totalDegree :=
        Nat.mul_le_mul_left k (MvPolynomial.le_totalDegree hd)

/-- The Hamming-weight `d` slice `{S ⊆ Fin m | |S| = d}`. -/
abbrev SliceIdx (m d : ℕ) : Type :=
  {S : Finset (Fin m) // S.card = d}

/-- Cardinality of `SliceIdx m d` is `Nat.choose m d`. -/
theorem card_sliceIdx (m d : ℕ) :
    Fintype.card (SliceIdx m d) = Nat.choose m d := by
  let e : SliceIdx m d ≃ (Finset.univ : Finset (Fin m)).powersetCard d :=
    { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Indicator vector of a subset `S ⊆ Fin m` in `R^m`. -/
@[expose] def indVec {R : Type*} [Zero R] [One R] {m : ℕ}
    (S : Finset (Fin m)) : Fin m → R :=
  fun i => if i ∈ S then 1 else 0

/-- Multilinear monomial `∏ i ∈ S, X_i` associated to `S ⊆ Fin m`. -/
@[expose] noncomputable def monomPoly {R : Type*} [CommSemiring R] {m : ℕ}
    (S : Finset (Fin m)) : MvPolynomial (Fin m) R :=
  ∏ i ∈ S, MvPolynomial.X i

/-- Total degree of `monomPoly S` is at most `S.card`. -/
theorem totalDegree_monomPoly_le {R : Type*} [CommSemiring R] {m : ℕ}
    (S : Finset (Fin m)) :
    (monomPoly (R := R) S).totalDegree ≤ S.card := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin m) R).totalDegree
      ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun _ _ => totalDegree_X_le_one _
    _ = S.card := by simp

/-- On the `d`-slice, `monomPoly S` evaluates at `indVec T` to the Kronecker delta `δ_{S, T}`. -/
theorem eval_monomPoly_indVec {R : Type*} [CommRing R] {m d : ℕ}
    (S T : SliceIdx m d) :
    MvPolynomial.eval (indVec T.1) (monomPoly (R := R) S.1) = if S = T then 1 else 0 := by
  rw [monomPoly, map_prod]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun i hi => by simp [indVec, hi]
  · have hnsub : ¬ S.1 ⊆ T.1 := fun hsub =>
      h (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2])))
    obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hnsub
    exact Finset.prod_eq_zero hiS (by simp [indVec, hiT])

/-- Right-shift on `R^m` inserting `0` at coordinate `0`. -/
@[expose] def shift0 {R : Type*} [Zero R] {m : ℕ} (b : Fin m → R) : Fin m → R :=
  fun i => if h : i.val = 0 then 0 else b ⟨i.val - 1, by omega⟩

/-- Right-shift on `R^m` inserting `1` at coordinate `0`. -/
@[expose] def shift1 {R : Type*} [One R] {m : ℕ} (b : Fin m → R) : Fin m → R :=
  fun i => if h : i.val = 0 then 1 else b ⟨i.val - 1, by omega⟩

/-- Prepend a Boolean prefix `a : Fin r → Bool` ahead of the first `m - r` entries of `b`. -/
@[expose] def prependBits {R : Type*} [Zero R] [One R] {m r : ℕ}
    (a : Fin r → Bool) (b : Fin m → R) : Fin m → R :=
  fun i => if h : i.val < r then (if a ⟨i.val, h⟩ then 1 else 0) else b ⟨i.val - r, by omega⟩

/-- Hamming weight of a Boolean tuple `a : Fin r → Bool`. -/
@[expose] def bitWeight {r : ℕ} (a : Fin r → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin r => a j = true).card

private theorem prependBits_zero {R : Type*} [Zero R] [One R] {m : ℕ}
    (a : Fin 0 → Bool) (b : Fin m → R) :
    prependBits a b = b := by
  funext i
  simp [prependBits]

private theorem prependBits_shift0 {R : Type*} [Zero R] [One R] {m r : ℕ}
    (a : Fin r → Bool) (b : Fin m → R) :
    prependBits a (shift0 b) = prependBits (Fin.snoc a false) b := by
  funext i
  simp only [prependBits, shift0]
  by_cases h1 : i.val < r
  · have h2 : i.val < r + 1 := by omega
    rw [dite_eq_left h1, dite_eq_left h2]
    have hsnoc : Fin.snoc (α := fun _ => Bool) a false ⟨i.val, h2⟩ = a ⟨i.val, h1⟩ := by
      simpa using Fin.snoc_castSucc (α := fun _ => Bool) false a ⟨i.val, h1⟩
    rw [hsnoc]
  · rw [dite_eq_right h1]
    by_cases h2 : i.val < r + 1
    · have heq : i.val = r := by omega
      rw [dite_eq_left h2, dite_eq_left (by omega : i.val - r = 0)]
      have hlast : (⟨i.val, h2⟩ : Fin (r + 1)) = Fin.last r := Fin.ext heq
      rw [hlast, Fin.snoc_last]
      rfl
    · rw [dite_eq_right h2, dite_eq_right (by omega : i.val - r ≠ 0)]
      congr 1

private theorem prependBits_shift1 {R : Type*} [Zero R] [One R] {m r : ℕ}
    (a : Fin r → Bool) (b : Fin m → R) :
    prependBits a (shift1 b) = prependBits (Fin.snoc a true) b := by
  funext i
  simp only [prependBits, shift1]
  by_cases h1 : i.val < r
  · have h2 : i.val < r + 1 := by omega
    rw [dite_eq_left h1, dite_eq_left h2]
    have hsnoc : Fin.snoc (α := fun _ => Bool) a true ⟨i.val, h2⟩ = a ⟨i.val, h1⟩ := by
      simpa using Fin.snoc_castSucc (α := fun _ => Bool) true a ⟨i.val, h1⟩
    rw [hsnoc]
  · rw [dite_eq_right h1]
    by_cases h2 : i.val < r + 1
    · have heq : i.val = r := by omega
      rw [dite_eq_left h2, dite_eq_left (by omega : i.val - r = 0)]
      have hlast : (⟨i.val, h2⟩ : Fin (r + 1)) = Fin.last r := Fin.ext heq
      rw [hlast, Fin.snoc_last]
      rfl
    · rw [dite_eq_right h2, dite_eq_right (by omega : i.val - r ≠ 0)]
      congr 1

private theorem bitWeight_snoc {r : ℕ} (a : Fin r → Bool) (bit : Bool) :
    bitWeight (Fin.snoc a bit) = bitWeight a + if bit = true then 1 else 0 := by
  simp only [bitWeight, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]

/-- Abstract weight-tracking sumcheck induction: any family `h r w b` satisfying the shifted
recurrences computes the exact weight-`w` Boolean prefix sum of `q`. -/
theorem sumcheck_recurrence_eval {R : Type*} [CommRing R] {m d : ℕ}
    (q : (Fin m → R) → R)
    (h : Fin (m + 1) → Fin (d + 1) → (Fin m → R) → R)
    (h00 : ∀ b, h 0 0 b = q b)
    (h0s : ∀ (w : Fin d) b, h 0 w.succ b = 0)
    (hs0 : ∀ (r : Fin m) b, h r.succ 0 b = h r.castSucc 0 (shift0 b))
    (hss : ∀ (r : Fin m) (w : Fin d) b,
      h r.succ w.succ b = h r.castSucc w.succ (shift0 b) + h r.castSucc w.castSucc (shift1 b)) :
    ∀ (r : Fin (m + 1)) (w : Fin (d + 1)) (b : Fin m → R),
      h r w b =
        ∑ a ∈ Finset.univ.filter (fun a : Fin r.val → Bool => bitWeight a = w.val),
          q (prependBits a b) := by
  intro r
  rcases r with ⟨rv, hrv⟩
  induction rv with
  | zero =>
    intro w b
    refine Fin.cases ?_ ?_ w
    · change h 0 0 b =
        ∑ a ∈ Finset.univ.filter (fun a : Fin 0 → Bool => bitWeight a = 0), q (prependBits a b)
      rw [h00 b]
      have hfilt : (Finset.univ.filter fun a : Fin 0 → Bool => bitWeight a = 0) =
          {Fin.elim0} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · intro ha; subst ha; simp [bitWeight]
      rw [hfilt, Finset.sum_singleton, prependBits_zero]
    · intro w'
      change h 0 w'.succ b = _
      rw [h0s w' b]
      have hfilt : (Finset.univ.filter fun a : Fin 0 → Bool => bitWeight a = w'.succ.val) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        simp [bitWeight]
      rw [hfilt, Finset.sum_empty]
  | succ rv ih =>
    have hrv_lt : rv < m := by omega
    let rFin : Fin m := ⟨rv, hrv_lt⟩
    intro w b
    have split_sum : ∀ (target : ℕ),
        (∑ a ∈ Finset.univ.filter (fun a : Fin (rv + 1) → Bool => bitWeight a = target),
            q (prependBits a b)) =
        (∑ a ∈ Finset.univ.filter (fun a : Fin rv → Bool => bitWeight a = target),
            q (prependBits (Fin.snoc a false) b)) +
        (∑ a ∈ Finset.univ.filter (fun a : Fin rv → Bool => bitWeight a + 1 = target),
            q (prependBits (Fin.snoc a true) b)) := by
      intro target
      rw [← Finset.sum_filter_add_sum_filter_not _
        (fun a : Fin (rv + 1) → Bool => a (Fin.last rv) = false)]
      congr 1
      · refine Finset.sum_nbij' (fun a => Fin.init a) (fun a => Fin.snoc a false) ?_ ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          have heq : a = Fin.snoc (Fin.init a) false := by
            conv_lhs => rw [← Fin.snoc_init_self a, ha.2]
          have hw := bitWeight_snoc (Fin.init a) false
          rw [← heq] at hw
          simpa using hw.symm.trans ha.1
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          refine ⟨?_, by simp [Fin.snoc_last]⟩
          rw [bitWeight_snoc]; simpa using ha
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          conv_rhs => rw [← Fin.snoc_init_self a, ha.2]
        · intro a _; simp [Fin.init_snoc]
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          congr 1
          conv_lhs => rw [← Fin.snoc_init_self a, ha.2]
      · refine Finset.sum_nbij' (fun a => Fin.init a) (fun a => Fin.snoc a true) ?_ ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.eq_false_iff, not_not] at ha ⊢
          have heq : a = Fin.snoc (Fin.init a) true := by
            conv_lhs => rw [← Fin.snoc_init_self a, ha.2]
          have hw := bitWeight_snoc (Fin.init a) true
          rw [← heq] at hw
          simpa using hw.symm.trans ha.1
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.eq_false_iff, not_not] at ha ⊢
          refine ⟨?_, by simp [Fin.snoc_last]⟩
          rw [bitWeight_snoc]; simpa using ha
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.eq_false_iff, not_not] at ha
          conv_rhs => rw [← Fin.snoc_init_self a, ha.2]
        · intro a _; simp [Fin.init_snoc]
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.eq_false_iff, not_not] at ha
          congr 1
          conv_lhs => rw [← Fin.snoc_init_self a, ha.2]
    refine Fin.cases ?_ ?_ w
    · change h rFin.succ 0 b =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (rv + 1) → Bool => bitWeight a = 0),
          q (prependBits a b)
      rw [hs0 rFin b]
      change h ⟨rv, by omega⟩ 0 (shift0 b) = _
      rw [ih (by omega) 0 (shift0 b)]
      change (∑ a ∈ Finset.univ.filter (fun a : Fin rv → Bool => bitWeight a = 0),
          q (prependBits a (shift0 b))) = _
      rw [split_sum 0]
      have hemp : (Finset.univ.filter fun a : Fin rv → Bool => bitWeight a + 1 = 0) = ∅ := by
        ext a; simp
      rw [hemp, Finset.sum_empty, add_zero]
      apply Finset.sum_congr rfl
      intro a _
      rw [prependBits_shift0]
    · intro w'
      change h rFin.succ w'.succ b = _
      rw [hss rFin w' b]
      change h ⟨rv, by omega⟩ w'.succ (shift0 b) + h ⟨rv, by omega⟩ w'.castSucc (shift1 b) = _
      rw [ih (by omega) w'.succ (shift0 b), ih (by omega) w'.castSucc (shift1 b),
        split_sum w'.succ.val]
      congr 1
      · apply Finset.sum_congr rfl
        intro a _
        rw [prependBits_shift0]
      · have hfilt : (Finset.univ.filter fun a : Fin rv → Bool => bitWeight a = w'.castSucc.val) =
            Finset.univ.filter fun a : Fin rv → Bool => bitWeight a + 1 = w'.succ.val := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
          omega
        rw [hfilt]
        apply Finset.sum_congr rfl
        intro a _
        rw [prependBits_shift1]

/-- At `r = m, w = d`, the weight-tracking sumcheck output equals the sum of `q (indVec S)` over
all `S : SliceIdx m d`. -/
theorem sumcheck_top_eq_slice_sum {R : Type*} [CommRing R] {m d : ℕ}
    (q : (Fin m → R) → R) (b : Fin m → R) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin m → Bool => bitWeight a = d),
        q (prependBits a b)) =
      ∑ S : SliceIdx m d, q (indVec S.1) := by
  refine Finset.sum_bij
    (fun a ha => (⟨Finset.univ.filter fun i : Fin m => a i = true,
      (Finset.mem_filter.mp ha).2⟩ : SliceIdx m d)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ heq
    have hset : (Finset.univ.filter fun i : Fin m => a₁ i = true) =
        Finset.univ.filter fun i : Fin m => a₂ i = true := congrArg Subtype.val heq
    funext i
    have hmem := Finset.ext_iff.mp hset i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases h1 : a₁ i <;> cases h2 : a₂ i <;> simp_all
  · intro S _
    refine ⟨fun i => decide (i ∈ S.1), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (Finset.univ.filter fun j : Fin m => decide (j ∈ S.1) = true).card = d
      have hf : (Finset.univ.filter fun j : Fin m => decide (j ∈ S.1) = true) = S.1 := by
        ext j; simp
      rw [hf, S.2]
    · ext i; simp
  · intro a _
    congr 1
    funext i
    simp [prependBits, indVec, i.isLt]

/-- Variable substitution corresponding to `(b, z) ↦ (shift0 b, z)`. -/
noncomputable def shift0Subst (R : Type*) [CommRing R] (m : ℕ) :
    Fin m ⊕ Fin m → MvPolynomial (Fin m ⊕ Fin m) R
  | Sum.inl i => if h : i.val = 0 then 0 else MvPolynomial.X (Sum.inl ⟨i.val - 1, by omega⟩)
  | Sum.inr j => MvPolynomial.X (Sum.inr j)

/-- Variable substitution corresponding to `(b, z) ↦ (shift1 b, z)`. -/
noncomputable def shift1Subst (R : Type*) [CommRing R] (m : ℕ) :
    Fin m ⊕ Fin m → MvPolynomial (Fin m ⊕ Fin m) R
  | Sum.inl i => if h : i.val = 0 then 1 else MvPolynomial.X (Sum.inl ⟨i.val - 1, by omega⟩)
  | Sum.inr j => MvPolynomial.X (Sum.inr j)

theorem totalDegree_shift0Subst_le (R : Type*) [CommRing R] (m : ℕ) (v : Fin m ⊕ Fin m) :
    (shift0Subst R m v).totalDegree ≤ 1 := by
  cases v with
  | inl i =>
    simp only [shift0Subst]
    split_ifs
    · simp
    · exact totalDegree_X_le_one _
  | inr j => exact totalDegree_X_le_one _

theorem totalDegree_shift1Subst_le (R : Type*) [CommRing R] (m : ℕ) (v : Fin m ⊕ Fin m) :
    (shift1Subst R m v).totalDegree ≤ 1 := by
  cases v with
  | inl i =>
    simp only [shift1Subst]
    split_ifs
    · simp
    · exact totalDegree_X_le_one _
  | inr j => exact totalDegree_X_le_one _

theorem eval_bind₁_shift0Subst {R : Type*} [CommRing R] {m : ℕ}
    (Q : MvPolynomial (Fin m ⊕ Fin m) R) (b z : Fin m → R) :
    MvPolynomial.eval (Sum.elim b z) (MvPolynomial.bind₁ (shift0Subst R m) Q) =
      MvPolynomial.eval (Sum.elim (shift0 b) z) Q := by
  rw [eval_bind₁]
  refine congrArg (fun φ => MvPolynomial.eval φ Q) (funext fun v => ?_)
  cases v with
  | inl i =>
    simp only [shift0Subst, shift0, Sum.elim_inl]
    split_ifs <;> simp
  | inr j => simp [shift0Subst]

theorem eval_bind₁_shift1Subst {R : Type*} [CommRing R] {m : ℕ}
    (Q : MvPolynomial (Fin m ⊕ Fin m) R) (b z : Fin m → R) :
    MvPolynomial.eval (Sum.elim b z) (MvPolynomial.bind₁ (shift1Subst R m) Q) =
      MvPolynomial.eval (Sum.elim (shift1 b) z) Q := by
  rw [eval_bind₁]
  refine congrArg (fun φ => MvPolynomial.eval φ Q) (funext fun v => ?_)
  cases v with
  | inl i =>
    simp only [shift1Subst, shift1, Sum.elim_inl]
    split_ifs <;> simp
  | inr j => simp [shift1Subst]

/-- Polynomial family `h_{r, w}(b, z)` realizing the weight-tracking sumcheck recursion on `Q`. -/
@[expose] noncomputable def sumcheckPoly {R : Type*} [CommRing R] {m : ℕ}
    (Q : MvPolynomial (Fin m ⊕ Fin m) R) :
    ℕ → ℕ → MvPolynomial (Fin m ⊕ Fin m) R
  | 0, 0 => Q
  | 0, _ + 1 => 0
  | r + 1, 0 => MvPolynomial.bind₁ (shift0Subst R m) (sumcheckPoly Q r 0)
  | r + 1, w + 1 =>
      MvPolynomial.bind₁ (shift0Subst R m) (sumcheckPoly Q r (w + 1)) +
      MvPolynomial.bind₁ (shift1Subst R m) (sumcheckPoly Q r w)

/-- The shifted-coordinate weight-tracking sumcheck does not increase total degree. -/
theorem totalDegree_sumcheckPoly_le {R : Type*} [CommRing R] {m : ℕ}
    (Q : MvPolynomial (Fin m ⊕ Fin m) R) (r w : ℕ) :
    (sumcheckPoly Q r w).totalDegree ≤ Q.totalDegree := by
  induction r generalizing w with
  | zero =>
    cases w with
    | zero => exact le_rfl
    | succ _ => simp [sumcheckPoly]
  | succ r ih =>
    cases w with
    | zero =>
      simp only [sumcheckPoly]
      have h1 := totalDegree_bind₁_le (shift0Subst R m) (sumcheckPoly Q r 0)
        (totalDegree_shift0Subst_le R m)
      rw [one_mul] at h1
      exact h1.trans (ih 0)
    | succ w =>
      simp only [sumcheckPoly]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · have h1 := totalDegree_bind₁_le (shift0Subst R m) (sumcheckPoly Q r (w + 1))
          (totalDegree_shift0Subst_le R m)
        rw [one_mul] at h1
        exact h1.trans (ih (w + 1))
      · have h2 := totalDegree_bind₁_le (shift1Subst R m) (sumcheckPoly Q r w)
          (totalDegree_shift1Subst_le R m)
        rw [one_mul] at h2
        exact h2.trans (ih w)

end CslibFrontier.MvPolynomial
